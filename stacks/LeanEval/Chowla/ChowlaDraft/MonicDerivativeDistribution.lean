module

public import Mathlib
public import LeanEval.Chowla.ChowlaDraft.DerivativeDistribution

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 100000

@[expose] public section

/-! Distribution of distinct derivatives of monic polynomials of a fixed degree. -/

namespace ChowlaAndTwinPrimeOverFqT

open Polynomial

/-- The set of distinct derivatives of monic polynomials of degree `d`. -/
noncomputable def monicDerivativeSet (F : Type*) [Field F] (d : ℕ) : Set F[X] :=
  Set.range (fun f : {f : F[X] // f.Monic ∧ f.natDegree = d} ↦ derivative f.val)

variable {F : Type*} [Field F]

/-- Adding the derivative of `X^d` identifies bounded derivatives with monic-degree derivatives. -/
noncomputable def monicDerivativeImageEquiv (d : ℕ) :
    boundedDerivativeImage F d ≃ monicDerivativeSet F d :=
  Equiv.ofBijective (fun v ↦ ⟨derivative (X ^ d) + v.val, by
    obtain ⟨r, hr⟩ := v.property
    refine ⟨(monicEquivDegreeLT d).symm r, ?_⟩
    change derivative (X ^ d + r.val) = derivative (X ^ d) + v.val
    rw [derivative_add, show derivative r.val = v.val from hr]⟩) (by
    constructor
    · intro v w h
      apply Subtype.ext
      exact add_left_cancel (congrArg Subtype.val h)
    · rintro ⟨v, f, hf⟩
      let r := monicEquivDegreeLT d f
      have hr : X ^ d + r.val = f.val :=
        congrArg Subtype.val ((monicEquivDegreeLT d).symm_apply_apply f)
      refine ⟨⟨derivative r.val, ⟨r, rfl⟩⟩, ?_⟩
      apply Subtype.ext
      change derivative (X ^ d) + derivative r.val = v
      rw [← derivative_add, hr]
      exact hf)

/-- The distinct monic-degree derivative image is finite. -/
instance finiteMonicDerivativeSet [Finite F] (d : ℕ) : Finite (monicDerivativeSet F d) :=
  Finite.of_equiv (boundedDerivativeImage F d) (monicDerivativeImageEquiv d)

/-- Proposition 4.1 in cardinal form: distribution of distinct monic-degree derivatives. -/
theorem card_monic_derivative_residue_fiber_mul_pow_min_le [Finite F]
    {p : ℕ} [Fact p.Prime] [CharP F p]
    {M : F[X]} (hM : M.Monic) (hsq : Squarefree M)
    {d : ℕ} (hd : 0 < d) (a : F[X] ⧸ Ideal.span {M}) :
    Nat.card {v : monicDerivativeSet F d //
      Ideal.Quotient.mk (Ideal.span {M}) v.val = a} *
      Nat.card F ^ min M.natDegree ((d - 1) / p) ≤ Nat.card (monicDerivativeSet F d) := by
  let π := Ideal.Quotient.mk (Ideal.span {M})
  let c : F[X] := derivative (X ^ d)
  have hequiv :
      {v : boundedDerivativeImage F d // π v.val = a - π c} ≃
        {v : monicDerivativeSet F d // π v.val = a} :=
    (monicDerivativeImageEquiv d).subtypeEquiv (fun v ↦ by
      change π v.val = a - π c ↔ π (c + v.val) = a
      rw [map_add, eq_sub_iff_add_eq, add_comm (π v.val)])
  have h := card_derivative_residue_fiber_mul_pow_min_le hM hsq hd (a - π c)
  rw [Nat.card_congr hequiv, Nat.card_congr (monicDerivativeImageEquiv d)] at h
  exact h

end ChowlaAndTwinPrimeOverFqT
