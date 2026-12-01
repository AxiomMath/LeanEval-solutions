module

public import Mathlib
public import LeanEval.Chowla.ChowlaDraft.DerivativeResidueImage

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 100000

@[expose] public section

/-! Distribution of distinct bounded derivatives among polynomial residue classes. -/

namespace ChowlaAndTwinPrimeOverFqT

open Polynomial

/-- A group-homomorphism fiber times its image size is at most the domain size. -/
theorem card_addHom_fiber_mul_card_range_le {G H : Type*} [AddGroup G] [AddGroup H]
    (f : G →+ H) (a : H) :
    Nat.card {v : G // f v = a} * Nat.card f.range ≤ Nat.card G := by
  classical
  by_cases ha : a ∈ Set.range f
  · obtain ⟨x, rfl⟩ := ha
    have hc : Nat.card {v : G // f v = f x} = Nat.card f.ker :=
      Nat.card_congr (f.fiberEquivKer x)
    rw [hc, ← AddSubgroup.index_ker f, AddSubgroup.card_mul_index]
  · let : IsEmpty {v : G // f v = a} := ⟨fun v ↦ ha ⟨v.val, v.property⟩⟩
    simp

/-- The submodule of distinct derivatives of polynomials of degree below `d`. -/
noncomputable def boundedDerivativeImage (F : Type*) [Field F] (d : ℕ) : Submodule F F[X] :=
  LinearMap.range (derivative.comp (degreeLT F d).subtype)

variable {F : Type*} [Field F]

/-- The image contains only finitely many distinct derivatives over a finite field. -/
instance finiteBoundedDerivativeImage [Finite F] (d : ℕ) :
    Finite (boundedDerivativeImage F d) := by
  let : Finite (degreeLT F d) :=
    Finite.of_equiv (Fin d → F) (degreeLTEquiv F d).toEquiv.symm
  apply Finite.of_surjective
    (fun r : degreeLT F d ↦ (⟨derivative r.val, ⟨r, rfl⟩⟩ : boundedDerivativeImage F d))
  rintro ⟨v, r, hr⟩
  exact ⟨r, Subtype.ext hr⟩

/-- Distinct bounded derivatives are distributed among residues with the image-size bound. -/
theorem card_derivative_residue_fiber_mul_pow_le [Finite F]
    {p : ℕ} [Fact p.Prime] [CharP F p]
    {M : F[X]} (hM : M.Monic) (hsq : Squarefree M)
    {t d : ℕ} (ht : t ≤ M.natDegree) (hdt : p * t < d)
    (a : F[X] ⧸ Ideal.span {M}) :
    Nat.card {v : boundedDerivativeImage F d //
      Ideal.Quotient.mk (Ideal.span {M}) v.val = a} * Nat.card F ^ t ≤
      Nat.card (boundedDerivativeImage F d) := by
  let f : boundedDerivativeImage F d →+ F[X] ⧸ Ideal.span {M} :=
    (Ideal.Quotient.mk (Ideal.span {M})).toAddMonoidHom.comp
      (boundedDerivativeImage F d).subtype.toAddMonoidHom
  have hrange : (f.range : Set (F[X] ⧸ Ideal.span {M})) =
      Set.range (fun r : degreeLT F d ↦
        Ideal.Quotient.mk (Ideal.span {M}) (derivative r.val)) := by
    ext b
    constructor
    · rintro ⟨v, hv⟩
      obtain ⟨r, hr⟩ := v.property
      refine ⟨r, ?_⟩
      change derivative r.val = v.val at hr
      change Ideal.Quotient.mk (Ideal.span {M}) (derivative r.val) = b
      rw [hr]
      exact hv
    · rintro ⟨r, hr⟩
      exact ⟨⟨derivative r.val, ⟨r, rfl⟩⟩, hr⟩
  have hc : Nat.card F ^ t ≤ Nat.card f.range := by
    change Nat.card F ^ t ≤ Nat.card (f.range : Set (F[X] ⧸ Ideal.span {M}))
    rw [Nat.card_congr (Set.equivOfEq hrange)]
    exact card_range_derivative_quotient_ge hM hsq ht hdt
  calc
    Nat.card {v : boundedDerivativeImage F d //
        Ideal.Quotient.mk (Ideal.span {M}) v.val = a} * Nat.card F ^ t ≤
        Nat.card {v : boundedDerivativeImage F d // f v = a} * Nat.card f.range :=
      Nat.mul_le_mul_left _ hc
    _ ≤ Nat.card (boundedDerivativeImage F d) := card_addHom_fiber_mul_card_range_le f a

/-- The optimized exponent is the minimum of the modulus degree and the derivative cutoff. -/
theorem card_derivative_residue_fiber_mul_pow_min_le [Finite F]
    {p : ℕ} [Fact p.Prime] [CharP F p]
    {M : F[X]} (hM : M.Monic) (hsq : Squarefree M)
    {d : ℕ} (hd : 0 < d) (a : F[X] ⧸ Ideal.span {M}) :
    Nat.card {v : boundedDerivativeImage F d //
      Ideal.Quotient.mk (Ideal.span {M}) v.val = a} *
      Nat.card F ^ min M.natDegree ((d - 1) / p) ≤ Nat.card (boundedDerivativeImage F d) := by
  apply card_derivative_residue_fiber_mul_pow_le hM hsq (Nat.min_le_left _ _)
  have hle : p * min M.natDegree ((d - 1) / p) ≤ d - 1 :=
    (Nat.mul_le_mul_left p (Nat.min_le_right _ _)).trans (Nat.mul_div_le _ _)
  omega

end ChowlaAndTwinPrimeOverFqT
