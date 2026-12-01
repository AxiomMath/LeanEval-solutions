module

public import Mathlib
public import LeanEval.Chowla.ChowlaDraft.DerivativeFibers
public import LeanEval.Chowla.ChowlaDraft.SquarefreeFrobenius

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 100000

@[expose] public section

/-! A quantitative lower bound for the image of derivatives modulo a squarefree polynomial. -/

namespace ChowlaAndTwinPrimeOverFqT

open Polynomial

variable {F : Type*} [Field F] {p : ℕ} [Fact p.Prime]

/-- The polynomials used to sample derivative residues satisfy the required degree bound. -/
theorem degree_X_mul_pth_pow_lt {t d : ℕ} (hdt : p * t < d)
    (s : degreeLT F t) : (X * s.val ^ p).degree < (d : WithBot ℕ) := by
  by_cases hs0 : s.val = 0
  · simp only [hs0, zero_pow (Fact.out : p.Prime).ne_zero, mul_zero, degree_zero]
    exact WithBot.bot_lt_coe _
  · have hpow : s.val ^ p ≠ 0 := pow_ne_zero _ hs0
    rw [← natDegree_lt_iff_degree_lt (mul_ne_zero X_ne_zero hpow),
      natDegree_X_mul hpow, natDegree_pow]
    have hs : s.val.natDegree < t :=
      (natDegree_lt_iff_degree_lt hs0).mpr (mem_degreeLT.mp s.property)
    have hm := Nat.mul_lt_mul_of_pos_left hs (Fact.out : p.Prime).pos
    omega

/-- Derivatives below degree `d` occupy at least `|F|^t` residue classes modulo `M`. -/
theorem card_range_derivative_quotient_ge [Finite F] [CharP F p]
    {M : F[X]} (hM : M.Monic) (hsq : Squarefree M)
    {t d : ℕ} (ht : t ≤ M.natDegree) (hdt : p * t < d) :
    Nat.card F ^ t ≤ Nat.card (Set.range (fun r : degreeLT F d ↦
      Ideal.Quotient.mk (Ideal.span {M}) (derivative r.val))) := by
  let D : degreeLT F d → AdjoinRoot M := fun r ↦ AdjoinRoot.mk M (derivative r.val)
  let : Finite (degreeLT F d) :=
    Finite.of_equiv (Fin d → F) (degreeLTEquiv F d).toEquiv.symm
  let : Finite (Set.range D) := (Set.finite_range D).to_subtype
  have hsmall (s : degreeLT F t) : s.val.degree < M.degree := by
    rw [degree_eq_natDegree hM.ne_zero]
    exact lt_of_lt_of_le (mem_degreeLT.mp s.property) (by exact_mod_cast ht)
  let ι : degreeLT F t → Set.range D := fun s ↦
    ⟨AdjoinRoot.mk M (s.val ^ p),
      ⟨⟨X * s.val ^ p, mem_degreeLT.mpr (degree_X_mul_pth_pow_lt hdt s)⟩,
        by simp [D, derivative_pth_pow]⟩⟩
  have hinj : Function.Injective ι := by
    intro s u h
    have hpow : AdjoinRoot.mk M s.val ^ p = AdjoinRoot.mk M u.val ^ p := by
      simpa only [ι, map_pow] using congrArg Subtype.val h
    have heq := (bijective_pow_quotient_span_squarefree (p := p) hsq).injective hpow
    have hcoeff := congrArg (AdjoinRoot.modByMonicHom hM) heq
    apply Subtype.ext
    simpa only [AdjoinRoot.modByMonicHom_mk,
      (modByMonic_eq_self_iff hM).mpr (hsmall s),
      (modByMonic_eq_self_iff hM).mpr (hsmall u)] using hcoeff
  have hcard := Nat.card_le_card_of_injective ι hinj
  rw [Nat.card_congr (degreeLTEquiv F t).toEquiv, Nat.card_fun, Nat.card_fin] at hcard
  exact hcard

end ChowlaAndTwinPrimeOverFqT
