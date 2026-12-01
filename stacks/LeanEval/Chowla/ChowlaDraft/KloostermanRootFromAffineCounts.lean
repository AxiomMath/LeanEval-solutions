import Mathlib
import LeanEval.Chowla.ChowlaDraft.ArtinSchreierTwistCharacterSum
import LeanEval.Chowla.ChowlaDraft.EventualDirichletTraceBound
import LeanEval.Chowla.ChowlaDraft.KloostermanAffineTwistCount
import LeanEval.Chowla.ChowlaDraft.KloostermanNormTrace
import LeanEval.Chowla.ChowlaDraft.KloostermanSpecificRoot

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 100000

/-!
# Dirichlet root bounds from affine point counts

The affine square-field point-count hypothesis `KloostermanAffineSquareCount` bounds complete Kloosterman sums over even-degree extensions and implies the Dirichlet inverse-root norm bound.
-/

section

namespace ChowlaAndTwinPrimeOverFqT
open Polynomial
open scoped BigOperators Classical
noncomputable section

/-- The precise outstanding geometric input: actual affine points over sufficiently large
square fields. This definition asserts no point-count estimate. -/
def KloostermanAffineSquareCount (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ (k : Type) [Field k] [Finite k] [CharP k p] (m : ℕ) (a b c : k), a ≠ 0 →
    Nat.card k = (p^m)^2 → (2*p^2+3)^2 < p^m →
    Nat.card (KloostermanAffinePoint k p a b c) ≤ Nat.card k + (4*p^2+3)*p^m

variable {k : Type*} [Field k] [Fintype k] (p : ℕ) [Fact p.Prime] [CharP k p]

/-- True affine twist counts bound every nonprincipal additive Kloosterman sum. -/
theorem completeKloostermanSum_bound_of_affine_square_count
    (m : ℕ) (hcard : Nat.card k = (p^m)^2)
    (hpoint : ∀ a b c : k, a ≠ 0 →
      Nat.card (KloostermanAffinePoint k p a b c) ≤ Nat.card k + (4*p^2+3)*p^m)
    (ψ : AddChar k ℂ) (hψ : ψ ≠ 0) (a b : k) (ha : a ≠ 0) :
    ‖completeKloostermanSum ψ b a‖ ≤ ((4*p^2+4 : ℕ) : ℝ)*(p^m : ℕ) := by
  let := ZMod.algebra k p
  let θ := AddChar.FiniteField.primitiveChar_to_Complex (ZMod p)
  have hθ : θ ≠ 1 := by
    intro h
    have hp := AddChar.FiniteField.primitiveChar_to_Complex_isPrimitive (ZMod p)
    have he : θ (1 : ZMod p) = 1 := by rw [h, AddChar.one_apply]
    exact one_ne_zero ((hp.zmod_char_eq_one_iff p (1 : ZMod p)).mp he)
  have hψ1 : ψ ≠ 1 := by simpa only [AddChar.one_eq_zero] using hψ
  have hq : (1 : ℝ) ≤ Nat.card k := by
    exact_mod_cast (Nat.succ_le_of_lt (Nat.card_pos : 0 < Nat.card k))
  have hsqrt : Real.sqrt (Nat.card k : ℝ) = (p^m : ℕ) := by
    rw [hcard, Nat.cast_pow, Real.sqrt_sq (Nat.cast_nonneg _)]
  have hb : (Nat.card k : ℝ)-1 ≤ Fintype.card kˣ := by
    rw [Nat.card_eq_fintype_card, Fintype.card_units, Nat.cast_sub (Fintype.card_pos_iff.mpr inferInstance)]
    norm_num
  have hs := norm_addChar_sum_le_of_artinSchreier_twists k p
    (fun x : kˣ => a*(x : k)+b/(x : k)) θ hθ ψ hψ1 hq (by norm_num : (0 : ℝ) ≤ 1)
    (c := ((4*p^2+3 : ℕ) : ℝ)) ?_ hb
  · have hcoeff : ((4*p^2+3 : ℕ) : ℝ)+1 = ((4*p^2+4 : ℕ) : ℝ) := by
      push_cast
      ring
    rw [hcoeff] at hs
    simpa only [completeKloostermanSum, Units.val_inv_eq_inv_val, div_eq_mul_inv,
      add_comm, hsqrt] using hs
  · intro t ht g
    rw [artinSchreierClassTwistCount, artinSchreierTwistCount_eq_kloostermanAffinePoint_card, hsqrt]
    exact_mod_cast hpoint (t*a) (t*b) (-Quotient.out g.toAdd) (mul_ne_zero ht ha)

variable (F : Type*) [Field F] [Finite F] [CharP F p]

/-- On actual even-degree extensions, the single affine-count premise gives a uniform
norm-polynomial trace bound with constant independent of the extension degree. -/
theorem kloosterman_normTrace_square_extension_bound
    (hpoint : KloostermanAffineSquareCount p) (n : ℕ) [NeZero (2*n)]
    (hlarge : (2*p^2+3)^2 < (Nat.card F)^n)
    (ψ : AddChar F ℂ) (hψ : ψ ≠ 0) (a b : F) (ha : a ≠ 0) :
    ‖∑' x : FiniteField.Extension F p (2*n), kloostermanDirichletChar ψ a b
      (AdjoinRoot.mk (kloostermanDirichletModulus F)
        (normLinearPolynomial F (FiniteField.Extension F p (2*n)) x))‖ ≤
      ((4*p^2+5 : ℕ) : ℝ)*(Real.sqrt (Nat.card F : ℝ))^(2*n) := by
  let E := FiniteField.Extension F p (2*n)
  let := Fintype.ofFinite E
  have : CharP E p := charP_of_injective_algebraMap (algebraMap F E).injective p
  let := ZMod.algebra F p
  have hF : Nat.card F = p^(Module.finrank (ZMod p) F) := by
    rw [Module.natCard_eq_pow_finrank (K := ZMod p), Nat.card_eq_fintype_card, ZMod.card]
  have hr : p^(Module.finrank (ZMod p) F*n) = (Nat.card F)^n := by
    rw [pow_mul, ←hF]
  have hE : Nat.card E = (p^(Module.finrank (ZMod p) F*n))^2 := by
    rw [hr, Module.natCard_eq_pow_finrank (K := F), FiniteField.finrank_extension,
      ←pow_mul, Nat.mul_comm n 2]
  let ψE := ψ.compAddMonoidHom (Algebra.trace F E).toAddMonoidHom
  have hψE : ψE ≠ 0 := by
    intro h
    apply hψ
    ext x
    obtain ⟨y,rfl⟩ := Algebra.trace_surjective F E x
    exact congrArg (fun χ : AddChar E ℂ => χ y) h
  have haE : algebraMap F E a ≠ 0 := (map_ne_zero (algebraMap F E)).mpr ha
  have hb := completeKloostermanSum_bound_of_affine_square_count p
    (Module.finrank (ZMod p) F*n) hE
    (fun a b c ha => hpoint E _ a b c ha hE (by simpa only [hr] using hlarge))
    ψE hψE (algebraMap F E a) (algebraMap F E b) haE
  rw [hr] at hb
  have ht := norm_sum_kloostermanDirichletChar_normLinearPolynomial_le F E ψ a b
  rw [tsum_fintype]
  change ‖∑ x : E, _‖ ≤ _
  rw [pow_mul, Real.sq_sqrt (Nat.cast_nonneg _), ←Nat.cast_pow]
  have hr1 : (1 : ℝ) ≤ ((Nat.card F)^n : ℕ) := by
    exact_mod_cast Nat.succ_le_of_lt (pow_pos (Nat.card_pos : 0 < Nat.card F) n)
  have hc : ((4*p^2+5 : ℕ) : ℝ) = ((4*p^2+4 : ℕ) : ℝ)+1 := by
    push_cast
    ring
  rw [hc]
  change ‖∑ x : E, _‖ ≤ _ at ht ⊢
  change ‖completeKloostermanSum
    (ψ.compAddMonoidHom (Algebra.trace F E).toAddMonoidHom)
    (algebraMap F E b) (algebraMap F E a)‖ ≤ _ at hb
  nlinarith

/-- The precise affine square-field estimate implies the restricted actual Dirichlet
root bound. The affine estimate remains an explicit premise of this theorem. -/
theorem kloostermanDirichletRootNormBound_of_affine_square_counts
    (hpoint : KloostermanAffineSquareCount p) : KloostermanDirichletRootNormBound F := by
  intro ψ hψ a b ha
  apply polynomialDirichlet_inverse_root_norm_of_eventual_normTrace_bound p
    (kloostermanDirichletModulus_monic F) (kloostermanDirichletChar_ne_one ψ hψ a b ha)
    (k := 2) (by norm_num) (Real.sqrt_pos.mpr (Nat.cast_pos.mpr Nat.card_pos))
  refine ⟨((4*p^2+5 : ℕ) : ℝ), Nat.cast_nonneg _, (2*p^2+3)^2, ?_⟩
  intro n hn hnpos
  let : NeZero (2*n) := ⟨by omega⟩
  have hq : 1 < Nat.card F := by
    let := Fintype.ofFinite F
    simpa only [Nat.card_eq_fintype_card] using (Fintype.one_lt_card (α := F))
  exact kloosterman_normTrace_square_extension_bound p F hpoint n
    (hn.trans_lt (Nat.lt_pow_self hq)) ψ hψ a b ha

end
end ChowlaAndTwinPrimeOverFqT
