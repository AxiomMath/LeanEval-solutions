module

public import Mathlib
public import LeanEval.Chowla.ChowlaDraft.FiniteCharacterExponents
public import LeanEval.Chowla.ChowlaDraft.KummerCover

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 100000

/-!
# Kummer data of a product character

Existence of tame Kummer data (`exists_characterKummerData`) representing a product quadratic character, with the sign built into the data.
-/

@[expose] public section

namespace ChowlaAndTwinPrimeOverFqT
noncomputable section
open Polynomial
open scoped BigOperators

/-- Actual tame Kummer data representing a product character, with the sign built
into its nonzero scalar twist. Inactive roots remain excluded on the character side. -/
theorem exists_characterKummerData
    (E ι : Type*) [Field E] [Fintype E] [Fintype ι]
    (η : MulChar (ι → E) ℂ) {m : ℕ} (hm : 0< m)
    (horder : orderOf η=m) (hcard : m ∣ Fintype.card E-1) (htame : (m : E)≠0)
    (α : ι → E) (hα : Function.Injective α) :
    ∃ D : KummerCoverData E ι, ∃ θ : MulChar E ℂ,
      D.m=m ∧ D.point=α ∧ orderOf θ=m ∧ (∀ i, D.exponent i< m) ∧
      (∑ i, D.exponent i) ≤ m*Fintype.card ι ∧
      (∀ x : E, (∀ i, x≠α i) → η (fun i => α i-x)=θ (D.rhsPolynomial.eval x)) ∧
      Irreducible D.polynomial := by
  classical
  obtain ⟨θ,e,hθ,he,hrep,hprim,hsum⟩ :=
    finiteField_product_character_exponents E ι η hm horder hcard
  let D : KummerCoverData E ι :=
    { m := m, m_pos := hm, tame := htame, point := α, point_injective := hα,
      exponent := e, primitive := hprim, twist := ∏ i, (-1 : E)^e i,
      twist_ne_zero := Finset.prod_ne_zero_iff.mpr (fun i _ => pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) }
  refine ⟨D,θ,rfl,rfl,hθ,he,hsum,?_,D.irreducible⟩
  intro x hx
  rw [hrep _ (fun i => sub_ne_zero.mpr (hx i).symm)]
  congr 1
  change (∏ i, (α i-x)^e i) =
    (C (∏ i, (-1 : E)^e i) * ∏ i, (X-C (α i))^e i).eval x
  simp only [eval_mul,eval_C,eval_prod,eval_pow,eval_sub,eval_X]
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  rw [← mul_pow]
  congr 1
  ring
end
end ChowlaAndTwinPrimeOverFqT
