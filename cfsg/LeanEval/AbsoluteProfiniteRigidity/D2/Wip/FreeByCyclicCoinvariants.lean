module

public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.FreeByCyclicLaurentFinite
public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.RationalCharactersHomology
public import Mathlib.LinearAlgebra.Dual.Lemmas

@[expose] public section

/-! Vanishing rational coinvariants for a free-by-cyclic group of first Betti number one. -/

namespace Submission.FreeByCyclicCoinvariants

open Submission.FreeGroupRationalHomology
open Submission.FreeByCyclicLaurentFinite
open Submission.RationalCharactersHomology
open Submission.Section7PowerAbelianizationWitness

noncomputable section

variable {N : Type*} [Group N] [IsFreeGroup N]
variable (φ : Multiplicative ℤ →* MulAut N)

/-- A functional fixed by the Laurent variable is fixed by every integral power. -/
theorem fixed_T_of_fixed_T_one
    (q : HomologyWithAction φ →ₗ[ℚ] ℚ)
    (hq : ∀ v, q ((LaurentPolynomial.T 1 : LaurentPolynomial ℚ) • v) = q v)
    (z : ℤ) (v : HomologyWithAction φ) :
    q ((LaurentPolynomial.T z : LaurentPolynomial ℚ) • v) = q v := by
  have hinv (w : HomologyWithAction φ) :
      q ((LaurentPolynomial.T (-1) : LaurentPolynomial ℚ) • w) = q w := by
    have h := hq ((LaurentPolynomial.T (-1) : LaurentPolynomial ℚ) • w)
    rw [← mul_smul, ← LaurentPolynomial.T_add] at h
    simpa only [add_neg_cancel, LaurentPolynomial.T_zero, one_smul] using h.symm
  induction z using Int.induction_on generalizing v with
  | zero => simp only [LaurentPolynomial.T_zero, one_smul]
  | succ n ih =>
    rw [LaurentPolynomial.T_add, mul_smul, ih, hq]
  | pred n ih =>
    rw [LaurentPolynomial.T_sub, mul_smul, ih, hinv]

/-- Extend an invariant fibre character by zero on the stable letter. -/
def invariantCharacter
    (q : HomologyWithAction φ →ₗ[ℚ] ℚ)
    (hq : ∀ v, q ((LaurentPolynomial.T 1 : LaurentPolynomial ℚ) • v) = q v) :
    (N ⋊[φ] Multiplicative ℤ) →* Multiplicative ℚ where
  toFun g := Multiplicative.ofAdd (q (fibreExponent φ g))
  map_one' := by simp
  map_mul' a b := by
    apply Multiplicative.toAdd.injective
    change q (fibreExponent φ (a * b)) = q (fibreExponent φ a) + q (fibreExponent φ b)
    rw [fibreExponent_mul, map_add, fixed_T_of_fixed_T_one φ q hq]

/-- The second character is the stable-letter degree. -/
def rationalDegree : (N ⋊[φ] Multiplicative ℤ) →* Multiplicative ℚ :=
  (AddMonoidHom.toMultiplicative (Int.castAddHom ℚ)).comp SemidirectProduct.rightHom

/-- A nonzero invariant rational fibre functional produces two independent
characters of the total group, hence an integral quotient onto `ℤ²`. -/
theorem twoHomology_of_nonzero_invariant_functional
    [Group.FG (N ⋊[φ] Multiplicative ℤ)]
    (q : HomologyWithAction φ →ₗ[ℚ] ℚ) (hq0 : q ≠ 0)
    (hq : ∀ v, q ((LaurentPolynomial.T 1 : LaurentPolynomial ℚ) • v) = q v) :
    HasTwoIntegralHomologyDirections (N ⋊[φ] Multiplicative ℤ) := by
  have hex : ∃ i : IsFreeGroup.Generators N,
      q (Finsupp.single i 1 : HomologyWithAction φ) ≠ 0 := by
    by_contra! h
    let q' : Homology N →ₗ[ℚ] ℚ :=
      { toFun := fun v => q v
        map_add' := fun v w => q.map_add v w
        map_smul' := fun a v => q.map_smul a v }
    have heq : q' = 0 := by
      apply Finsupp.lhom_ext
      intro i a
      have hs : (Finsupp.single i a : Homology N) =
          a • (Finsupp.single i 1 : Homology N) := by simp
      have hi : q' (Finsupp.single i 1) = 0 := h i
      rw [hs, map_smul, hi]
      simp
    apply hq0
    ext v
    exact DFunLike.congr_fun heq v
  obtain ⟨i, hi⟩ := hex
  apply hasTwoIntegralHomologyDirections_of_rational_characters
    (N ⋊[φ] Multiplicative ℤ) (invariantCharacter φ q hq) (rationalDegree φ)
    (SemidirectProduct.inl (IsFreeGroup.of i))
    (SemidirectProduct.inr (Multiplicative.ofAdd 1))
  · simpa only [invariantCharacter, MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd,
      fibreExponent, SemidirectProduct.left_inl, exponentWithAction_of] using hi
  · simp [rationalDegree]
  · simp [invariantCharacter, fibreExponent]
  · norm_num [rationalDegree]

/-- The difference of the stable-letter action and identity. -/
def difference : HomologyWithAction φ →ₗ[ℚ] HomologyWithAction φ :=
  laurentAction φ ((LaurentPolynomial.T 1 : LaurentPolynomial ℚ) - 1)

@[simp] theorem difference_apply (v : HomologyWithAction φ) :
    difference φ v = ((LaurentPolynomial.T 1 : LaurentPolynomial ℚ) - 1) • v := rfl

/-- Without two integral homology directions, the rational coinvariants vanish. -/
theorem difference_surjective_of_not_twoHomology
    [Group.FG (N ⋊[φ] Multiplicative ℤ)]
    (hnot : ¬ HasTwoIntegralHomologyDirections (N ⋊[φ] Multiplicative ℤ)) :
    Function.Surjective (fun v : HomologyWithAction φ =>
      ((LaurentPolynomial.T 1 : LaurentPolynomial ℚ) - 1) • v) := by
  change Function.Surjective (difference φ)
  by_contra h
  have hr : (difference φ).range < ⊤ :=
    lt_top_iff_ne_top.mpr (fun heq => h (LinearMap.range_eq_top.mp heq))
  obtain ⟨q, hq0, hq⟩ :=
    Submodule.exists_dual_map_eq_bot_of_lt_top hr inferInstance
  apply hnot (twoHomology_of_nonzero_invariant_functional φ q hq0 ?_)
  intro v
  have hmem : q (difference φ v) ∈ (difference φ).range.map q :=
    ⟨difference φ v, ⟨v, rfl⟩, rfl⟩
  rw [hq] at hmem
  have hz : q (((LaurentPolynomial.T 1 : LaurentPolynomial ℚ) - 1) • v) = 0 := hmem
  rw [sub_smul, one_smul, map_sub] at hz
  exact sub_eq_zero.mp hz

end

end Submission.FreeByCyclicCoinvariants
