module

public import Mathlib

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 100000

/-!
# Exponents of characters on finite products

Coordinate decomposition of multiplicative characters of a finite product of groups, and the fact that characters of a finite field are powers of a fixed generator.
Main result: `finiteField_product_character_exponents`, a bound on exponents of product characters.
-/

@[expose] public section

namespace ChowlaAndTwinPrimeOverFqT
noncomputable section
open scoped BigOperators

section Factors
variable {ι : Type*} [DecidableEq ι]
variable {A : ι → Type*} [∀ i, CommMonoid (A i)]

/-- An actual product character restricted to one coordinate. -/
def mulCharCoordinate (η : MulChar (∀ i, A i) ℂ) (i : ι) : MulChar (A i) ℂ where
  toMonoidHom := η.toMonoidHom.comp (MonoidHom.mulSingle A i)
  map_nonunit' x hx := η.map_nonunit (fun h => hx (by
    simpa using (Pi.isUnit_iff.mp h) i))

/-- The coordinate character evaluated at `x` equals the product character at `x` placed in coordinate `i`. -/
@[simp] theorem mulCharCoordinate_apply (η : MulChar (∀ i, A i) ℂ) (i : ι) (x : A i) :
    mulCharCoordinate η i x = η (Pi.mulSingle i x) := rfl

variable [Fintype ι]

/-- Product decomposition holds on nonunits as well as units. -/
theorem mulChar_eq_prod_coordinates (η : MulChar (∀ i, A i) ℂ) (x : ∀ i, A i) :
    η x = ∏ i, mulCharCoordinate η i (x i) := by
  conv_lhs => rw [← Finset.univ_prod_mulSingle x]
  exact map_prod η _ _

omit [Fintype ι]

/-- Every coordinate character is killed by every positive exponent killing the product. -/
theorem mulCharCoordinate_pow_eq_one (η : MulChar (∀ i, A i) ℂ)
    {m : ℕ} (hm : 0< m) (hη : η^m=1) (i : ι) : (mulCharCoordinate η i)^m=1 := by
  apply MulChar.ext
  intro u
  rw [MulChar.pow_apply_coe, mulCharCoordinate_apply, MulChar.one_apply u.isUnit]
  have hs : IsUnit (Pi.mulSingle i (u : A i)) := by
    apply Pi.isUnit_iff.mpr
    intro j
    by_cases hji : j=i
    · subst j; simp
    · simp [Pi.mulSingle_eq_of_ne hji]
  have h := congrArg (fun χ : MulChar (∀ i, A i) ℂ => χ (Pi.mulSingle i (u : A i))) hη
  simpa only [MulChar.pow_apply' η hm.ne', MulChar.one_apply hs] using h
end Factors

/-- Characters of a finite field form a cyclic group. -/
theorem finiteField_mulChar_isCyclic (E : Type*) [Field E] [Fintype E] :
    IsCyclic (MulChar E ℂ) := by
  classical
  let : NeZero (Fintype.card Eˣ) := ⟨Fintype.card_ne_zero⟩
  exact (MulChar.equiv_rootsOfUnity E ℂ).isCyclic.mpr inferInstance

/-- A character whose order divides the order of θ is a bounded power of θ. -/
theorem finiteField_mulChar_eq_pow_of_order_dvd (E : Type*) [Field E] [Fintype E]
    (χ θ : MulChar E ℂ) (h : orderOf χ ∣ orderOf θ) :
    ∃ e < orderOf θ, θ^e=χ := by
  classical
  let := finiteField_mulChar_isCyclic E
  haveI : Finite (MulChar E ℂ) := inferInstance
  haveI : Fintype (MulChar E ℂ) := Fintype.ofFinite _
  have hn0 : 0 < orderOf θ := orderOf_pos θ
  have hcard := IsCyclic.card_pow_eq_one_le (α := MulChar E ℂ) hn0
  have hSsub : (Finset.univ.filter (· ∈ Subgroup.zpowers θ)) ⊆
      Finset.univ.filter (fun a : MulChar E ℂ => a ^ orderOf θ = 1) := by
    intro x hx
    obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp (Finset.mem_filter.mp hx).2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, pow_orderOf_eq_one,
      one_zpow]
  have hScard : orderOf θ ≤ (Finset.univ.filter (· ∈ Subgroup.zpowers θ)).card := by
    have := Nat.card_zpowers θ
    rw [← this, Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hEq := Finset.eq_of_subset_of_card_le hSsub (hScard.trans' hcard |>.trans' le_rfl)
  have hle : χ ∈ Subgroup.zpowers θ := by
    have hχ : χ ∈ Finset.univ.filter (fun a : MulChar E ℂ => a ^ orderOf θ = 1) := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact orderOf_dvd_iff_pow_eq_one.mp h
    rw [← hEq] at hχ
    exact (Finset.mem_filter.mp hχ).2
  have hm := hle
  rw [mem_zpowers_iff_mem_range_orderOf] at hm
  obtain ⟨e,he,heq⟩ := Finset.mem_image.mp hm
  exact ⟨e,Finset.mem_range.mp he,heq⟩

/-- A product character of exact order m has bounded jointly primitive exponents
relative to a single field character of exact order m. The support remains explicit. -/
theorem finiteField_product_character_exponents
    (E ι : Type*) [Field E] [Fintype E] [Fintype ι]
    (η : MulChar (ι → E) ℂ) {m : ℕ} (hm : 0< m)
    (horder : orderOf η=m) (hcard : m ∣ Fintype.card E-1) :
    ∃ θ : MulChar E ℂ, ∃ e : ι → ℕ,
      orderOf θ=m ∧ (∀ i, e i< m) ∧
      (∀ x : ι → E, (∀ i, x i≠0) → η x=θ (∏ i, x i^e i)) ∧
      (∀ d : ℕ, 0< d → (∀ i, m ∣ d*e i) → m ∣ d) ∧
      (∑ i, e i) ≤ m*Fintype.card ι := by
  classical
  obtain ⟨θ,hθ⟩ := MulChar.exists_mulChar_orderOf E hcard (Complex.isPrimitiveRoot_exp m hm.ne')
  have hk (i : ι) : orderOf (mulCharCoordinate η i) ∣ orderOf θ := by
    rw [hθ]
    apply orderOf_dvd_of_pow_eq_one
    exact mulCharCoordinate_pow_eq_one η hm (horder ▸ pow_orderOf_eq_one η) i
  choose e he heq using fun i => finiteField_mulChar_eq_pow_of_order_dvd E
    (mulCharCoordinate η i) θ (hk i)
  have hrep (x : ι → E) (hx : ∀ i, x i≠0) : η x=θ (∏ i, x i^e i) := by
    rw [mulChar_eq_prod_coordinates, map_prod]
    apply Finset.prod_congr rfl
    intro i _
    rw [← heq i, map_pow]
    exact MulChar.pow_apply_coe θ (e i) (Units.mk0 (x i) (hx i))
  refine ⟨θ,e,hθ,(fun i => hθ ▸ he i),hrep,?_,?_⟩
  · intro d hd hdiv
    rw [← horder]
    apply orderOf_dvd_of_pow_eq_one
    apply MulChar.ext
    intro u
    rw [MulChar.pow_apply_coe, MulChar.one_apply u.isUnit]
    rw [hrep _ (fun i => isUnit_iff_ne_zero.mp ((Pi.isUnit_iff.mp u.isUnit) i))]
    rw [map_prod, ← Finset.prod_pow]
    apply Finset.prod_eq_one
    intro i _
    rw [map_pow, ← pow_mul, Nat.mul_comm (e i) d]
    have hh : θ^(d*e i)=1 := orderOf_dvd_iff_pow_eq_one.mp (hθ ▸ hdiv i)
    have hi : IsUnit ((u : ι → E) i) := (Pi.isUnit_iff.mp u.isUnit) i
    have hh' := congrArg (fun χ : MulChar E ℂ => χ hi.unit) hh
    rw [MulChar.pow_apply_coe, MulChar.one_apply_coe] at hh'
    simpa only [hi.unit_spec] using hh'
  · calc
      (∑ i, e i) ≤ ∑ _i : ι, m := Finset.sum_le_sum (fun i _ => Nat.le_of_lt (hθ ▸ he i))
      _ = m*Fintype.card ι := by simp [Nat.mul_comm]
end
end ChowlaAndTwinPrimeOverFqT
