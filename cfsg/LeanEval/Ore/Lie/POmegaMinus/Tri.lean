module

public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Data.Matrix.Diagonal
public import Mathlib.Algebra.GroupWithZero.Units.Fintype
public import LeanEval.Ore.Lie.G2.Regular

/-!
# Generic unitriangular subgroups and regularity of a diagonal element
-/

public section

namespace CFSG.LeanEval.Ore.Tri

open Matrix

variable {ι : Type} [Fintype ι] [DecidableEq ι] {K : Type} [Field K]

/-- Matrix-level predicate: unit diagonal, zero below the `pos`-order, identity on the block `M`. -/
@[expose] def TriM (pos : ι → ℤ) (M : Set ι) (A : Matrix ι ι K) : Prop :=
  (∀ i, A i i = 1) ∧ (∀ i j, pos j < pos i → A i j = 0) ∧
    (∀ i ∈ M, ∀ j ∈ M, i ≠ j → A i j = 0)

theorem TriM.mul {pos : ι → ℤ} (hpos : Function.Injective pos) {M : Set ι}
    (hconv : ∀ i ∈ M, ∀ j ∈ M, ∀ k, pos i < pos k → pos k < pos j → k ∈ M)
    {A B : Matrix ι ι K} (hA : TriM pos M A) (hB : TriM pos M B) : TriM pos M (A * B) := by
  obtain ⟨hA1, hA2, hA3⟩ := hA
  obtain ⟨hB1, hB2, hB3⟩ := hB
  refine ⟨fun i => ?_, fun i j hij => ?_, fun i hi j hj hne => ?_⟩
  · rw [Matrix.mul_apply, Finset.sum_eq_single i]
    · simp [hA1, hB1]
    · intro k _ hk
      rcases lt_or_gt_of_ne (fun h => hk (hpos h)) with h | h
      · simp [hA2 i k h]
      · simp [hB2 k i h]
    · simp
  · rw [Matrix.mul_apply]
    refine Finset.sum_eq_zero fun k _ => ?_
    by_cases h : pos k < pos i
    · simp [hA2 i k h]
    · simp [hB2 k j (lt_of_lt_of_le hij (not_lt.1 h))]
  · rw [Matrix.mul_apply]
    refine Finset.sum_eq_zero fun k _ => ?_
    by_cases hki : k = i
    · subst hki; simp [hB3 _ hi j hj hne]
    by_cases hkj : k = j
    · subst hkj; simp [hA3 i hi _ hj hne]
    by_cases h1 : pos k < pos i
    · simp [hA2 i k h1]
    by_cases h2 : pos j < pos k
    · simp [hB2 k j h2]
    have h1' : pos i < pos k := lt_of_le_of_ne (not_lt.1 h1) (fun h => hki (hpos h).symm)
    have h2' : pos k < pos j := lt_of_le_of_ne (not_lt.1 h2) (fun h => hkj (hpos h))
    have hk := hconv i hi j hj k h1' h2'
    simp [hA3 i hi k hk (Ne.symm hki)]

/-- The diagonal element of `GL ι K` with entries `d`. -/
@[expose] def diagGL (d : ι → Kˣ) : GL ι K :=
  ⟨diagonal fun i => (d i : K), diagonal fun i => (((d i)⁻¹ : Kˣ) : K),
    by rw [diagonal_mul_diagonal]; simp,
    by rw [diagonal_mul_diagonal]; simp⟩

theorem coe_diagGL (d : ι → Kˣ) : ((diagGL d : GL ι K) : Matrix ι ι K) = diagonal fun i => (d i : K) :=
  rfl

theorem coe_diagGL_inv (d : ι → Kˣ) :
    ((diagGL d : GL ι K)⁻¹ : GL ι K).val = diagonal fun i => (((d i)⁻¹ : Kˣ) : K) := rfl

variable [Finite K]

/-- The group of `Ω`-elements that are `pos`-unitriangular with identity block on `M`. -/
@[expose] def triSub (Ω : Subgroup (GL ι K)) (pos : ι → ℤ) (hpos : Function.Injective pos) (M : Set ι)
    (hconv : ∀ i ∈ M, ∀ j ∈ M, ∀ k, pos i < pos k → pos k < pos j → k ∈ M) :
    Subgroup (GL ι K) :=
  haveI : Finite (Matrix ι ι K) := inferInstanceAs (Finite (ι → ι → K))
  let sm : Submonoid (GL ι K) :=
    { carrier := {A | A ∈ Ω ∧ TriM pos M (A : Matrix ι ι K)}
      one_mem' := ⟨Ω.one_mem, by
        refine ⟨fun i => by simp, fun i j h => ?_, fun i _ j _ hne => ?_⟩
        · have : i ≠ j := fun e => by subst e; exact lt_irrefl _ h
          simp [Matrix.one_apply, this]
        · simp [Matrix.one_apply, hne]⟩
      mul_mem' := fun {a b} ha hb => ⟨Ω.mul_mem ha.1 hb.1, by
        simpa using TriM.mul hpos hconv ha.2 hb.2⟩ }
  { sm with
    inv_mem' := fun {x} hx => by
      haveI : Finite (GL ι K) := inferInstance
      have hn : 0 < orderOf x := orderOf_pos x
      have : x⁻¹ = x ^ (orderOf x - 1) := by
        apply inv_eq_of_mul_eq_one_right
        rw [← pow_succ', Nat.sub_add_cancel hn, pow_orderOf_eq_one]
      rw [this]
      exact sm.pow_mem hx _ }

theorem mem_triSub {Ω : Subgroup (GL ι K)} {pos : ι → ℤ} {hpos : Function.Injective pos}
    {M : Set ι} {hconv} {A : GL ι K} :
    A ∈ triSub Ω pos hpos M hconv ↔ A ∈ Ω ∧ TriM pos M (A : Matrix ι ι K) := Iff.rfl

theorem conj_diag_entry (d : ι → Kˣ) (u : GL ι K) (i j : ι) :
    ((diagGL d * u * (diagGL d)⁻¹ : GL ι K) : Matrix ι ι K) i j =
      (d i : K) * (u : Matrix ι ι K) i j * ((d j)⁻¹ : Kˣ) := by
  rw [Units.val_mul, Units.val_mul, coe_diagGL, coe_diagGL_inv, Matrix.mul_diagonal,
    Matrix.diagonal_mul]

/-- Regularity: a diagonal `h` that normalises `Ω` and separates all index pairs outside `M`
acts fixed-point-freely on the `pos`-unitriangular group. -/
theorem reg_aux (Ω : Subgroup (GL ι K)) (pos : ι → ℤ) (hpos : Function.Injective pos) (M : Set ι)
    (hconv : ∀ i ∈ M, ∀ j ∈ M, ∀ k, pos i < pos k → pos k < pos j → k ∈ M)
    (d : ι → Kˣ) (hN : ∀ u ∈ Ω, diagGL d * u * (diagGL d)⁻¹ ∈ Ω)
    (hsep : ∀ i j, i ≠ j → ¬ (i ∈ M ∧ j ∈ M) → d i ≠ d j) :
    (∀ u ∈ triSub Ω pos hpos M hconv, diagGL d * u * (diagGL d)⁻¹ ∈ triSub Ω pos hpos M hconv) ∧
    (∀ u ∈ triSub Ω pos hpos M hconv, diagGL d * u = u * diagGL d → u = 1) := by
  constructor
  · intro u hu
    obtain ⟨huΩ, h1, h2, h3⟩ := hu
    refine ⟨hN u huΩ, fun i => ?_, fun i j hij => ?_, fun i hi j hj hne => ?_⟩
    · rw [conj_diag_entry, h1]; simp
    · rw [conj_diag_entry, h2 i j hij]; simp
    · rw [conj_diag_entry, h3 i hi j hj hne]; simp
  · intro u hu hc
    obtain ⟨huΩ, h1, h2, h3⟩ := hu
    have hc' := congrArg (fun x : GL ι K => (x : Matrix ι ι K)) hc
    simp only [Units.val_mul, coe_diagGL, Matrix.diagonal_mul, Matrix.mul_diagonal] at hc'
    refine Units.ext (Matrix.ext fun i j => ?_)
    have e := congrFun (congrFun hc' i) j
    rw [Matrix.diagonal_mul, Matrix.mul_diagonal] at e
    by_cases hij : i = j
    · subst hij; simp [h1]
    · have : (u : Matrix ι ι K) i j = 0 := by
        by_cases hM : i ∈ M ∧ j ∈ M
        · exact h3 i hM.1 j hM.2 hij
        · have hd := hsep i j hij hM
          have : ((d i : K) - (d j : K)) * (u : Matrix ι ι K) i j = 0 := by linear_combination e
          rcases mul_eq_zero.1 this with h | h
          · exact absurd (Units.ext (sub_eq_zero.1 h)) hd
          · exact h
      simp [this, Matrix.one_apply, hij]

/-- Conclusion for `U`. -/
theorem reg_U (Ω : Subgroup (GL ι K)) (pos : ι → ℤ) (hpos : Function.Injective pos) (M : Set ι)
    (hconv : ∀ i ∈ M, ∀ j ∈ M, ∀ k, pos i < pos k → pos k < pos j → k ∈ M)
    (d : ι → Kˣ) (hN : ∀ u ∈ Ω, diagGL d * u * (diagGL d)⁻¹ ∈ Ω)
    (hsep : ∀ i j, i ≠ j → ¬ (i ∈ M ∧ j ∈ M) → d i ≠ d j) :
    ∀ u ∈ triSub Ω pos hpos M hconv, ∃ x ∈ triSub Ω pos hpos M hconv,
      u = x⁻¹ * diagGL d * x * (diagGL d)⁻¹ := by
  obtain ⟨hn, hc⟩ := reg_aux Ω pos hpos M hconv d hN hsep
  haveI : Finite (Matrix ι ι K) := inferInstanceAs (Finite (ι → ι → K))
  haveI : Finite (GL ι K) := inferInstance
  have := exists_regU (triSub Ω pos hpos M hconv) (diagGL d)
    (by intro u hu; have := hn u hu; simpa [mul_assoc] using this) hc
  exact this

/-- Conclusion for `V` (same group, other orientation). -/
theorem reg_V (Ω : Subgroup (GL ι K)) (pos : ι → ℤ) (hpos : Function.Injective pos) (M : Set ι)
    (hconv : ∀ i ∈ M, ∀ j ∈ M, ∀ k, pos i < pos k → pos k < pos j → k ∈ M)
    (d : ι → Kˣ) (hN : ∀ u ∈ Ω, diagGL d * u * (diagGL d)⁻¹ ∈ Ω)
    (hsep : ∀ i j, i ≠ j → ¬ (i ∈ M ∧ j ∈ M) → d i ≠ d j) :
    ∀ v ∈ triSub Ω pos hpos M hconv, ∃ y ∈ triSub Ω pos hpos M hconv,
      v = diagGL d * y * (diagGL d)⁻¹ * y⁻¹ := by
  obtain ⟨hn, hc⟩ := reg_aux Ω pos hpos M hconv d hN hsep
  haveI : Finite (Matrix ι ι K) := inferInstanceAs (Finite (ι → ι → K))
  haveI : Finite (GL ι K) := inferInstance
  exact exists_regV (triSub Ω pos hpos M hconv) (diagGL d)
    (by intro u hu; have := hn u hu; simpa [mul_assoc] using this) hc

end CFSG.LeanEval.Ore.Tri
