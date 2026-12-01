module

public import LeanEval.FiveTransitive.Lie2AHeis
public import Mathlib.Algebra.Group.Commutator

public section

namespace CFSG.Applications.LeanEval.FiveTransitive

attribute [local instance] commutatorElement

section Gen

variable {K : Type*} [Group K]

/-- Class-2 principle: if `Z` is centralised by `E = ⟨S⟩` and generators have commutators in `Z`,
all commutators of `E` lie in `Z`. -/
theorem hr_comm_mem {E Z : Subgroup K} {S : Set K} (hE : E = Subgroup.closure S)
    (hc : ∀ e ∈ E, ∀ c ∈ Z, Commute e c)
    (hS : ∀ s ∈ S, ∀ t ∈ S, ⁅s, t⁆ ∈ Z) : ∀ a ∈ E, ∀ b ∈ E, ⁅a, b⁆ ∈ Z := by
  subst hE
  have key : ∀ (a : K), a ∈ Subgroup.closure S → ∀ (b c : K), b ∈ Subgroup.closure S →
      ⁅a, c⁆ ∈ Z → ⁅a, b * c⁆ = ⁅a, b⁆ * ⁅a, c⁆ := by
    intro a ha b c hb hac
    have h1 : b * ⁅a, c⁆ * b⁻¹ = ⁅a, c⁆ := by
      have := (hc b hb _ hac).eq
      rw [this]; group
    calc ⁅a, b * c⁆ = ⁅a, b⁆ * (b * ⁅a, c⁆ * b⁻¹) := by
          simp only [commutatorElement_def]; group
      _ = _ := by rw [h1]
  intro a ha
  refine Subgroup.closure_induction (p := fun a _ => ∀ b ∈ Subgroup.closure S, ⁅a, b⁆ ∈ Z)
    ?_ ?_ ?_ ?_ ha
  · intro s hs b hb
    refine Subgroup.closure_induction (p := fun b _ => ⁅s, b⁆ ∈ Z) ?_ ?_ ?_ ?_ hb
    · intro t ht; exact hS s hs t ht
    · simp
    · intro b c hb' hc' ihb ihc
      rw [key s (Subgroup.subset_closure hs) b c hb' ihc]
      exact Z.mul_mem ihb ihc
    · intro b hb' ih
      have : ⁅s, b⁻¹⁆ = (⁅s, b⁆)⁻¹ := by
        have h := key s (Subgroup.subset_closure hs) b⁻¹ b (inv_mem hb') ih
        have h2 : ⁅s, b⁻¹ * b⁆ = 1 := by simp
        rw [h2] at h
        exact eq_inv_of_mul_eq_one_left h.symm
      rw [this]; exact Z.inv_mem ih
  · intro b _; simp
  · intro a a' ha ha' iha iha' b hb
    have h1 : ⁅a * a', b⁆ = (a * ⁅a', b⁆ * a⁻¹) * ⁅a, b⁆ := by
      simp only [commutatorElement_def]; group
    have h2 : a * ⁅a', b⁆ * a⁻¹ = ⁅a', b⁆ := by
      have := (hc a ha _ (iha' b hb)).eq
      rw [this]; group
    rw [h1, h2]; exact Z.mul_mem (iha' b hb) (iha b hb)
  · intro a ha iha b hb
    have h1 : ⁅a⁻¹, b⁆ = a⁻¹ * (⁅a, b⁆)⁻¹ * a := by
      simp only [commutatorElement_def]; group
    have h2 : a⁻¹ * (⁅a, b⁆)⁻¹ * a = (⁅a, b⁆)⁻¹ := by
      have := (hc a⁻¹ (inv_mem ha) _ (Z.inv_mem (iha b hb))).eq
      rw [this]; group
    rw [h1, h2]; exact Z.inv_mem (iha b hb)

/-- Bimultiplicativity of commutators in a class-2 situation. -/
theorem hr_comm_mul_left {E Z : Subgroup K} (hZE : Z ≤ E)
    (hc : ∀ e ∈ E, ∀ c ∈ Z, Commute e c)
    (hEZ : ∀ a ∈ E, ∀ b ∈ E, ⁅a, b⁆ ∈ Z) {a a' b : K} (ha : a ∈ E) (ha' : a' ∈ E) (hb : b ∈ E) :
    ⁅a * a', b⁆ = ⁅a, b⁆ * ⁅a', b⁆ := by
  have h1 : ⁅a * a', b⁆ = (a * ⁅a', b⁆ * a⁻¹) * ⁅a, b⁆ := by
    simp only [commutatorElement_def]; group
  have h2 : a * ⁅a', b⁆ * a⁻¹ = ⁅a', b⁆ := by
    have := (hc a ha _ (hEZ a' ha' b hb)).eq
    rw [this]; group
  rw [h1, h2]
  exact (hc _ (hZE (hEZ a ha b hb)) _ (hEZ a' ha' b hb)).eq.symm

theorem hr_comm_mul_right {E Z : Subgroup K} (hZE : Z ≤ E)
    (hc : ∀ e ∈ E, ∀ c ∈ Z, Commute e c)
    (hEZ : ∀ a ∈ E, ∀ b ∈ E, ⁅a, b⁆ ∈ Z) {a b b' : K} (ha : a ∈ E) (hb : b ∈ E) (hb' : b' ∈ E) :
    ⁅a, b * b'⁆ = ⁅a, b⁆ * ⁅a, b'⁆ := by
  have h2 : b * ⁅a, b'⁆ * b⁻¹ = ⁅a, b'⁆ := by
    have := (hc b hb _ (hEZ a ha b' hb')).eq
    rw [this]; group
  calc ⁅a, b * b'⁆ = ⁅a, b⁆ * (b * ⁅a, b'⁆ * b⁻¹) := by
        simp only [commutatorElement_def]; group
    _ = _ := by rw [h2]

theorem hr_comm_inv_left {E Z : Subgroup K} (hZE : Z ≤ E)
    (hc : ∀ e ∈ E, ∀ c ∈ Z, Commute e c)
    (hEZ : ∀ a ∈ E, ∀ b ∈ E, ⁅a, b⁆ ∈ Z) {a b : K} (ha : a ∈ E) (hb : b ∈ E) :
    ⁅a⁻¹, b⁆ = (⁅a, b⁆)⁻¹ := by
  have := hr_comm_mul_left hZE hc hEZ (inv_mem ha) ha hb
  rw [inv_mul_cancel, show ⁅(1 : K), b⁆ = 1 by simp] at this
  exact eq_inv_of_mul_eq_one_left this.symm

theorem hr_comm_inv_right {E Z : Subgroup K} (hZE : Z ≤ E)
    (hc : ∀ e ∈ E, ∀ c ∈ Z, Commute e c)
    (hEZ : ∀ a ∈ E, ∀ b ∈ E, ⁅a, b⁆ ∈ Z) {a b : K} (ha : a ∈ E) (hb : b ∈ E) :
    ⁅a, b⁻¹⁆ = (⁅a, b⁆)⁻¹ := by
  have := hr_comm_mul_right hZE hc hEZ ha (inv_mem hb) hb
  rw [inv_mul_cancel, show ⁅a, (1 : K)⁆ = 1 by simp] at this
  exact eq_inv_of_mul_eq_one_left this.symm

end Gen

end CFSG.Applications.LeanEval.FiveTransitive
