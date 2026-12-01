module

public import LeanEval.RamanujanPetersson.RamanujanPeterssonDraft.Modular.Deuring.Hurwitz.RedForms
public import LeanEval.RamanujanPetersson.RamanujanPeterssonDraft.Modular.Deuring.Hurwitz.Cosets
public import Mathlib.Algebra.BigOperators.Finprod

set_option maxSynthPendingDepth 3

/-!
# Auxiliary lemmas for the Hecke identity
-/

@[expose] public section

namespace RamanujanPetersson

open Matrix Function

namespace QForm

theorem eval_pos {Q : QForm} (ha : 0 < Q.1) (hD : 0 < Q.disc) {x y : ℤ} (h : (x, y) ≠ (0, 0)) :
    0 < Q.eval x y := by
  obtain ⟨a, b, c⟩ := Q
  simp only [eval, disc] at *
  have h4 : 0 < 4 * a * (a * x ^ 2 + b * x * y + c * y ^ 2) := by
    have e : 4 * a * (a * x ^ 2 + b * x * y + c * y ^ 2)
        = (2 * a * x + b * y) ^ 2 + (4 * a * c - b ^ 2) * y ^ 2 := by ring
    rw [e]
    by_cases hy : y = 0
    · have hx : x ≠ 0 := by
        rintro rfl; exact h (by simp [hy])
      subst hy
      have : 0 < (2 * a * x) ^ 2 := by positivity
      simpa using this
    · have : 0 < (4 * a * c - b ^ 2) * y ^ 2 := by positivity
      nlinarith [sq_nonneg (2 * a * x + b * y)]
  have : 0 < 4 * a := by omega
  exact pos_of_mul_pos_right h4 this.le

theorem comp_pos {Q : QForm} (ha : 0 < Q.1) (hD : 0 < Q.disc) {g : M2} (hg : g.det ≠ 0) :
    0 < (Q.comp g).1 ∧ 0 < (Q.comp g).disc := by
  refine ⟨?_, ?_⟩
  · apply eval_pos ha hD
    intro h
    simp only [Prod.mk.injEq] at h
    apply hg
    rw [Matrix.det_fin_two]
    rw [h.1, h.2]; ring
  · rw [disc_comp]; positivity

theorem dvd_iff {m : ℤ} {Q : QForm} : Dvd m Q ↔ ∃ Q0 : QForm, Q = Q0.smul m := by
  obtain ⟨a, b, c⟩ := Q
  constructor
  · rintro ⟨⟨x, hx⟩, ⟨y, hy⟩, ⟨z, hz⟩⟩
    exact ⟨(x, y, z), by simp only [smul, Prod.mk.injEq] at *; refine ⟨?_, ?_, ?_⟩ <;> linarith⟩
  · rintro ⟨⟨x, y, z⟩, h⟩
    simp only [smul, Prod.mk.injEq] at h
    obtain ⟨h1, h2, h3⟩ := h
    exact ⟨⟨x, by simp only [h1]⟩, ⟨y, by simp only [h2]⟩, ⟨z, by simp only [h3]⟩⟩

theorem smul_def (m : ℤ) (Q : QForm) : Q.smul m = (m * Q.1, m * Q.2.1, m * Q.2.2) := rfl

theorem smul_injective {m : ℤ} (hm : m ≠ 0) : Function.Injective (smul m) := by
  rintro ⟨a, b, c⟩ ⟨a', b', c'⟩ h
  simp only [smul, Prod.mk.injEq] at h
  obtain ⟨h1, h2, h3⟩ := h
  simp only [Prod.mk.injEq]
  exact ⟨mul_left_cancel₀ hm h1, mul_left_cancel₀ hm h2, mul_left_cancel₀ hm h3⟩

theorem smul_disc (m : ℤ) (Q : QForm) : (Q.smul m).disc = m ^ 2 * Q.disc := by
  simp only [smul, disc]; ring

theorem dvd_comp {m : ℤ} {Q : QForm} (h : Dvd m Q) (g : M2) : Dvd m (Q.comp g) := by
  obtain ⟨Q0, rfl⟩ := dvd_iff.1 h
  rw [comp_smul]
  exact dvd_iff.2 ⟨_, rfl⟩

theorem dvd_comp_gam {m : ℤ} {Q : QForm} (γ : Gam) : Dvd m (Q.comp (γ : M2)) ↔ Dvd m Q := by
  refine ⟨fun h => ?_, fun h => dvd_comp h _⟩
  have := dvd_comp h ((γ⁻¹ : Gam) : M2)
  rwa [comp_comp, ← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel, Matrix.SpecialLinearGroup.coe_one,
    comp_one] at this

theorem div_smul {m : ℤ} (hm : m ≠ 0) (Q : QForm) : (Q.smul m).div m = Q := by
  obtain ⟨a, b, c⟩ := Q
  simp [smul, div, Int.mul_ediv_cancel_left _ hm]

theorem smul_div {m : ℤ} {Q : QForm} (h : Dvd m Q) : (Q.div m).smul m = Q := by
  obtain ⟨Q0, rfl⟩ := dvd_iff.1 h
  obtain ⟨a, b, c⟩ := Q0
  by_cases hm : m = 0
  · subst hm; simp [smul]
  · simp [smul, div, Int.mul_ediv_cancel_left _ hm]

theorem comp_div {m : ℤ} {Q : QForm} (hm : m ≠ 0) (h : Dvd m Q) (g : M2) :
    (Q.div m).comp g = (Q.comp g).div m := by
  obtain ⟨Q0, rfl⟩ := dvd_iff.1 h
  rw [div_smul hm, comp_smul, div_smul hm]

end QForm

/-! ### The adjugate pairing -/

theorem comp_adj_iff {p : ℤ} (hp : p ≠ 0) {X : M2} (hX : X.det = p) (Q Q' : QForm) :
    Q.comp X = Q'.smul (p ^ 2) ↔ Q = Q'.comp X.adjugate := by
  have h1 : X * X.adjugate = p • (1 : M2) := by rw [Matrix.mul_adjugate, hX]
  have h2 : X.adjugate * X = p • (1 : M2) := by rw [Matrix.adjugate_mul, hX]
  constructor
  · intro h
    have := congrArg (fun R => R.comp X.adjugate) h
    simp only [QForm.comp_comp, h1, QForm.comp_scalar, QForm.comp_smul] at this
    exact QForm.smul_injective (pow_ne_zero 2 hp) this
  · intro h
    rw [h, QForm.comp_comp, h2, QForm.comp_scalar]

end RamanujanPetersson
