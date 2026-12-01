module

public import LeanEval.DirichletWeyl.WeylBoundDraft.LocalCharacterSum
public import Mathlib.NumberTheory.MulChar.Basic
public import Mathlib.NumberTheory.MulChar.Lemmas
public import Mathlib.FieldTheory.Finite.Basic

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 400000

/-!
# The Petrow–Young character sum over a finite field: the fibre form (BLUEPRINT-CS.md, N0.1–N0.2)

For a finite field `K` and multiplicative characters `χ ψ : MulChar K ℂ`,
`sumS χ ψ = Σ_{t,u} χ(t) χ̄(t+1) χ̄(u) χ(u+1) ψ(ut-1)` (for `K = ZMod p` this is
`localCharacterSum`). We rewrite it as `ψ(-1) Σ_r ψ(r) χ(1-r) I(r)` with the fibre sum `I(r) = Σ_w
χ(w) χ̄(w-1) χ̄(rw-1)`, in which `χ` only enters the fibre sum and `ψ` only a rank-one base twist.
Working over an arbitrary finite field is needed later (trace formula over all extensions
`𝔽_{p^n}`).
-/

@[expose] public section

namespace DirichletWeylBound.CharSum

open Complex

local notation "conj" => starRingEnd ℂ

variable {K : Type*} [Field K] [Fintype K] [DecidableEq K]

/-- The Petrow–Young sum over a finite field. -/
noncomputable def sumS (χ ψ : MulChar K ℂ) : ℂ :=
  ∑ t : K, ∑ u : K, χ t * conj (χ (t + 1)) * conj (χ u) * χ (u + 1) * ψ (u * t - 1)

/-- Over `ZMod p` the finite-field sum is the ported `localCharacterSum`. -/
theorem localCharacterSum_eq_sumS {p : ℕ} [Fact p.Prime] (χ ψ : DirichletCharacter ℂ p) :
    localCharacterSum χ ψ = sumS (K := ZMod p) χ ψ := rfl

/-- The fibre sum `I(r) = Σ_w χ(w) χ̄(w-1) χ̄(rw-1)`. -/
noncomputable def fibreSum (χ : MulChar K ℂ) (r : K) : ℂ :=
  ∑ w : K, χ w * conj (χ (w - 1)) * conj (χ (r * w - 1))


theorem conj_apply_inv (χ : MulChar K ℂ) (a : K) : conj (χ a) = χ a⁻¹ := by
  have := MulChar.star_apply' χ a
  rw [MulChar.inv_apply'] at this
  exact this

theorem apply_mul_conj (χ : MulChar K ℂ) (a b : K) : χ a * conj (χ b) = χ (a / b) := by
  rw [conj_apply_inv, ← map_mul, div_eq_mul_inv]

theorem sumS_term (χ ψ : MulChar K ℂ) (t u : K) :
    χ t * conj (χ (t + 1)) * conj (χ u) * χ (u + 1) * ψ (u * t - 1) =
      χ (t / (t + 1) * ((u + 1) / u)) * ψ (u * t - 1) := by
  have : χ t * conj (χ (t + 1)) * conj (χ u) * χ (u + 1) =
      (χ t * conj (χ (t + 1))) * (χ (u + 1) * conj (χ u)) := by ring
  rw [this, apply_mul_conj, apply_mul_conj, ← map_mul]

theorem quad_term (χ ψ : MulChar K ℂ) (d x y : K) :
    χ d * (ψ x * conj (ψ (x - 1))) * conj (ψ y * conj (ψ (y - 1))) =
      χ d * ψ (x / (x - 1) * ((y - 1) / y)) := by
  have : conj (ψ y * conj (ψ (y - 1))) = ψ (y - 1) * conj (ψ y) := by
    rw [map_mul, Complex.conj_conj, mul_comm]
  have h2 : χ d * (ψ x * conj (ψ (x - 1))) * conj (ψ y * conj (ψ (y - 1))) =
      χ d * ((ψ x * conj (ψ (x - 1))) * (ψ (y - 1) * conj (ψ y))) := by rw [this]; ring
  rw [h2, apply_mul_conj, apply_mul_conj, ← map_mul]

theorem fibre_term (χ ψ : MulChar K ℂ) (r w : K) :
    ψ r * χ (1 - r) * (χ w * conj (χ (w - 1)) * conj (χ (r * w - 1))) =
      χ ((1 - r) * (w / (w - 1) / (r * w - 1))) * ψ r := by
  rw [apply_mul_conj, apply_mul_conj, map_mul]; ring

theorem sumS_eq_prod (χ ψ : MulChar K ℂ) :
    sumS χ ψ = ∑ z : K × K, χ z.1 * conj (χ (z.1 + 1)) * conj (χ z.2) * χ (z.2 + 1) *
      ψ (z.2 * z.1 - 1) := by
  unfold sumS
  exact (Fintype.sum_prod_type' _).symm

/-- The `(t,u)`-term of `sumS` equals the `(x,y)`-term of the quadratic form. -/
theorem sumS_term_eq (χ ψ : MulChar K ℂ) (x y : K) (hx1 : x ≠ 1) (hy : y ≠ 0)
    (hy1 : y ≠ 1) :
    χ ((y - x) / (x - 1)) * conj (χ ((y - x) / (x - 1) + 1)) * conj (χ (-1 / y)) *
        χ (-1 / y + 1) * ψ (-1 / y * ((y - x) / (x - 1)) - 1) =
      ψ (-1) * (χ (x - y) * (ψ x * conj (ψ (x - 1))) * conj (ψ y * conj (ψ (y - 1)))) := by
  have h1 : x - 1 ≠ 0 := sub_ne_zero.2 hx1
  have h2 : y - 1 ≠ 0 := sub_ne_zero.2 hy1
  rw [sumS_term, quad_term]
  have e1 : (y - x) / (x - 1) / ((y - x) / (x - 1) + 1) * ((-1 / y + 1) / (-1 / y)) = x - y := by
    have : (y - x) / (x - 1) + 1 = (y - 1) / (x - 1) := by field_simp; ring
    rw [this]
    by_cases hxy : y - x = 0
    · have : x = y := (sub_eq_zero.1 hxy).symm
      subst this; simp
    · field_simp; ring
  have e2 : -1 / y * ((y - x) / (x - 1)) - 1 = -1 * (x / (x - 1) * ((y - 1) / y)) := by
    field_simp; ring
  rw [e1, e2, map_mul]; ring


theorem ne_zero_of_quad (χ ψ : MulChar K ℂ) (x y : K)
    (h : ψ (-1) * (χ (x - y) * (ψ x * conj (ψ (x - 1))) * conj (ψ y * conj (ψ (y - 1)))) ≠ 0) :
    x ≠ 0 ∧ x ≠ 1 ∧ y ≠ 0 ∧ y ≠ 1 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> rintro rfl <;> apply h <;> simp [MulChar.map_zero]

theorem ne_zero_of_sumS (χ ψ : MulChar K ℂ) (t u : K)
    (h : χ t * conj (χ (t + 1)) * conj (χ u) * χ (u + 1) * ψ (u * t - 1) ≠ 0) :
    t + 1 ≠ 0 ∧ u ≠ 0 ∧ u + 1 ≠ 0 ∧ u * t - 1 ≠ 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> intro h0 <;> apply h <;> simp [h0, MulChar.map_zero]

theorem back_y {y : K} (hy : y ≠ 0) : y = -1 / (-1 / y) := by field_simp

theorem back_x {x y : K} (hx1 : x ≠ 1) (hy1 : y ≠ 1) :
    x = ((y - x) / (x - 1) + y) / ((y - x) / (x - 1) + 1) := by
  have h1 : x - 1 ≠ 0 := sub_ne_zero.2 hx1
  have h2 : y - 1 ≠ 0 := sub_ne_zero.2 hy1
  have e1 : (y - x) / (x - 1) + 1 = (y - 1) / (x - 1) := by field_simp; ring
  have e2 : (y - x) / (x - 1) + y = x * (y - 1) / (x - 1) := by field_simp; ring
  rw [e1, e2]; field_simp

theorem quadraticForm_eq_sumS (χ ψ : MulChar K ℂ) :
    ψ (-1) * ∑ x : K, ∑ y : K,
      χ (x - y) * (ψ x * conj (ψ (x - 1))) * conj (ψ y * conj (ψ (y - 1))) = sumS χ ψ := by
  rw [sumS_eq_prod, Finset.mul_sum]
  simp_rw [Finset.mul_sum]
  rw [← Fintype.sum_prod_type' (fun x y => ψ (-1) * (χ (x - y) * (ψ x * conj (ψ (x - 1))) *
    conj (ψ y * conj (ψ (y - 1)))))]
  refine Finset.sum_bij_ne_zero (fun z _ _ => ((z.2 - z.1) / (z.1 - 1), -1 / z.2)) ?_ ?_ ?_ ?_
  · intros; exact Finset.mem_univ _
  · rintro ⟨x1, y1⟩ _ h1 ⟨x2, y2⟩ _ h2 he
    obtain ⟨-, hx1, hy0, hy1⟩ := ne_zero_of_quad χ ψ _ _ h1
    obtain ⟨-, hx2, hy0', hy1'⟩ := ne_zero_of_quad χ ψ _ _ h2
    simp only [Prod.mk.injEq] at he ⊢
    obtain ⟨ht, hu⟩ := he
    dsimp only at hx1 hy0 hy1 hx2 hy0' hy1'
    have hy : y1 = y2 := (back_y hy0).trans ((congrArg (fun a => -1 / a) hu).trans
        (back_y hy0').symm)
    subst hy
    exact ⟨(back_x hx1 hy1).trans ((congrArg (fun t => (t + y1) / (t + 1)) ht).trans
      (back_x hx2 hy1).symm), rfl⟩
  · rintro ⟨t, u⟩ _ hb
    obtain ⟨ht1, hu0, hu1, htu⟩ := ne_zero_of_sumS χ ψ t u hb
    have hy0 : -1 / u ≠ 0 := by simpa using hu0
    have hy1 : -1 / u ≠ 1 := by
      intro h; apply hu1; field_simp at h; linear_combination -h
    set y := -1 / u with hy
    have hx1 : (t + y) / (t + 1) ≠ 1 := by
      intro h
      rw [div_eq_one_iff_eq ht1] at h
      exact hy1 (by linear_combination h)
    have hx1' : (t + y) / (t + 1) - 1 ≠ 0 := sub_ne_zero.2 hx1
    have hxe : (y - (t + y) / (t + 1)) / ((t + y) / (t + 1) - 1) = t := by
      have e1 : (t + y) / (t + 1) - 1 = (y - 1) / (t + 1) := by field_simp; ring
      have e2 : y - (t + y) / (t + 1) = t * (y - 1) / (t + 1) := by field_simp; ring
      have : y - 1 ≠ 0 := sub_ne_zero.2 hy1
      rw [e1, e2]; field_simp
    have hye : -1 / y = u := by rw [hy]; field_simp
    have heq := sumS_term_eq χ ψ ((t + y) / (t + 1)) y hx1 hy0 hy1
    rw [hxe, hye] at heq
    have hne : ψ (-1) * (χ ((t + y) / (t + 1) - y) * (ψ ((t + y) / (t + 1)) *
        conj (ψ ((t + y) / (t + 1) - 1))) * conj (ψ y * conj (ψ (y - 1)))) ≠ 0 := by
      rw [← heq]; exact hb
    exact ⟨((t + y) / (t + 1), y), Finset.mem_univ _, hne, by simp only [hxe, hye]⟩
  · rintro ⟨x, y⟩ _ h
    obtain ⟨-, hx1, hy0, hy1⟩ := ne_zero_of_quad χ ψ _ _ h
    exact (sumS_term_eq χ ψ x y hx1 hy0 hy1).symm

/-- **(I1)+(I2)** `S = ψ(-1) Σ_{x,y} χ(x-y) F(x) F̄(y)`, `F(x) = ψ(x) ψ̄(x-1)`.
Bijection `(x,y) ↔ (t,u)`: `t = (y-x)/(x-1)`, `u = -1/y`; inverse `y = -1/u`, `x = (t+y)/(t+1)`
(terms where some character argument vanishes are zero on both sides). Checked numerically. -/
theorem sumS_eq_quadraticForm (hK : ringChar K ≠ 2) (χ ψ : MulChar K ℂ) (hχ : χ ≠ 1) (hψ : ψ ≠ 1) :
    sumS χ ψ = ψ (-1) * ∑ x : K, ∑ y : K,
      χ (x - y) * (ψ x * conj (ψ (x - 1))) * conj (ψ y * conj (ψ (y - 1))) :=
  (quadraticForm_eq_sumS χ ψ).symm

theorem ne_zero_of_quad' (χ ψ : MulChar K ℂ) (x y : K)
    (h : χ (x - y) * (ψ x * conj (ψ (x - 1))) * conj (ψ y * conj (ψ (y - 1))) ≠ 0) :
    x ≠ 0 ∧ x ≠ 1 ∧ y ≠ 0 ∧ y ≠ 1 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> rintro rfl <;> apply h <;> simp [MulChar.map_zero]

theorem ne_zero_of_fibre (χ ψ : MulChar K ℂ) (r w : K)
    (h : ψ r * χ (1 - r) * (χ w * conj (χ (w - 1)) * conj (χ (r * w - 1))) ≠ 0) :
    r ≠ 0 ∧ r ≠ 1 ∧ w ≠ 0 ∧ w ≠ 1 ∧ r * w ≠ 1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> intro h0 <;> apply h
  · simp [h0, MulChar.map_zero]
  · simp [h0, MulChar.map_zero]
  · simp [h0, MulChar.map_zero]
  · simp [h0, MulChar.map_zero]
  · simp [h0, MulChar.map_zero]

theorem fibre_value (χ ψ : MulChar K ℂ) (x y : K) (hx1 : x ≠ 1) (hy : y ≠ 0) (hy1 : y ≠ 1) :
    χ (x - y) * (ψ x * conj (ψ (x - 1))) * conj (ψ y * conj (ψ (y - 1))) =
      ψ (x * (y - 1) / ((x - 1) * y)) * χ (1 - x * (y - 1) / ((x - 1) * y)) *
        (χ (y / (y - 1)) * conj (χ (y / (y - 1) - 1)) *
          conj (χ (x * (y - 1) / ((x - 1) * y) * (y / (y - 1)) - 1))) := by
  have h1 : x - 1 ≠ 0 := sub_ne_zero.2 hx1
  have h2 : y - 1 ≠ 0 := sub_ne_zero.2 hy1
  rw [quad_term, fibre_term]
  have e1 : x / (x - 1) * ((y - 1) / y) = x * (y - 1) / ((x - 1) * y) := by
    rw [div_mul_div_comm]
  have e2 : (1 - x * (y - 1) / ((x - 1) * y)) *
      (y / (y - 1) / (y / (y - 1) - 1) / (x * (y - 1) / ((x - 1) * y) * (y / (y - 1)) - 1)) =
        x - y := by
    have a1 : x * (y - 1) / ((x - 1) * y) * (y / (y - 1)) - 1 = 1 / (x - 1) := by
      field_simp; ring
    have a2 : y / (y - 1) - 1 = 1 / (y - 1) := by field_simp; ring
    rw [a1, a2]; field_simp; ring
  rw [e1, e2, mul_comm]

theorem fibre_back (x y : K) (hx1 : x ≠ 1) (hy : y ≠ 0) (hy1 : y ≠ 1) :
    (x * (y - 1) / ((x - 1) * y)) * (y / (y - 1)) = x / (x - 1) ∧
    (x * (y - 1) / ((x - 1) * y)) * (y / (y - 1)) - 1 = 1 / (x - 1) ∧
    y / (y - 1) - 1 = 1 / (y - 1) := by
  have h1 : x - 1 ≠ 0 := sub_ne_zero.2 hx1
  have h2 : y - 1 ≠ 0 := sub_ne_zero.2 hy1
  refine ⟨?_, ?_, ?_⟩ <;> field_simp <;> ring

theorem quadraticForm_eq_fibre (χ ψ : MulChar K ℂ) :
    ∑ x : K, ∑ y : K, χ (x - y) * (ψ x * conj (ψ (x - 1))) * conj (ψ y * conj (ψ (y - 1))) =
      ∑ r : K, ψ r * χ (1 - r) * fibreSum χ r := by
  unfold fibreSum
  simp_rw [Finset.mul_sum]
  rw [← Fintype.sum_prod_type' (fun x y => χ (x - y) * (ψ x * conj (ψ (x - 1))) *
    conj (ψ y * conj (ψ (y - 1)))), ← Fintype.sum_prod_type' (fun r w => ψ r * χ (1 - r) *
    (χ w * conj (χ (w - 1)) * conj (χ (r * w - 1))))]
  refine Finset.sum_bij_ne_zero
    (fun z _ _ => (z.1 * (z.2 - 1) / ((z.1 - 1) * z.2), z.2 / (z.2 - 1))) ?_ ?_ ?_ ?_
  · intros; exact Finset.mem_univ _
  · rintro ⟨x1, y1⟩ _ h1 ⟨x2, y2⟩ _ h2 he
    obtain ⟨-, hx1, hy0, hy1⟩ := ne_zero_of_quad' χ ψ _ _ h1
    obtain ⟨-, hx2, hy0', hy1'⟩ := ne_zero_of_quad' χ ψ _ _ h2
    simp only [Prod.mk.injEq] at he ⊢
    obtain ⟨hr, hw⟩ := he
    dsimp only at hx1 hy0 hy1 hx2 hy0' hy1'
    have hy : y1 = y2 := by
      have e : ∀ y : K, y ≠ 1 → y = (y / (y - 1)) / (y / (y - 1) - 1) := by
        intro y hy1
        have : y - 1 ≠ 0 := sub_ne_zero.2 hy1
        have a : y / (y - 1) - 1 = 1 / (y - 1) := by field_simp; ring
        rw [a]; field_simp
      rw [e y1 hy1, e y2 hy1', hw]
    subst hy
    have hx : ∀ x : K, x ≠ 1 → x = (x / (x - 1)) / (x / (x - 1) - 1) := by
      intro x hx1
      have : x - 1 ≠ 0 := sub_ne_zero.2 hx1
      have a : x / (x - 1) - 1 = 1 / (x - 1) := by field_simp; ring
      rw [a]; field_simp
    refine ⟨?_, rfl⟩
    have k1 := (fibre_back x1 y1 hx1 hy0 hy1).1
    have k2 := (fibre_back x2 y1 hx2 hy0 hy1).1
    rw [hx x1 hx1, hx x2 hx2, ← k1, ← k2, hr]
  · rintro ⟨r, w⟩ _ hb
    obtain ⟨hr0, hr1, hw0, hw1, hrw⟩ := ne_zero_of_fibre χ ψ r w hb
    have hw1' : w - 1 ≠ 0 := sub_ne_zero.2 hw1
    have hrw' : r * w - 1 ≠ 0 := sub_ne_zero.2 hrw
    have ex : r * w / (r * w - 1) - 1 = 1 / (r * w - 1) := by field_simp; ring
    have ey : w / (w - 1) - 1 = 1 / (w - 1) := by field_simp; ring
    have hx1 : r * w / (r * w - 1) ≠ 1 := by
      intro h; have := ex; rw [h, sub_self] at this; exact one_div_ne_zero hrw' this.symm
    have hy0 : w / (w - 1) ≠ 0 := div_ne_zero hw0 hw1'
    have hy1 : w / (w - 1) ≠ 1 := by
      intro h; have := ey; rw [h, sub_self] at this; exact one_div_ne_zero hw1' this.symm
    have hr : r * w / (r * w - 1) * (w / (w - 1) - 1) / ((r * w / (r * w - 1) - 1) *
        (w / (w - 1))) = r := by
      rw [ex, ey]; field_simp
    have hw : w / (w - 1) / (w / (w - 1) - 1) = w := by
      rw [ey]; field_simp
    have heq := fibre_value χ ψ (r * w / (r * w - 1)) (w / (w - 1)) hx1 hy0 hy1
    rw [hr, hw] at heq
    have hne : χ (r * w / (r * w - 1) - w / (w - 1)) * (ψ (r * w / (r * w - 1)) *
        conj (ψ (r * w / (r * w - 1) - 1))) *
        conj (ψ (w / (w - 1)) * conj (ψ (w / (w - 1) - 1))) ≠ 0 := by
      rw [heq]; exact hb
    exact ⟨(r * w / (r * w - 1), w / (w - 1)), Finset.mem_univ _, hne, by simp only [hr, hw]⟩
  · rintro ⟨x, y⟩ _ h
    obtain ⟨-, hx1, hy0, hy1⟩ := ne_zero_of_quad' χ ψ _ _ h
    exact fibre_value χ ψ x y hx1 hy0 hy1

/-- **(I3) fibre form.** `S = ψ(-1) Σ_r ψ(r) χ(1-r) I(r)`. From (I1)+(I2) with `w = x/(x-1)`
(so `F(x) = ψ(w)`, `x - x' = (w' - w)/((w-1)(w'-1))`) and `r = w/w'`. Checked numerically (p =
11..23). -/
theorem sumS_eq_fibreForm (hK : ringChar K ≠ 2) (χ ψ : MulChar K ℂ) (hχ : χ ≠ 1) (hψ : ψ ≠ 1) :
    sumS χ ψ = ψ (-1) * ∑ r : K, ψ r * χ (1 - r) * fibreSum χ r := by
  rw [sumS_eq_quadraticForm hK χ ψ hχ hψ, quadraticForm_eq_fibre]

end DirichletWeylBound.CharSum
