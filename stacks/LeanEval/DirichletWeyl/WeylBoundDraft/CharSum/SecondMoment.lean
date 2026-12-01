module

public import LeanEval.DirichletWeyl.WeylBoundDraft.CharSum.FibreForm
public import Mathlib.NumberTheory.MulChar.Lemmas
public import Mathlib.NumberTheory.JacobiSum.Basic

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 400000

/-!
# Exact second moment of the fibre sums (BLUEPRINT-CS.md, N0.3–N0.4)

For `χ ≠ 1` on a finite field `K` with `q` elements:
`Σ_{r ≠ 0,1} |I(r)|² = q² - 2q - 2 - |J₂|²`, `J₂ = Σ_w χ(w) χ̄(w-1)²`, and `|J₂|² ≤ q`.
This is the input replacing Katz's irreducibility argument (node PV of BLUEPRINT-CS.md).
-/

@[expose] public section

namespace DirichletWeylBound.CharSum

open Complex

local notation "conj" => starRingEnd ℂ

attribute [local simp] MulChar.map_zero

variable {K : Type*} [Field K] [Fintype K] [DecidableEq K]

/-- The Jacobi-type sum `J₂ = Σ_w χ(w) χ̄(w-1)²`. -/
noncomputable def jacobiTwo (χ : MulChar K ℂ) : ℂ :=
  ∑ w : K, χ w * conj (χ (w - 1)) ^ 2

lemma conj_apply_eq_inv (χ : MulChar K ℂ) (x : K) : conj (χ x) = χ⁻¹ x := MulChar.star_apply' χ x

lemma mul_conj_apply (χ : MulChar K ℂ) {x : K} (hx : x ≠ 0) : χ x * conj (χ x) = 1 := by
  rw [conj_apply_eq_inv, ← MulChar.mul_apply, mul_inv_cancel, MulChar.one_apply hx.isUnit]

lemma conj_mul_apply (χ : MulChar K ℂ) {x : K} (hx : x ≠ 0) : conj (χ x) * χ x = 1 := by
  rw [mul_comm]; exact mul_conj_apply χ hx

lemma apply_inv_eq (χ : MulChar K ℂ) (x : K) : χ x⁻¹ = conj (χ x) := by
  by_cases hx : x = 0
  · simp [hx]
  · have h1 := mul_conj_apply χ hx
    have h2 : χ x * χ x⁻¹ = 1 := by
      rw [← map_mul, mul_inv_cancel₀ hx, MulChar.map_one]
    have : χ x ≠ 0 := left_ne_zero_of_mul_eq_one h1
    exact mul_left_cancel₀ this (h2.trans h1.symm)

lemma apply_div (χ : MulChar K ℂ) (x y : K) : χ (x / y) = χ x * conj (χ y) := by
  rw [div_eq_mul_inv, map_mul, apply_inv_eq]

/-- The coefficient `χ(w) χ̄(w-1)` of the fibre sum. -/
noncomputable def fibreCoeff (χ : MulChar K ℂ) (w : K) : ℂ := χ w * conj (χ (w - 1))

lemma sum_conj_apply (χ : MulChar K ℂ) (hχ : χ ≠ 1) : ∑ x : K, conj (χ x) = 0 := by
  simp only [conj_apply_eq_inv]
  exact MulChar.sum_eq_zero_of_ne_one (inv_ne_one.2 hχ)

lemma sum_fibreCoeff (χ : MulChar K ℂ) (hχ : χ ≠ 1) : ∑ w : K, fibreCoeff χ w = -1 := by
  let ψ : K → K := fun w => 1 + (w - 1)⁻¹
  have hψ : Function.Involutive ψ := by
    intro w
    by_cases h : w = 1
    · simp [ψ, h]
    · have : w - 1 ≠ 0 := sub_ne_zero.2 h
      simp only [ψ]
      rw [add_sub_cancel_left, inv_inv]; abel
  have key : ∀ w, fibreCoeff χ w = χ (ψ w) - if w = 1 then 1 else 0 := by
    intro w
    by_cases h : w = 1
    · simp [fibreCoeff, ψ, h]
    · have : w - 1 ≠ 0 := sub_ne_zero.2 h
      have : ψ w = w * (w - 1)⁻¹ := by
        simp only [ψ]; field_simp; ring
      simp [fibreCoeff, this, h, map_mul, apply_inv_eq]
  simp_rw [key, Finset.sum_sub_distrib]
  rw [Fintype.sum_equiv hψ.toPerm (fun w => χ (ψ w)) (fun x => χ x) (fun _ => rfl),
    MulChar.sum_eq_zero_of_ne_one hχ]
  simp

lemma sum_fibreCoeff_mul_conj (χ : MulChar K ℂ) (hχ : χ ≠ 1) :
    ∑ w : K, fibreCoeff χ w * conj (χ w) = -conj (χ (-1)) := by
  have key : ∀ w : K, fibreCoeff χ w * conj (χ w) =
      conj (χ (w - 1)) - if w = 0 then conj (χ (-1)) else 0 := by
    intro w
    by_cases h : w = 0
    · simp [fibreCoeff, h]
    · simp only [fibreCoeff, h, if_false, sub_zero]
      calc χ w * conj (χ (w - 1)) * conj (χ w) = (χ w * conj (χ w)) * conj (χ (w - 1)) := by ring
        _ = _ := by rw [mul_conj_apply χ h, one_mul]
  simp_rw [key, Finset.sum_sub_distrib]
  rw [Fintype.sum_equiv (Equiv.subRight (1 : K)) (fun w => conj (χ (w - 1))) (fun x => conj (χ x))
    (fun _ => rfl), sum_conj_apply χ hχ]
  simp

lemma sum_fibreCoeff_sq (χ : MulChar K ℂ) :
    ∑ w : K, fibreCoeff χ w * conj (fibreCoeff χ w) = (Fintype.card K : ℂ) - 2 := by
  have key : ∀ w : K, fibreCoeff χ w * conj (fibreCoeff χ w) =
      1 - (if w = 0 then 1 else 0) - (if w = 1 then 1 else 0) := by
    intro w
    by_cases h0 : w = 0
    · simp [fibreCoeff, h0]
    by_cases h1 : w = 1
    · simp [fibreCoeff, h1]
    have h2 : w - 1 ≠ 0 := sub_ne_zero.2 h1
    simp only [h0, h1, if_false, sub_zero]
    calc fibreCoeff χ w * conj (fibreCoeff χ w)
        = (χ w * conj (χ w)) * (χ (w - 1) * conj (χ (w - 1))) := by
          simp only [fibreCoeff, map_mul, Complex.conj_conj]; ring
      _ = 1 := by rw [mul_conj_apply χ h0, mul_conj_apply χ h2, one_mul]
  simp_rw [key, Finset.sum_sub_distrib]
  simp
  ring

/-- The inner `r`-sum: for `w ≠ w'`, both nonzero, `Σ_r χ̄(rw-1) χ(rw'-1) = -χ(w'/w)`.
Proof: `s = rw - 1`, `c = w'/w ≠ 1`: the sum is `Σ_{s≠0} χ(c + (c-1)/s) = Σ_{x ≠ c} χ(x) = -χ(c)`.
(Over `r ∉ {0,1}` this gives `-χ(w'/w) - 1 - χ̄(w-1)χ(w'-1)`, the form used in (I4).) -/
theorem inner_r_sum (χ : MulChar K ℂ) (hχ : χ ≠ 1) {w w' : K} (hw : w ≠ 0) (hw' : w' ≠ 0)
    (hne : w ≠ w') :
    ∑ r : K, conj (χ (r * w - 1)) * χ (r * w' - 1) = -χ (w' / w) := by
  set c := w' / w with hc
  have hc1 : c ≠ 1 := by
    intro h; apply hne; rw [hc, div_eq_one_iff_eq hw] at h; exact h.symm
  have hc1' : c - 1 ≠ 0 := sub_ne_zero.2 hc1
  let e : K ≃ K := (Equiv.mulRight₀ w hw).trans (Equiv.subRight 1)
  have step1 : ∑ r : K, conj (χ (r * w - 1)) * χ (r * w' - 1) =
      ∑ s : K, conj (χ s) * χ (c * s + c - 1) := by
    refine Fintype.sum_equiv e _ _ (fun r => ?_)
    have : c * (r * w - 1) + c - 1 = r * w' - 1 := by
      rw [hc]; field_simp; ring
    show _ = conj (χ (r * w - 1)) * χ (c * (r * w - 1) + c - 1)
    rw [this]
  let φ : K ≃ K :=
    { toFun := fun s => c + (c - 1) / s
      invFun := fun x => (c - 1) / (x - c)
      left_inv := by
        intro s
        by_cases hs : s = 0
        · simp [hs]
        · simp only [add_sub_cancel_left]; field_simp
      right_inv := by
        intro x
        by_cases hx : x = c
        · simp [hx]
        · have : x - c ≠ 0 := sub_ne_zero.2 hx
          simp only; field_simp; ring }
  have step2 : ∀ s : K, conj (χ s) * χ (c * s + c - 1) =
      χ (φ s) - if φ s = c then χ (φ s) else 0 := by
    intro s
    by_cases hs : s = 0
    · simp [φ, hs]
    · have h1 : φ s ≠ c := by
        simp only [φ]
        intro h
        have h' : c + (c - 1) / s = c := h
        have : (c - 1) / s = 0 := by linear_combination h'
        simp [hs, hc1'] at this
      have h2 : c * s + c - 1 = s * φ s := by
        have : φ s = c + (c - 1) / s := rfl
        rw [this]; field_simp; ring
      rw [if_neg h1, h2, map_mul, ← mul_assoc, conj_mul_apply χ hs, one_mul, sub_zero]
  rw [step1]
  simp_rw [step2, Finset.sum_sub_distrib]
  rw [Fintype.sum_equiv φ (fun s => χ (φ s)) (fun x => χ x) (fun _ => rfl),
    MulChar.sum_eq_zero_of_ne_one hχ]
  simp_rw [Fintype.sum_equiv φ (fun s => if φ s = c then χ (φ s) else 0)
    (fun x => if x = c then χ x else 0) (fun _ => rfl)]
  simp

lemma inner_r_sum_self (χ : MulChar K ℂ) {w : K} (hw : w ≠ 0) :
    ∑ r : K, conj (χ (r * w - 1)) * χ (r * w - 1) = (Fintype.card K : ℂ) - 1 := by
  let e : K ≃ K := (Equiv.mulRight₀ w hw).trans (Equiv.subRight 1)
  rw [Fintype.sum_equiv e (fun r : K => conj (χ (r * w - 1)) * χ (r * w - 1))
    (fun s => conj (χ s) * χ s) (fun _ => rfl)]
  have key : ∀ s : K, conj (χ s) * χ s = 1 - if s = 0 then 1 else 0 := by
    intro s
    by_cases h : s = 0
    · simp [h]
    · simp [h, conj_mul_apply χ h]
  simp_rw [key, Finset.sum_sub_distrib]
  simp

lemma inner_r_sum_all (χ : MulChar K ℂ) (hχ : χ ≠ 1) {w w' : K} (hw : w ≠ 0) (hw' : w' ≠ 0) :
    ∑ r : K, conj (χ (r * w - 1)) * χ (r * w' - 1) =
      -(χ w' * conj (χ w)) + if w = w' then (Fintype.card K : ℂ) else 0 := by
  by_cases h : w = w'
  · subst h
    rw [inner_r_sum_self χ hw, if_pos rfl, mul_comm, conj_mul_apply χ hw]; ring
  · rw [inner_r_sum χ hχ hw hw' h, if_neg h, apply_div]; ring

/-- **(I4) exact second moment.** Checked numerically for p = 11..23. -/
theorem fibre_second_moment (χ : MulChar K ℂ) (hχ : χ ≠ 1) :
    ∑ r ∈ Finset.univ.filter (fun r : K => r ≠ 0 ∧ r ≠ 1), ‖fibreSum χ r‖ ^ 2 =
      (Fintype.card K : ℝ) ^ 2 - 2 * Fintype.card K - 2 - ‖jacobiTwo χ‖ ^ 2 := by
  have hI : ∀ r, fibreSum χ r = ∑ w, fibreCoeff χ w * conj (χ (r * w - 1)) := fun r => rfl
  have hT : ∑ r : K, fibreSum χ r * conj (fibreSum χ r) =
      (Fintype.card K : ℂ) ^ 2 - 2 * Fintype.card K - 1 := by
    have h1 : ∑ r : K, fibreSum χ r * conj (fibreSum χ r) =
        ∑ w : K, ∑ w' : K, fibreCoeff χ w * conj (fibreCoeff χ w') *
          ∑ r : K, conj (χ (r * w - 1)) * χ (r * w' - 1) := by
      calc ∑ r : K, fibreSum χ r * conj (fibreSum χ r)
          = ∑ r : K, ∑ w : K, ∑ w' : K, fibreCoeff χ w * conj (fibreCoeff χ w') *
              (conj (χ (r * w - 1)) * χ (r * w' - 1)) := by
            refine Finset.sum_congr rfl (fun r _ => ?_)
            rw [hI, map_sum, Finset.sum_mul_sum]
            refine Finset.sum_congr rfl (fun w _ => Finset.sum_congr rfl (fun w' _ => ?_))
            rw [map_mul, Complex.conj_conj]; ring
        _ = _ := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl (fun w _ => ?_)
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl (fun w' _ => ?_)
            rw [Finset.mul_sum]
    have h2 : ∀ w w' : K, fibreCoeff χ w * conj (fibreCoeff χ w') *
          ∑ r : K, conj (χ (r * w - 1)) * χ (r * w' - 1) =
        -(fibreCoeff χ w * conj (χ w)) * conj (fibreCoeff χ w' * conj (χ w')) +
          (Fintype.card K : ℂ) * (if w = w' then fibreCoeff χ w * conj (fibreCoeff χ w') else 0) :=
              by
      intro w w'
      by_cases hw : w = 0
      · simp [fibreCoeff, hw]
      by_cases hw' : w' = 0
      · simp [fibreCoeff, hw']
      rw [inner_r_sum_all χ hχ hw hw']
      by_cases h : w = w'
      · subst h
        simp only [↓reduceIte, map_mul, Complex.conj_conj]; ring
      · simp only [if_neg h, map_mul, Complex.conj_conj]; ring
    rw [h1]
    simp_rw [h2, Finset.sum_add_distrib]
    have hA : ∑ w : K, ∑ w' : K, -(fibreCoeff χ w * conj (χ w)) *
        conj (fibreCoeff χ w' * conj (χ w')) = -1 := by
      rw [← Finset.sum_mul_sum, Finset.sum_neg_distrib, ← map_sum, sum_fibreCoeff_mul_conj χ hχ]
      have := mul_conj_apply χ (neg_ne_zero.2 (one_ne_zero (α := K)))
      simp only [neg_neg, map_neg, Complex.conj_conj]
      linear_combination -this
    have hB : ∑ w : K, ∑ w' : K, (Fintype.card K : ℂ) *
        (if w = w' then fibreCoeff χ w * conj (fibreCoeff χ w') else 0) =
        (Fintype.card K : ℂ) * ((Fintype.card K : ℂ) - 2) := by
      simp_rw [mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]
      rw [← Finset.mul_sum, sum_fibreCoeff_sq]
    rw [hA, hB]; ring
  have hn : ∀ z : ℂ, ((‖z‖ ^ 2 : ℝ) : ℂ) = z * conj z := fun z => by
    rw [Complex.mul_conj']; push_cast; rfl
  have hI0 : fibreSum χ 0 * conj (fibreSum χ 0) = 1 := by
    have : fibreSum χ 0 = -conj (χ (-1)) := by
      rw [hI]; simp only [zero_mul, zero_sub]
      rw [← Finset.sum_mul, sum_fibreCoeff χ hχ]; ring
    rw [this]
    have := mul_conj_apply χ (neg_ne_zero.2 (one_ne_zero (α := K)))
    simp only [map_neg, Complex.conj_conj]
    linear_combination this
  have hI1 : fibreSum χ 1 = jacobiTwo χ := by
    unfold fibreSum jacobiTwo
    refine Finset.sum_congr rfl (fun w _ => ?_)
    rw [one_mul]; ring
  have hf : Finset.univ.filter (fun r : K => r ≠ 0 ∧ r ≠ 1) =
      (Finset.univ.erase (0 : K)).erase 1 := by
    ext r; simp [and_comm]
  apply Complex.ofReal_injective
  rw [hf, Complex.ofReal_sum]
  simp_rw [hn]
  have h0 : (0 : K) ∈ Finset.univ := Finset.mem_univ _
  have h1 : (1 : K) ∈ Finset.univ.erase (0 : K) := by simp
  rw [Finset.sum_erase_eq_sub h1, Finset.sum_erase_eq_sub h0, hT, hI0, hI1, ← hn]
  push_cast; ring

/-- `|J₂|² ≤ q` (Jacobi / Gauss sums: `|J₂|² ∈ {1, q}`; Mathlib `Mathlib.NumberTheory.JacobiSum`).
-/
theorem norm_jacobiTwo_sq_le (χ : MulChar K ℂ) (hχ : χ ≠ 1) :
    ‖jacobiTwo χ‖ ^ 2 ≤ Fintype.card K := by
  have hq : (1 : ℝ) ≤ Fintype.card K := by exact_mod_cast Fintype.card_pos
  have hneg : conj (χ (-1)) ^ 2 = 1 := by
    have h : χ (-1) * χ (-1) = 1 := by rw [← map_mul]; simp
    have := congrArg conj h
    rw [map_mul, map_one] at this
    rw [pow_two]; exact this
  have hJ : jacobiTwo χ = jacobiSum χ (χ⁻¹ * χ⁻¹) := by
    unfold jacobiTwo jacobiSum
    refine Finset.sum_congr rfl (fun w _ => ?_)
    have h1 : 1 - w = -1 * (w - 1) := by ring
    rw [h1, map_mul, MulChar.mul_apply, MulChar.mul_apply]
    simp only [← conj_apply_eq_inv]
    rw [show conj (χ (-1)) * conj (χ (-1)) = 1 by rw [← pow_two]; exact hneg]
    ring
  by_cases h2 : χ⁻¹ * χ⁻¹ = 1
  · rw [hJ, h2, jacobiSum_comm, jacobiSum_one_nontrivial hχ]; simpa using hq
  · have hprod : χ * (χ⁻¹ * χ⁻¹) ≠ 1 := by
      rw [← mul_assoc, mul_inv_cancel, one_mul]; exact inv_ne_one.2 hχ
    have hchar : ringChar ℂ ≠ ringChar K := by
      rw [ringChar.eq_zero]; exact (CharP.ringChar_ne_zero_of_finite K).symm
    have key := jacobiSum_mul_jacobiSum_inv hchar hχ h2 hprod
    have hconj : jacobiSum χ⁻¹ (χ⁻¹ * χ⁻¹)⁻¹ = conj (jacobiSum χ (χ⁻¹ * χ⁻¹)) := by
      unfold jacobiSum
      rw [map_sum]
      refine Finset.sum_congr rfl (fun x _ => ?_)
      rw [map_mul]
      simp only [← conj_apply_eq_inv]
    rw [hconj, hJ.symm, Complex.mul_conj'] at key
    have : ‖jacobiTwo χ‖ ^ 2 = Fintype.card K := by exact_mod_cast key
    exact this.le

end DirichletWeylBound.CharSum
