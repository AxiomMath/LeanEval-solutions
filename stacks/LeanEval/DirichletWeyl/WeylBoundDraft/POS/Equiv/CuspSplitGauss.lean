module

public import Mathlib

set_option maxSynthPendingDepth 3

/-!
# Gaussian sums over separated families (helper for the cusp split)

* `summable_exp_neg_int_sq`: `Σ_{j∈ℤ} exp(-c j²)` converges.
* `tsum_sep_gauss`: for a family with `(s i, t i) ∈ ℝ²` such that two distinct indices are either `d`-separated in `t`
  or have equal `t` and are `e`-separated in `s`, the Gaussian sum `Σ exp(-a s² - b t²)` is bounded by an explicit
  product of two one-dimensional theta sums, independent of the family.
-/

@[expose] public section

noncomputable section
namespace DirichletWeylBound.POS.CuspSplit
open Real

lemma summable_exp_neg_int_sq {c : ℝ} (hc : 0 < c) : Summable fun j : ℤ => Real.exp (-c * (j : ℝ) ^ 2) := by
  have h : Summable fun n : ℕ => Real.exp (-c * (n : ℝ) ^ 2) := by
    have := summable_exp_nat_mul_of_ge (c := -c) (by linarith) (f := fun n : ℕ => (n : ℝ) ^ 2)
      (fun n => by
        rcases Nat.eq_zero_or_pos n with rfl | hn
        · simp
        · have : (1 : ℝ) ≤ n := by exact_mod_cast hn
          nlinarith)
    simpa using this
  refine Summable.of_nat_of_neg ?_ ?_
  · exact h
  · simpa using h

/-- Pointwise Gaussian bound through the cell index `⌊p/e⌋`. -/
lemma exp_neg_sq_le_floor {c e : ℝ} (hc : 0 < c) (he : 0 < e) (p : ℝ) :
    Real.exp (-c * p ^ 2) ≤ Real.exp (c * e ^ 2) * Real.exp (-(c * e ^ 2 / 2) * (⌊p / e⌋ : ℝ) ^ 2) := by
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have h1 : (⌊p / e⌋ : ℝ) ≤ p / e := Int.floor_le _
  have h2 : p / e < (⌊p / e⌋ : ℝ) + 1 := Int.lt_floor_add_one _
  set j : ℝ := (⌊p / e⌋ : ℝ)
  have h1' : j * e ≤ p := by rwa [le_div_iff₀ he] at h1
  have h2' : p < j * e + e := by
    have := (div_lt_iff₀ he).mp h2
    nlinarith
  have h3 : (p - j * e) ^ 2 ≤ e ^ 2 := by nlinarith
  have : (j * e) ^ 2 ≤ 2 * p ^ 2 + 2 * e ^ 2 := by nlinarith [sq_nonneg (p + (p - j * e))]
  nlinarith [mul_le_mul_of_nonneg_left this hc.le]

/-- **Separated Gaussian sums.** -/
theorem tsum_sep_gauss {ι : Type*} (s t : ι → ℝ) {a b e d : ℝ} (ha : 0 < a) (hb : 0 < b) (he : 0 < e)
    (hd : 0 < d)
    (hsep : ∀ i j, i ≠ j → d ≤ |t i - t j| ∨ (t i = t j ∧ e ≤ |s i - s j|)) :
    Summable (fun i => Real.exp (-a * s i ^ 2 - b * t i ^ 2)) ∧
      ∑' i, Real.exp (-a * s i ^ 2 - b * t i ^ 2) ≤
        (Real.exp (a * e ^ 2) * ∑' j : ℤ, Real.exp (-(a * e ^ 2 / 2) * (j : ℝ) ^ 2)) *
        (Real.exp (b * d ^ 2) * ∑' l : ℤ, Real.exp (-(b * d ^ 2 / 2) * (l : ℝ) ^ 2)) := by
  set φ : ι → ℤ × ℤ := fun i => (⌊s i / e⌋, ⌊t i / d⌋) with hφ
  have hinj : Function.Injective φ := by
    intro i j hij
    by_contra hne
    simp only [hφ, Prod.mk.injEq] at hij
    rcases hsep i j hne with h | ⟨ht, hs⟩
    · have : |t i / d - t j / d| < 1 := by
        have h1 := Int.floor_le (t i / d)
        have h2 := Int.lt_floor_add_one (t i / d)
        have h3 := Int.floor_le (t j / d)
        have h4 := Int.lt_floor_add_one (t j / d)
        rw [hij.2] at h1 h2
        rw [abs_lt]; constructor <;> linarith
      rw [← sub_div, abs_div, abs_of_pos hd, div_lt_one hd] at this
      linarith
    · have : |s i / e - s j / e| < 1 := by
        have h1 := Int.floor_le (s i / e)
        have h2 := Int.lt_floor_add_one (s i / e)
        have h3 := Int.floor_le (s j / e)
        have h4 := Int.lt_floor_add_one (s j / e)
        rw [hij.1] at h1 h2
        rw [abs_lt]; constructor <;> linarith
      rw [← sub_div, abs_div, abs_of_pos he, div_lt_one he] at this
      linarith
  set ga : ℤ → ℝ := fun j => Real.exp (a * e ^ 2) * Real.exp (-(a * e ^ 2 / 2) * (j : ℝ) ^ 2)
  set gb : ℤ → ℝ := fun l => Real.exp (b * d ^ 2) * Real.exp (-(b * d ^ 2 / 2) * (l : ℝ) ^ 2)
  have hsa : Summable ga := (summable_exp_neg_int_sq (by positivity)).mul_left _
  have hsb : Summable gb := (summable_exp_neg_int_sq (by positivity)).mul_left _
  have hG : Summable fun p : ℤ × ℤ => ga p.1 * gb p.2 :=
    hsa.mul_of_nonneg hsb (fun _ => by positivity) (fun _ => by positivity)
  have hle : ∀ i, Real.exp (-a * s i ^ 2 - b * t i ^ 2) ≤ ga (φ i).1 * gb (φ i).2 := by
    intro i
    have e1 : -a * s i ^ 2 - b * t i ^ 2 = -a * s i ^ 2 + -b * t i ^ 2 := by ring
    rw [e1, Real.exp_add]
    exact mul_le_mul (exp_neg_sq_le_floor ha he _) (exp_neg_sq_le_floor hb hd _) (by positivity)
      (by positivity)
  have hsum : Summable (fun i => Real.exp (-a * s i ^ 2 - b * t i ^ 2)) :=
    Summable.of_nonneg_of_le (fun _ => (Real.exp_pos _).le) hle (hG.comp_injective hinj)
  refine ⟨hsum, ?_⟩
  calc ∑' i, Real.exp (-a * s i ^ 2 - b * t i ^ 2) ≤ ∑' i, ga (φ i).1 * gb (φ i).2 :=
        hsum.tsum_le_tsum hle (hG.comp_injective hinj)
    _ ≤ ∑' p : ℤ × ℤ, ga p.1 * gb p.2 :=
        tsum_comp_le_tsum_of_inj (f := fun p : ℤ × ℤ => ga p.1 * gb p.2) hG
          (fun _ => by positivity) hinj
    _ = _ := by
        rw [← tsum_mul_tsum_of_summable_norm hsa.norm hsb.norm, tsum_mul_left, tsum_mul_left]

/-! ### Dual-side estimates -/

/-- Sums over `ℤ` of nonnegative families vanishing at `0`, bounded by a function of `|k|`. -/
lemma tsum_int_le_two_nat (v : ℤ → ℝ) (hv0 : ∀ k, 0 ≤ v k) (B : ℕ → ℝ) (hB : Summable B)
    (hle : ∀ k, v k ≤ B k.natAbs) (hz : v 0 = 0) :
    Summable v ∧ ∑' k, v k ≤ 2 * ∑' n : ℕ, B (n + 1) := by
  have hpos : ∀ n : ℕ, v (n : ℤ) ≤ B n := fun n => by
    have := hle (n : ℤ); rwa [Int.natAbs_natCast] at this
  have hneg : ∀ n : ℕ, v (-((n + 1 : ℕ) : ℤ)) ≤ B (n + 1) := fun n => by
    have := hle (-((n + 1 : ℕ) : ℤ)); rwa [Int.natAbs_neg, Int.natAbs_natCast] at this
  have hB1 : Summable (fun n : ℕ => B (n + 1)) := hB.comp_injective (add_left_injective 1)
  have hs1 : Summable (fun n : ℕ => v n) :=
    Summable.of_nonneg_of_le (fun n => hv0 n) hpos hB
  have hs2 : Summable (fun n : ℕ => v (-((n + 1 : ℕ) : ℤ))) :=
    Summable.of_nonneg_of_le (fun n => hv0 _) hneg hB1
  have hsum : Summable v := Summable.of_nat_of_neg_add_one hs1 hs2
  refine ⟨hsum, ?_⟩
  rw [tsum_of_nat_of_neg_add_one hs1 hs2]
  have h1 : ∑' n : ℕ, v n ≤ ∑' n : ℕ, B (n + 1) := by
    rw [hs1.tsum_eq_zero_add]
    have hz' : v ((0 : ℕ) : ℤ) = 0 := by simpa using hz
    rw [hz', zero_add]
    exact Summable.tsum_le_tsum (fun n => hpos (n + 1)) (hs1.comp_injective (add_left_injective 1)) hB1
  have h2 : ∑' n : ℕ, v (-((n + 1 : ℕ) : ℤ)) ≤ ∑' n : ℕ, B (n + 1) :=
    Summable.tsum_le_tsum hneg hs2 hB1
  push_cast at h2
  linarith

lemma exp_neg_pi_mul_le {X : ℝ} (hX : 1 ≤ X) : Real.exp (-Real.pi * X) ≤ 1 / 4 := by
  have h1 : Real.exp (-Real.pi * X) ≤ Real.exp (-Real.pi) :=
    Real.exp_le_exp.mpr (by nlinarith [Real.pi_pos])
  have h2 : Real.pi + 1 ≤ Real.exp Real.pi := Real.add_one_le_exp Real.pi
  have h3 : Real.exp (-Real.pi) = 1 / Real.exp Real.pi := by rw [Real.exp_neg]; simp
  have h4 : 4 ≤ Real.exp Real.pi := by linarith [Real.pi_gt_three]
  rw [h3] at h1
  calc _ ≤ 1 / Real.exp Real.pi := h1
    _ ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) h4

/-- The dual-side summand. -/
def dualTerm (c X : ℝ) (k : ℤ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (c : ℂ) - Real.pi * (k : ℂ) ^ 2 * (X : ℂ))

lemma norm_dualTerm (c X : ℝ) (k : ℤ) : ‖dualTerm c X k‖ = Real.exp (-Real.pi * (k : ℝ) ^ 2 * X) := by
  unfold dualTerm
  rw [Complex.norm_exp]
  congr 1
  simp [Complex.sub_re, Complex.mul_re, Complex.mul_im, pow_two]

lemma norm_dualTerm_le (c : ℝ) {X : ℝ} (hX : 1 ≤ X) (k : ℤ) :
    ‖dualTerm c X k‖ ≤ Real.exp (-Real.pi * X) ^ k.natAbs := by
  rw [norm_dualTerm, ← Real.exp_nat_mul]
  apply Real.exp_le_exp.mpr
  have h1 : (k : ℝ) ^ 2 = (k.natAbs : ℝ) ^ 2 := by
    have := congrArg (fun t : ℤ => (t : ℝ)) (Int.natAbs_sq k)
    simpa using this.symm
  have h2 : (k.natAbs : ℝ) ≤ (k.natAbs : ℝ) ^ 2 := by
    rcases Nat.eq_zero_or_pos k.natAbs with h | h
    · simp [h]
    · have : (1 : ℝ) ≤ k.natAbs := by exact_mod_cast h
      nlinarith
  rw [h1]
  nlinarith [Real.pi_pos, mul_nonneg Real.pi_pos.le (sub_nonneg.2 h2), mul_nonneg (mul_nonneg Real.pi_pos.le (sub_nonneg.2 h2)) (sub_nonneg.2 hX)]

lemma summable_geom_natAbs {q : ℝ} (h0 : 0 ≤ q) (h1 : q < 1) : Summable (fun k : ℤ => q ^ k.natAbs) := by
  have hg : Summable (fun n : ℕ => q ^ n) := summable_geometric_of_lt_one h0 h1
  refine Summable.of_nat_of_neg ?_ ?_
  · simpa using hg
  · simpa using hg

lemma dual_even (c : ℝ) {X : ℝ} (hX : 1 ≤ X) :
    ‖(∑' k : ℤ, dualTerm c X k) - 1‖ ≤ 3 * Real.exp (-Real.pi * X) := by
  set q := Real.exp (-Real.pi * X) with hq
  have hq0 : 0 < q := Real.exp_pos _
  have hq4 : q ≤ 1 / 4 := exp_neg_pi_mul_le hX
  have hsn : Summable (fun k : ℤ => ‖dualTerm c X k‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (norm_dualTerm_le c hX)
      (summable_geom_natAbs hq0.le (by linarith))
  have hs : Summable (dualTerm c X) := hsn.of_norm
  have h0 : dualTerm c X 0 = 1 := by simp [dualTerm]
  rw [hs.tsum_eq_add_tsum_ite 0, h0, add_sub_cancel_left]
  set h : ℤ → ℂ := fun k => if k = 0 then 0 else dualTerm c X k with hh
  have hnorm : ∀ k, ‖h k‖ ≤ q ^ k.natAbs := fun k => by
    by_cases hk : k = 0
    · simp [hh, hk]
    · simp only [hh, hk, if_false]; exact norm_dualTerm_le c hX k
  have hsh : Summable (fun k => ‖h k‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hnorm (summable_geom_natAbs hq0.le (by linarith))
  have key := tsum_int_le_two_nat (fun k => ‖h k‖) (fun _ => norm_nonneg _) (fun n => q ^ n)
    (summable_geometric_of_lt_one hq0.le (by linarith)) hnorm (by simp [hh])
  refine (norm_tsum_le_tsum_norm hsh).trans (key.2.trans ?_)
  have : ∑' n : ℕ, q ^ (n + 1) = q / (1 - q) := by
    simp_rw [pow_succ, tsum_mul_right, tsum_geometric_of_lt_one hq0.le (by linarith)]
    field_simp
  rw [this]
  rw [mul_div_assoc', div_le_iff₀ (by linarith)]
  nlinarith

lemma dual_odd (c : ℝ) {X : ℝ} (hX : 1 ≤ X) :
    ‖∑' k : ℤ, (k : ℂ) * dualTerm c X k‖ ≤ 4 * Real.exp (-Real.pi * X) := by
  set q := Real.exp (-Real.pi * X) with hq
  have hq0 : 0 < q := Real.exp_pos _
  have hq4 : q ≤ 1 / 4 := exp_neg_pi_mul_le hX
  have hq1 : ‖q‖ < 1 := by rw [Real.norm_eq_abs, abs_of_pos hq0]; linarith
  have hB : Summable (fun n : ℕ => (n : ℝ) * q ^ n) :=
    (hasSum_coe_mul_geometric_of_norm_lt_one hq1).summable
  have hnorm : ∀ k : ℤ, ‖(k : ℂ) * dualTerm c X k‖ ≤ (k.natAbs : ℝ) * q ^ k.natAbs := fun k => by
    rw [norm_mul, Complex.norm_intCast, Int.cast_abs.symm.trans (by simp : ((|k| : ℤ) : ℝ) = (k.natAbs : ℝ))]
    exact mul_le_mul_of_nonneg_left (norm_dualTerm_le c hX k) (Nat.cast_nonneg _)
  have key := tsum_int_le_two_nat (fun k => ‖(k : ℂ) * dualTerm c X k‖) (fun _ => norm_nonneg _)
    (fun n => (n : ℝ) * q ^ n) hB hnorm (by simp)
  refine (norm_tsum_le_tsum_norm key.1).trans (key.2.trans ?_)
  have hsh : ∑' n : ℕ, ((n + 1 : ℕ) : ℝ) * q ^ (n + 1) = q / (1 - q) ^ 2 := by
    rw [← tsum_coe_mul_geometric_of_norm_lt_one hq1, hB.tsum_eq_zero_add]
    simp
  have h916 : 9 / 16 ≤ (1 - q) ^ 2 := by nlinarith
  rw [hsh, mul_div_assoc', div_le_iff₀ (by nlinarith)]
  nlinarith [mul_le_mul_of_nonneg_left h916 hq0.le]

open Complex in
/-- Poisson summation in the form of the theta functional equation. -/
lemma gauss_sum_eq_theta {A : ℝ} (hA : 0 < A) (c : ℝ) :
    ((∑' k : ℤ, Real.exp (-Real.pi * A * (c + k) ^ 2) : ℝ) : ℂ) =
      (1 / Real.sqrt A : ℝ) * ∑' k : ℤ, dualTerm c (1 / A) k := by
  have hA' : (A : ℂ) ≠ 0 := by exact_mod_cast hA.ne'
  set τ : ℂ := Complex.I * A with hτ
  set z : ℂ := Complex.I * A * c with hz
  have hτim : 0 < τ.im := by simp [hτ, hA]
  -- step 1
  have h1 : ((∑' k : ℤ, Real.exp (-Real.pi * A * (c + k) ^ 2) : ℝ) : ℂ) =
      Complex.exp (-Real.pi * A * c ^ 2) * jacobiTheta₂ z τ := by
    rw [Complex.ofReal_tsum, jacobiTheta₂, ← tsum_mul_left]
    congr 1; funext k
    rw [jacobiTheta₂_term, Complex.ofReal_exp, ← Complex.exp_add]
    congr 1
    simp only [hτ, hz]
    push_cast
    ring_nf
    simp only [Complex.I_sq]
    ring
  -- step 2
  have h2 := jacobiTheta₂_functional_equation z τ
  have h3 : -Complex.I * τ = (A : ℂ) := by simp [hτ]; ring_nf; simp
  have h4 : ((-Complex.I * τ) ^ (1 / 2 : ℂ)) = ((Real.sqrt A : ℝ) : ℂ) := by
    rw [h3, Real.sqrt_eq_rpow, Complex.ofReal_cpow hA.le]
    push_cast
    rfl
  have h5 : Complex.exp (-Real.pi * Complex.I * z ^ 2 / τ) = Complex.exp (Real.pi * A * c ^ 2) := by
    congr 1
    simp only [hτ, hz]
    field_simp
    ring_nf
    simp only [Complex.I_sq]
    ring
  have h6 : z / τ = (c : ℂ) := by
    simp only [hτ, hz]; field_simp
  have h7 : -1 / τ = Complex.I * ((1 / A : ℝ) : ℂ) := by
    simp only [hτ]; push_cast; field_simp; ring_nf; simp
  have h8 : jacobiTheta₂ (c : ℂ) (Complex.I * ((1 / A : ℝ) : ℂ)) = ∑' k : ℤ, dualTerm c (1 / A) k := by
    rw [jacobiTheta₂]; congr 1; funext k
    rw [jacobiTheta₂_term, dualTerm]
    congr 1
    push_cast
    ring_nf
    simp only [Complex.I_sq]
    ring
  rw [h1, h2, h4, h5, h6, h7, h8]
  have hexp : Complex.exp (-Real.pi * A * c ^ 2) * Complex.exp (Real.pi * A * c ^ 2) = 1 := by
    rw [← Complex.exp_add]
    have : -(Real.pi : ℂ) * A * (c : ℂ) ^ 2 + Real.pi * A * c ^ 2 = 0 := by ring
    rw [this, Complex.exp_zero]
  push_cast
  linear_combination (1 / ((Real.sqrt A : ℝ) : ℂ) * ∑' k : ℤ, dualTerm c (1 / A) k) * hexp

/-- **1-D Poisson summation, even case.**  For `a m² ≤ 1`:
`Σ_k exp(-π a (s + k m)²) = 1/(m√a) · (1 + O(e^{-π/(a m²)}))`. -/
theorem poisson_even {a m : ℝ} (ha : 0 < a) (hm : 0 < m) (ham : a * m ^ 2 ≤ 1) (s : ℝ) :
    |∑' k : ℤ, Real.exp (-Real.pi * a * (s + k * m) ^ 2) - 1 / (m * Real.sqrt a)| ≤
      3 / (m * Real.sqrt a) * Real.exp (-Real.pi / (a * m ^ 2)) := by
  have hA : 0 < a * m ^ 2 := by positivity
  have hsq : Real.sqrt (a * m ^ 2) = Real.sqrt a * m := by
    rw [Real.sqrt_mul ha.le, Real.sqrt_sq hm.le]
  have hsa : 0 < Real.sqrt a := Real.sqrt_pos.mpr ha
  have e1 : ∀ k : ℤ, Real.exp (-Real.pi * a * (s + k * m) ^ 2) =
      Real.exp (-Real.pi * (a * m ^ 2) * (s / m + k) ^ 2) := by
    intro k; congr 1; field_simp
  simp_rw [e1]
  have h := gauss_sum_eq_theta hA (s / m)
  have hX : 1 ≤ 1 / (a * m ^ 2) := by rw [le_div_iff₀ hA]; linarith
  have hd := dual_even (s / m) hX
  set T := ∑' k : ℤ, Real.exp (-Real.pi * (a * m ^ 2) * (s / m + k) ^ 2) with hT
  have hc : 1 / (m * Real.sqrt a) = 1 / Real.sqrt (a * m ^ 2) := by rw [hsq]; congr 1; ring
  rw [hc]
  have : ((T - 1 / Real.sqrt (a * m ^ 2) : ℝ) : ℂ) =
      ((1 / Real.sqrt (a * m ^ 2) : ℝ) : ℂ) * ((∑' k : ℤ, dualTerm (s / m) (1 / (a * m ^ 2)) k) - 1) := by
    push_cast at h ⊢
    rw [h]; ring
  have hn : |T - 1 / Real.sqrt (a * m ^ 2)| =
      1 / Real.sqrt (a * m ^ 2) * ‖(∑' k : ℤ, dualTerm (s / m) (1 / (a * m ^ 2)) k) - 1‖ := by
    rw [← Real.norm_eq_abs, ← Complex.norm_real, this, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (by positivity)]
  rw [hn]
  have e2 : Real.exp (-Real.pi * (1 / (a * m ^ 2))) = Real.exp (-Real.pi / (a * m ^ 2)) := by
    congr 1; ring
  rw [e2] at hd
  calc 1 / Real.sqrt (a * m ^ 2) * ‖(∑' k : ℤ, dualTerm (s / m) (1 / (a * m ^ 2)) k) - 1‖
      ≤ 1 / Real.sqrt (a * m ^ 2) * (3 * Real.exp (-Real.pi / (a * m ^ 2))) := by gcongr
    _ = 3 / (Real.sqrt (a * m ^ 2)) * Real.exp (-Real.pi / (a * m ^ 2)) := by ring
    _ = _ := by rw [hsq]; congr 2; ring

open Complex in
/-- Odd Poisson summation via the functional equation of `jacobiTheta₂'`. -/
lemma gauss_odd_sum_eq_theta {A : ℝ} (hA : 0 < A) (c : ℝ) :
    ((∑' k : ℤ, (c + k) * Real.exp (-Real.pi * A * (c + k) ^ 2) : ℝ) : ℂ) =
      (1 / Real.sqrt A : ℝ) * (1 / (Complex.I * A)) * ∑' k : ℤ, (k : ℂ) * dualTerm c (1 / A) k := by
  have hA' : (A : ℂ) ≠ 0 := by exact_mod_cast hA.ne'
  set τ : ℂ := Complex.I * A with hτ
  set z : ℂ := Complex.I * A * c with hz
  have hτim : 0 < τ.im := by simp [hτ, hA]
  have hπ : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  set E : ℂ := Complex.exp (-Real.pi * A * c ^ 2) with hE
  have hs1 := (summable_jacobiTheta₂_term_iff z τ).mpr hτim
  have hs2 := (summable_jacobiTheta₂'_term_iff z τ).mpr hτim
  have h1 : ((∑' k : ℤ, (c + k) * Real.exp (-Real.pi * A * (c + k) ^ 2) : ℝ) : ℂ) =
      E * (c * jacobiTheta₂ z τ + (1 / (2 * Real.pi * Complex.I)) * jacobiTheta₂' z τ) := by
    rw [Complex.ofReal_tsum, jacobiTheta₂, jacobiTheta₂', ← tsum_mul_left, ← tsum_mul_left,
      ← Summable.tsum_add (hs1.mul_left _) (hs2.mul_left _), ← tsum_mul_left]
    congr 1; funext k
    have hw : ((Real.exp (-Real.pi * A * (c + k) ^ 2) : ℝ) : ℂ) = E * jacobiTheta₂_term k z τ := by
      rw [jacobiTheta₂_term, hE, Complex.ofReal_exp, ← Complex.exp_add]
      congr 1
      simp only [hτ, hz]
      push_cast
      ring_nf
      simp only [Complex.I_sq]
      ring
    rw [jacobiTheta₂'_term, Complex.ofReal_mul, hw]
    push_cast
    field_simp
  -- functional equations
  have h2 := jacobiTheta₂_functional_equation z τ
  have h2' := jacobiTheta₂'_functional_equation z τ
  have h3 : -Complex.I * τ = (A : ℂ) := by simp [hτ]; ring_nf; simp
  have h4 : ((-Complex.I * τ) ^ (1 / 2 : ℂ)) = ((Real.sqrt A : ℝ) : ℂ) := by
    rw [h3, Real.sqrt_eq_rpow, Complex.ofReal_cpow hA.le]
    push_cast
    rfl
  have h5 : Complex.exp (-Real.pi * Complex.I * z ^ 2 / τ) = Complex.exp (Real.pi * A * c ^ 2) := by
    congr 1
    simp only [hτ, hz]
    field_simp
    ring_nf
    simp only [Complex.I_sq]
    ring
  have h6 : z / τ = (c : ℂ) := by
    simp only [hτ, hz]; field_simp
  have h7 : -1 / τ = Complex.I * ((1 / A : ℝ) : ℂ) := by
    simp only [hτ]; push_cast; field_simp; ring_nf; simp
  have h8 : jacobiTheta₂ (c : ℂ) (Complex.I * ((1 / A : ℝ) : ℂ)) = ∑' k : ℤ, dualTerm c (1 / A) k := by
    rw [jacobiTheta₂]; congr 1; funext k
    rw [jacobiTheta₂_term, dualTerm]
    congr 1
    push_cast
    ring_nf
    simp only [Complex.I_sq]
    ring
  have h9 : jacobiTheta₂' (c : ℂ) (Complex.I * ((1 / A : ℝ) : ℂ)) =
      2 * Real.pi * Complex.I * ∑' k : ℤ, (k : ℂ) * dualTerm c (1 / A) k := by
    rw [jacobiTheta₂', ← tsum_mul_left]; congr 1; funext k
    rw [jacobiTheta₂'_term, jacobiTheta₂_term, dualTerm]
    have : (2 * Real.pi * Complex.I * (k : ℂ) * Complex.exp (2 * Real.pi * Complex.I * k * c + Real.pi * Complex.I * k ^ 2 * (Complex.I * ((1 / A : ℝ) : ℂ)))) =
      2 * Real.pi * Complex.I * ((k : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (c : ℂ) - Real.pi * (k : ℂ) ^ 2 * ((1 / A : ℝ) : ℂ))) := by
      rw [mul_assoc]
      congr 2; congr 1; ring_nf; simp only [Complex.I_sq]; ring
    simpa using this
  rw [h1, h2, h2', h4, h5, h6, h7, h8, h9]
  have hexp : Complex.exp (-Real.pi * A * c ^ 2) * Complex.exp (Real.pi * A * c ^ 2) = 1 := by
    rw [← Complex.exp_add]
    have : -(Real.pi : ℂ) * A * (c : ℂ) ^ 2 + Real.pi * A * c ^ 2 = 0 := by ring
    rw [this, Complex.exp_zero]
  have hsq : ((Real.sqrt A : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr hA).ne'
  have hzτ : z = c * τ := by simp only [hτ, hz]; ring
  rw [hE]
  push_cast
  have := hexp
  rw [hzτ]
  have hexp' : Complex.exp (-(Real.pi * A * c ^ 2 : ℂ)) * Complex.exp (Real.pi * A * c ^ 2) = 1 := by
    rw [← Complex.exp_add]; simp
  have hτ0 : τ ≠ 0 := by simp [hτ, Complex.I_ne_zero, hA']
  field_simp
  rw [hexp', one_mul]
  ring

/-- **1-D Poisson summation, odd case.**  For `a m² ≤ 1`:
`|Σ_k (s + k m) exp(-π a (s + k m)²)| ≤ 4/(m² a^{3/2}) e^{-π/(a m²)}` (the zero Fourier mode vanishes). -/
theorem poisson_odd {a m : ℝ} (ha : 0 < a) (hm : 0 < m) (ham : a * m ^ 2 ≤ 1) (s : ℝ) :
    |∑' k : ℤ, (s + k * m) * Real.exp (-Real.pi * a * (s + k * m) ^ 2)| ≤
      4 / (m ^ 2 * a * Real.sqrt a) * Real.exp (-Real.pi / (a * m ^ 2)) := by
  have hA : 0 < a * m ^ 2 := by positivity
  have hsq : Real.sqrt (a * m ^ 2) = Real.sqrt a * m := by
    rw [Real.sqrt_mul ha.le, Real.sqrt_sq hm.le]
  have hsa : 0 < Real.sqrt a := Real.sqrt_pos.mpr ha
  have e1 : ∀ k : ℤ, (s + k * m) * Real.exp (-Real.pi * a * (s + k * m) ^ 2) =
      m * ((s / m + k) * Real.exp (-Real.pi * (a * m ^ 2) * (s / m + k) ^ 2)) := by
    intro k
    have : s + k * m = m * (s / m + k) := by field_simp
    rw [this]
    have : -Real.pi * a * (m * (s / m + k)) ^ 2 = -Real.pi * (a * m ^ 2) * (s / m + k) ^ 2 := by ring
    rw [this]; ring
  simp_rw [e1]
  rw [tsum_mul_left, abs_mul, abs_of_pos hm]
  have h := gauss_odd_sum_eq_theta hA (s / m)
  have hX : 1 ≤ 1 / (a * m ^ 2) := by rw [le_div_iff₀ hA]; linarith
  have hd := dual_odd (s / m) hX
  have e2 : Real.exp (-Real.pi * (1 / (a * m ^ 2))) = Real.exp (-Real.pi / (a * m ^ 2)) := by
    congr 1; ring
  rw [e2] at hd
  set U := ∑' k : ℤ, (s / m + k) * Real.exp (-Real.pi * (a * m ^ 2) * (s / m + k) ^ 2) with hU
  have hn : |U| = 1 / Real.sqrt (a * m ^ 2) * (1 / (a * m ^ 2)) *
      ‖∑' k : ℤ, (k : ℂ) * dualTerm (s / m) (1 / (a * m ^ 2)) k‖ := by
    rw [← Real.norm_eq_abs, ← Complex.norm_real, h, norm_mul, norm_mul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos (by positivity)]
    congr 1
    rw [norm_div, norm_one, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hA]
  rw [hn]
  calc m * (1 / Real.sqrt (a * m ^ 2) * (1 / (a * m ^ 2)) *
        ‖∑' k : ℤ, (k : ℂ) * dualTerm (s / m) (1 / (a * m ^ 2)) k‖)
      ≤ m * (1 / Real.sqrt (a * m ^ 2) * (1 / (a * m ^ 2)) * (4 * Real.exp (-Real.pi / (a * m ^ 2)))) := by
        gcongr
    _ = _ := by rw [hsq]; field_simp

end DirichletWeylBound.POS.CuspSplit
