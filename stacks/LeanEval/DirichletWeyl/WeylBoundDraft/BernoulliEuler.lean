module

public import LeanEval.DirichletWeyl.WeylBoundDraft.ZetaTruncation
public import Mathlib.NumberTheory.ZetaValues
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp

set_option maxSynthPendingDepth 3

@[expose] public section

namespace DirichletWeylBound.BernoulliEuler

open Complex MeasureTheory Filter Set
open scoped Topology

noncomputable def B₂ (x : ℝ) : ℝ := periodizedBernoulli 2 (x : UnitAddCircle)

lemma B₂_eq_fract (x : ℝ) : B₂ x = (Int.fract x) ^ 2 - Int.fract x + 1 / 6 := by
  unfold B₂ periodizedBernoulli
  rw [← AddCircle.coe_fract x,
    AddCircle.liftIco_zero_coe_apply (show Int.fract x ∈ Ico (0 : ℝ) 1 from
      ⟨Int.fract_nonneg x, Int.fract_lt_one x⟩), bernoulliFun_two]
  norm_num

lemma continuous_B₂ : Continuous B₂ :=
  (periodizedBernoulli.continuous (by decide : (2 : ℕ) ≠ 1)).comp (AddCircle.continuous_mk' 1)

lemma norm_B₂_le (x : ℝ) : ‖B₂ x‖ ≤ 1 := by
  rw [Real.norm_eq_abs, B₂_eq_fract]
  have h0 := Int.fract_nonneg x
  have h1 := Int.fract_lt_one x
  have hmul := mul_nonneg h0 (by linarith : 0 ≤ 1 - Int.fract x)
  apply abs_le.mpr
  constructor <;> nlinarith [sq_nonneg (Int.fract x)]

lemma B₂_natCast (N : ℕ) : B₂ N = 1 / 6 := by
  simp [B₂_eq_fract]

lemma hasDerivAt_B₂ {x : ℝ} (hx : x ∉ range (fun n : ℤ => (n : ℝ))) :
    HasDerivAt B₂ (2 * (Int.fract x - 1 / 2)) x := by
  have hlow : (⌊x⌋ : ℝ) < x := lt_of_le_of_ne (Int.floor_le x) (by
    intro he
    exact hx ⟨⌊x⌋, he⟩)
  have hhigh := Int.lt_floor_add_one x
  have heq : B₂ =ᶠ[𝓝 x] (fun y : ℝ => (y - (⌊x⌋ : ℝ)) ^ 2 - (y - (⌊x⌋ : ℝ)) + 1 / 6) := by
    filter_upwards [isOpen_Ioo.mem_nhds (show x ∈ Ioo (⌊x⌋ : ℝ) ((⌊x⌋ : ℝ) + 1) from
      ⟨hlow, hhigh⟩)] with y hy
    have hyfloor : ⌊y⌋ = ⌊x⌋ := Int.floor_eq_iff.mpr ⟨hy.1.le, hy.2⟩
    simp only [B₂_eq_fract, Int.fract, hyfloor]
  have hd := (((hasDerivAt_id x).sub_const (⌊x⌋ : ℝ)).pow 2).sub
    ((hasDerivAt_id x).sub_const (⌊x⌋ : ℝ))
  have hd' := hd.add_const (1 / 6 : ℝ)
  have hp : HasDerivAt (fun y : ℝ => (y - (⌊x⌋ : ℝ)) ^ 2 - (y - (⌊x⌋ : ℝ)) + 1 / 6)
      (2 * (Int.fract x - 1 / 2)) x := by
    refine HasDerivAt.congr_deriv hd' ?_
    simp only [Int.fract, id_eq, Nat.cast_ofNat, Nat.reduceSub, pow_one, mul_one]
    ring
  exact hp.congr_of_eventuallyEq heq

/-- Improper FTC permits a countable set of derivative exceptions. -/
lemma integral_Ioi_of_deriv_off_countable {f f' : ℝ → ℂ} {a : ℝ} {l : ℂ} {S : Set ℝ}
    (hS : S.Countable) (hc : ContinuousOn f (Ici a))
    (hd : ∀ x ∈ Ioi a \ S, HasDerivAt f (f' x) x)
    (hi : IntegrableOn f' (Ioi a)) (hl : Tendsto f atTop (𝓝 l)) :
    (∫ x in Ioi a, f' x) = l - f a := by
  have hInt := intervalIntegral_tendsto_integral_Ioi (b := fun b : ℝ => b) a hi tendsto_id
  have heq : (fun b : ℝ => ∫ x in a..b, f' x) =ᶠ[atTop] (fun b => f b - f a) := by
    filter_upwards [eventually_ge_atTop a] with b hb
    apply integral_eq_of_hasDerivAt_off_countable_of_le f f' hb hS
    · exact hc.mono Icc_subset_Ici_self
    · intro x hx
      exact hd x ⟨hx.1.1, hx.2⟩
    · exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hb).mpr
        (hi.mono_set Ioc_subset_Ioi_self)
  exact tendsto_nhds_unique hInt ((hl.sub_const (f a)).congr' heq.symm)

noncomputable def bernoulliRemainder (N : ℝ) (s : ℂ) : ℂ :=
  ∫ x in Ioi N, (B₂ x : ℂ) * (x : ℂ) ^ (-(s + 2))

noncomputable def bernoulliPrimitive (s : ℂ) (x : ℝ) : ℂ :=
  (B₂ x : ℂ) * (x : ℂ) ^ (-(s + 1))

noncomputable def bernoulliDerivative (s : ℂ) (x : ℝ) : ℂ :=
  2 * ((Int.fract x : ℝ) : ℂ) * (x : ℂ) ^ (-(s + 1)) -
    (x : ℂ) ^ (-(s + 1)) - (s + 1) * ((B₂ x : ℂ) * (x : ℂ) ^ (-(s + 2)))

lemma neg_add_ne_zero {s : ℂ} (hs : 0 < s.re) {a : ℝ} (ha : 0 ≤ a) : -(s + a) ≠ 0 := by
  intro he
  have hre := congrArg Complex.re he
  simp only [neg_re, add_re, ofReal_re, zero_re] at hre
  linarith

lemma hasDerivAt_bernoulliPrimitive {s : ℂ} (hs : 0 < s.re) {x : ℝ} (hx : 0 < x)
    (hxi : x ∉ range (fun n : ℤ => (n : ℝ))) :
    HasDerivAt (bernoulliPrimitive s) (bernoulliDerivative s x) x := by
  have hB := (hasDerivAt_B₂ hxi).ofReal_comp
  have hp := hasDerivAt_ofReal_cpow_const hx.ne'
    (neg_add_ne_zero hs (by norm_num : (0 : ℝ) ≤ 1))
  have hd := hB.mul hp
  refine HasDerivAt.congr_deriv hd ?_
  unfold bernoulliDerivative
  push_cast
  rw [show -(s + 1) - 1 = -(s + 2) by ring]
  ring

lemma integrable_bernoulliRemainder {N : ℝ} (hN : 0 < N) {s : ℂ} (hs : 0 < s.re) :
    IntegrableOn (fun x : ℝ => (B₂ x : ℂ) * (x : ℂ) ^ (-(s + 2))) (Ioi N) := by
  have hc : ContinuousOn (fun x : ℝ => (B₂ x : ℂ) * (x : ℂ) ^ (-(s + 2))) (Ioi N) := by
    intro x hx
    have hp := (hasDerivAt_ofReal_cpow_const (hN.trans hx).ne'
      (neg_add_ne_zero hs (by norm_num : (0 : ℝ) ≤ 2))).continuousAt
    exact ((Complex.continuous_ofReal.comp continuous_B₂).continuousAt.mul hp).continuousWithinAt
  have hi := integrableOn_Ioi_rpow_of_lt (by linarith : -(s.re + 2) < -1) hN
  apply hi.mono' (hc.aestronglyMeasurable measurableSet_Ioi)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos (hN.trans hx)]
  have hb : ‖(B₂ x : ℂ)‖ ≤ 1 := by simpa using norm_B₂_le x
  simpa using mul_le_of_le_one_left (Real.rpow_nonneg (hN.trans hx).le (-(s.re + 2))) hb

lemma tendsto_bernoulliPrimitive_zero {s : ℂ} (hs : 0 < s.re) :
    Tendsto (bernoulliPrimitive s) atTop (𝓝 0) := by
  apply squeeze_zero_norm' (a := fun x : ℝ => x ^ (-(s.re + 1)))
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    rw [bernoulliPrimitive, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hx]
    have hb : ‖(B₂ x : ℂ)‖ ≤ 1 := by simpa using norm_B₂_le x
    simpa using mul_le_of_le_one_left (Real.rpow_nonneg hx.le (-(s.re + 1))) hb
  · exact tendsto_rpow_neg_atTop (by linarith : 0 < s.re + 1)

lemma integrable_bernoulliDerivative {N : ℝ} (hN : 0 < N) {s : ℂ} (hs : 0 < s.re) :
    IntegrableOn (bernoulliDerivative s) (Ioi N) := by
  have hF := ZetaTruncation.integrable_remainder hN hs
  have hP : IntegrableOn (fun x : ℝ => (x : ℂ) ^ (-(s + 1))) (Ioi N) :=
    integrableOn_Ioi_cpow_of_lt (by simp; linarith) hN
  have hB := integrable_bernoulliRemainder hN hs
  have hh := ((hF.const_mul 2).sub hP).sub (hB.const_mul (s + 1))
  apply hh.congr
  apply Eventually.of_forall
  intro x
  unfold bernoulliDerivative
  simp only [Pi.sub_apply]
  ring

lemma continuousOn_bernoulliPrimitive {N : ℝ} (hN : 0 < N) {s : ℂ} (hs : 0 < s.re) :
    ContinuousOn (bernoulliPrimitive s) (Ici N) := by
  intro x hx
  have hp := (hasDerivAt_ofReal_cpow_const (hN.trans_le hx).ne'
    (neg_add_ne_zero hs (by norm_num : (0 : ℝ) ≤ 1))).continuousAt
  exact ((Complex.continuous_ofReal.comp continuous_B₂).continuousAt.mul hp).continuousWithinAt

lemma bernoulli_integral_identity {N : ℕ} (hN : 1 ≤ N) {s : ℂ} (hs : 0 < s.re) :
    2 * ZetaTruncation.remainder N s - (N : ℂ) ^ (-s) / s -
      (s + 1) * bernoulliRemainder N s = -(1 / 6 : ℂ) * (N : ℂ) ^ (-(s + 1)) := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hN)
  have hF := ZetaTruncation.integrable_remainder hNpos hs
  have hP : IntegrableOn (fun x : ℝ => (x : ℂ) ^ (-(s + 1))) (Ioi (N : ℝ)) :=
    integrableOn_Ioi_cpow_of_lt (by simp; linarith) hNpos
  have hB := integrable_bernoulliRemainder hNpos hs
  have hI : (∫ x in Ioi (N : ℝ), (x : ℂ) ^ (-(s + 1))) = (N : ℂ) ^ (-s) / s := by
    rw [integral_Ioi_cpow_of_lt (by simp; linarith : (-(s + 1)).re < -1) hNpos,
      show -(s + 1) + 1 = -s by ring]
    simp
  have hder_eq : bernoulliDerivative s = fun x : ℝ =>
      2 * (((Int.fract x : ℝ) : ℂ) * (x : ℂ) ^ (-(s + 1))) - (x : ℂ) ^ (-(s + 1)) -
        (s + 1) * ((B₂ x : ℂ) * (x : ℂ) ^ (-(s + 2))) := by
    funext x
    unfold bernoulliDerivative
    ring
  have heval : (∫ x in Ioi (N : ℝ), bernoulliDerivative s x) =
      2 * ZetaTruncation.remainder N s - (N : ℂ) ^ (-s) / s -
        (s + 1) * bernoulliRemainder N s := by
    have ho := integral_sub ((hF.const_mul 2).sub hP) (hB.const_mul (s + 1))
    have hj := integral_sub (hF.const_mul 2) hP
    simp only [Pi.sub_apply] at ho hj
    rw [hder_eq]
    dsimp only
    rw [ho, hj, integral_const_mul, integral_const_mul, hI]
    rfl
  have hh := integral_Ioi_of_deriv_off_countable
    (S := range (fun n : ℤ => (n : ℝ))) (countable_range _)
    (continuousOn_bernoulliPrimitive hNpos hs)
    (fun x hx => hasDerivAt_bernoulliPrimitive hs (hNpos.trans hx.1) hx.2)
    (integrable_bernoulliDerivative hNpos hs) (tendsto_bernoulliPrimitive_zero hs)
  rw [heval, zero_sub, bernoulliPrimitive, B₂_natCast] at hh
  simpa using hh

/-- Exact second-order Euler formula for the analytically continued Riemann zeta function. -/
theorem zeta_second_order_euler {N : ℕ} (hN : 1 ≤ N) {s : ℂ}
    (hs : 0 < s.re) (hs1 : s ≠ 1) :
    riemannZeta s = (∑ n ∈ Finset.Icc 1 N, (n : ℂ) ^ (-s)) +
      (N : ℂ) ^ (1 - s) / (s - 1) - (1 / 2 : ℂ) * (N : ℂ) ^ (-s) +
      (s / 12) * (N : ℂ) ^ (-s - 1) -
      (s * (s + 1) / 2) * ∫ x : ℝ in Ioi (N : ℝ),
        (periodizedBernoulli 2 (x : UnitAddCircle) : ℂ) * (x : ℂ) ^ (-s - 2) := by
  have hsne : s ≠ 0 := by intro h; simp [h] at hs
  have hId := bernoulli_integral_identity hN hs
  have hrem : s * ZetaTruncation.remainder N s =
      (1 / 2 : ℂ) * (N : ℂ) ^ (-s) - (s / 12) * (N : ℂ) ^ (-(s + 1)) +
        (s * (s + 1) / 2) * bernoulliRemainder N s := by
    calc
      s * ZetaTruncation.remainder N s = (s / 2) *
          (2 * ZetaTruncation.remainder N s - (N : ℂ) ^ (-s) / s -
            (s + 1) * bernoulliRemainder N s) +
          (1 / 2 : ℂ) * (N : ℂ) ^ (-s) + (s * (s + 1) / 2) * bernoulliRemainder N s := by
        field_simp
        ring
      _ = _ := by rw [hId]; ring
  rw [ZetaTruncation.zeta_truncation hN hs hs1, hrem]
  have hsum : ZetaTruncation.partialSum N s = ∑ n ∈ Finset.Icc 1 N, (n : ℂ) ^ (-s) := by
    simp only [ZetaTruncation.partialSum, Complex.cpow_neg, one_div]
  rw [hsum]
  unfold bernoulliRemainder B₂
  rw [show -(s + 1) = -s - 1 by ring, show -(s + 2) = -s - 2 by ring]
  ring

/-- The Bernoulli remainder in the second-order formula is absolutely integrable. -/
theorem integrable_second_order_remainder {N : ℕ} (hN : 1 ≤ N) {s : ℂ} (hs : 0 < s.re) :
    IntegrableOn (fun x : ℝ => (periodizedBernoulli 2 (x : UnitAddCircle) : ℂ) *
      (x : ℂ) ^ (-s - 2)) (Ioi (N : ℝ)) := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hN)
  simpa only [B₂, show -(s + 2) = -s - 2 by ring] using integrable_bernoulliRemainder hNpos hs

end DirichletWeylBound.BernoulliEuler
