module

public import LeanEval.DirichletWeyl.WeylBoundDraft.BesselKLargeAsymptoticBounds
public import LeanEval.DirichletWeyl.WeylBoundDraft.FourierBesselSmoothSynthesis
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Data.Int.Interval

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.FourierBesselCoefficientBounds

open Set Filter MeasureTheory BesselKSpatialJets FourierBesselSpatialJets FourierBesselSmoothSynthesis
open scoped Topology ContDiff

def bandMass (ν z : ℂ) (A a : ℝ) : ℝ :=
  ∫ y in a..2*a, ‖z*radial ν A y‖^2/y^2

lemma intervalIntegrable_mass (ν z : ℂ) {A a : ℝ} (hA : 0 < A) (ha : 0 < a) :
    IntervalIntegrable (fun y => ‖z*radial ν A y‖^2/y^2) volume a (2*a) := by
  apply ContinuousOn.intervalIntegrable
  rw [uIcc_of_le (by linarith : a ≤ 2*a)]
  have hr : ContinuousOn (radial ν A) (Icc a (2*a)) :=
    fun y hy => (hasDerivAt_radial ν hA (ha.trans_le hy.1)).continuousAt.continuousWithinAt
  exact ((continuousOn_const.mul hr).norm.pow 2).div (continuousOn_id.pow 2)
    (fun y hy => pow_ne_zero _ (ne_of_gt (ha.trans_le hy.1)))

lemma radial_sq_lower {ν : ℂ} {d A y : ℝ} (hd : 0 ≤ d) (hA : 0 < A) (hy : 0 < y)
    (hK : d*Real.exp (-(A*y))/Real.sqrt (A*y) ≤ ‖BesselK.K ν (A*y)‖) :
    d^2*Real.exp (-2*A*y)/A ≤ ‖radial ν A y‖^2 := by
  have hs : 0 < Real.sqrt (A*y) := Real.sqrt_pos.mpr (mul_pos hA hy)
  have hh := (div_le_iff₀ hs).mp hK
  have hh2 : (d*Real.exp (-(A*y)))^2 ≤ (‖BesselK.K ν (A*y)‖*Real.sqrt (A*y))^2 :=
    pow_le_pow_left₀ (by positivity) hh 2
  have he : Real.exp (-(A*y))^2 = Real.exp (-2*A*y) := by
    rw [← Real.exp_nat_mul]; congr 1; ring
  rw [radial_eq ν A hy,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _),mul_pow,Real.sq_sqrt hy.le]
  rw [mul_pow,mul_pow,Real.sq_sqrt (mul_pos hA hy).le,he] at hh2
  apply (div_le_iff₀ hA).mpr
  nlinarith only [hh2]

/-- Genuine lower band mass; only a large argument K lower bound is used. -/
theorem exists_bandMass_lower (ν : ℂ) {a : ℝ} (ha : 0 < a) :
    ∃ d : ℝ, 0 < d ∧ ∃ R : ℝ, 0 < R ∧ ∀ N : ℝ, R ≤ N → ∀ z : ℂ,
      ‖z‖^2*(d/N*Real.exp (-(8*Real.pi*a)*N)) ≤ bandMass ν z (2*Real.pi*N) a := by
  obtain ⟨d,hd,C,hC,hK⟩ := BesselKLargeAsymptotic.exists_norm_bounds ν
  obtain ⟨X,hX⟩ := eventually_atTop.mp hK
  let R : ℝ := max 1 (X/(2*Real.pi*a))
  have hR : 0 < R := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  refine ⟨d^2/(8*Real.pi*a),by positivity,R,hR,fun N hN z => ?_⟩
  have hN0 : 0 < N := hR.trans_le hN
  have hA : 0 < 2*Real.pi*N := by positivity
  have harg : X ≤ (2*Real.pi*N)*a := by
    have hNR : X/(2*Real.pi*a) ≤ N := (le_max_right _ _).trans hN
    have H := (div_le_iff₀ (by positivity : 0 < 2*Real.pi*a)).mp hNR
    nlinarith only [H]
  have hp : ∀ y∈Icc a (2*a),
      ‖z‖^2*(d^2/(8*Real.pi*N*a^2)*Real.exp (-(8*Real.pi*a)*N)) ≤
        ‖z*radial ν (2*Real.pi*N) y‖^2/y^2 := by
    intro y hy
    have hy0 : 0 < y := ha.trans_le hy.1
    have hxy : X ≤ (2*Real.pi*N)*y := harg.trans (mul_le_mul_of_nonneg_left hy.1 hA.le)
    have hl := radial_sq_lower hd.le hA hy0 (hX _ hxy).1
    have he : Real.exp (-(8*Real.pi*a)*N) ≤ Real.exp (-2*(2*Real.pi*N)*y) := by
      apply Real.exp_le_exp.mpr
      nlinarith only [mul_le_mul_of_nonneg_left hy.2 hA.le]
    have hy2 : y^2 ≤ 4*a^2 := by nlinarith only [mul_self_le_mul_self hy0.le hy.2]
    have hb : d^2/(8*Real.pi*N*a^2)*Real.exp (-(8*Real.pi*a)*N) ≤
        ‖radial ν (2*Real.pi*N) y‖^2/y^2 := by
      calc
        _ = (d^2*Real.exp (-(8*Real.pi*a)*N)/(2*Real.pi*N))/(4*a^2) := by ring
        _ ≤ (d^2*Real.exp (-2*(2*Real.pi*N)*y)/(2*Real.pi*N))/(4*a^2) := by gcongr
        _ ≤ ‖radial ν (2*Real.pi*N) y‖^2/(4*a^2) := by gcongr
        _ ≤ _ := div_le_div_of_nonneg_left (sq_nonneg _) (sq_pos_of_pos hy0) hy2
    simpa only [norm_mul,mul_pow,mul_div_assoc] using
      mul_le_mul_of_nonneg_left hb (sq_nonneg ‖z‖)
  have H := intervalIntegral.integral_mono_on (by linarith : a ≤ 2*a)
    (intervalIntegrable_const : IntervalIntegrable
      (fun _ : ℝ => ‖z‖^2*(d^2/(8*Real.pi*N*a^2)*Real.exp (-(8*Real.pi*a)*N))) volume a (2*a))
    (intervalIntegrable_mass ν z hA ha) hp
  rw [intervalIntegral.integral_const,smul_eq_mul] at H
  change _ ≤ bandMass ν z (2*Real.pi*N) a at H
  convert H using 1; field_simp; ring

/-- Actual uniform annular masses force subexponential Fourier coefficient growth. -/
theorem subexponential_of_bandMass (ν : ℂ) (c : ℤ → ℂ)
    (hmass : ∀ a : ℝ, 0 < a → ∃ M : ℝ, ∀ n : ℤ, n≠0 →
      bandMass ν (c n) (frequency n) a ≤ M) : Subexponential c := by
  intro δ hδ
  let a : ℝ := δ/(32*Real.pi)
  have ha : 0 < a := by dsimp [a]; positivity
  have hea : 8*Real.pi*a = δ/4 := by dsimp [a]; field_simp; ring
  obtain ⟨d,hd,R,hR,hlow⟩ := exists_bandMass_lower ν ha
  obtain ⟨M,hM⟩ := hmass a ha
  let B : ℝ := |M|/d*(4/δ)
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hlarge : ∀ n : ℤ, R ≤ |(n : ℝ)| → ‖c n‖ ≤ (1+B)*Real.exp (δ*|(n : ℝ)|) := by
    intro n hn
    let N : ℝ := |(n : ℝ)|
    have hN : 0 < N := hR.trans_le hn
    have hn0 : n≠0 := by intro hh; subst n; simp at hn; linarith
    have hl := (hlow N hn (c n)).trans ((hM n hn0).trans (le_abs_self M))
    rw [hea] at hl
    have hcancel : (d/N*Real.exp (-(δ/4)*N))*(N/d*Real.exp ((δ/4)*N)) = 1 := by
      calc
        _ = (d/N*(N/d))*(Real.exp (-(δ/4)*N)*Real.exp ((δ/4)*N)) := by ring
        _ = 1 := by
          rw [← Real.exp_add]
          simp only [neg_mul,neg_add_cancel,Real.exp_zero,mul_one]
          field_simp
    have hsq : ‖c n‖^2 ≤ |M|/d*N*Real.exp ((δ/4)*N) := by
      have H := mul_le_mul_of_nonneg_right hl (by positivity : 0 ≤ N/d*Real.exp ((δ/4)*N))
      rw [mul_assoc,hcancel,mul_one] at H
      refine H.trans_eq ?_
      ring
    have hlin : N ≤ (4/δ)*Real.exp ((δ/4)*N) := by
      have H := Real.add_one_le_exp ((δ/4)*N)
      rw [div_mul_eq_mul_div]
      apply (le_div_iff₀ hδ).mpr
      nlinarith only [H]
    have hsq' : ‖c n‖^2 ≤ B*Real.exp ((δ/2)*N) := by
      calc
        _ ≤ |M|/d*N*Real.exp ((δ/4)*N) := hsq
        _ ≤ |M|/d*((4/δ)*Real.exp ((δ/4)*N))*Real.exp ((δ/4)*N) := by gcongr
        _ = _ := by
          dsimp [B]
          rw [show |M|/d*((4/δ)*Real.exp ((δ/4)*N))*Real.exp ((δ/4)*N) =
            (|M|/d*(4/δ))*(Real.exp ((δ/4)*N)*Real.exp ((δ/4)*N)) by ring,
            ← Real.exp_add]
          congr 2
          ring
    have he1 : 1 ≤ Real.exp (δ*N) := Real.one_le_exp_iff.mpr (by positivity)
    have he2 : Real.exp ((δ/2)*N) ≤ Real.exp (δ*N) := by gcongr; linarith
    have hnorm : ‖c n‖ ≤ 1+‖c n‖^2 := by nlinarith only [sq_nonneg (‖c n‖-1)]
    calc
      _ ≤ 1+‖c n‖^2 := hnorm
      _ ≤ 1+B*Real.exp ((δ/2)*N) := add_le_add le_rfl hsq'
      _ ≤ Real.exp (δ*N)+B*Real.exp (δ*N) :=
        add_le_add he1 (mul_le_mul_of_nonneg_left he2 hB)
      _ = _ := by ring
  obtain ⟨T,hT⟩ := exists_nat_gt R
  obtain ⟨F,hF⟩ := ((Set.toFinite (Icc (-(T : ℤ)) (T : ℤ))).image (fun n => ‖c n‖)).bddAbove
  refine ⟨|F|+(1+B),by positivity,fun n => ?_⟩
  by_cases hn : R ≤ |(n : ℝ)|
  · exact (hlarge n hn).trans (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_left (abs_nonneg F)) (Real.exp_pos _).le)
  · have habs : |(n : ℝ)| ≤ (T : ℝ) := (le_of_not_ge hn).trans hT.le
    have hmem : n∈Icc (-(T : ℤ)) (T : ℤ) := by
      constructor
      · exact_mod_cast (abs_le.mp habs).1
      · exact_mod_cast (abs_le.mp habs).2
    have hsmall : ‖c n‖ ≤ |F| := (hF ⟨n,hmem,rfl⟩).trans (le_abs_self F)
    have he : 1 ≤ Real.exp (δ*|(n : ℝ)|) := Real.one_le_exp_iff.mpr (by positivity)
    have H := mul_le_mul_of_nonneg_left he (show 0 ≤ |F|+(1+B) by positivity)
    exact hsmall.trans ((le_add_of_nonneg_right (show 0 ≤ 1+B by positivity)).trans
      (by simpa only [mul_one] using H))

/-- The original infinite Fourier–Bessel series is smooth under actual uniform band masses. -/
theorem contDiffOn_synthesis_of_bandMass (ν : ℂ) (c : ℤ → ℂ)
    (hmass : ∀ a : ℝ, 0 < a → ∃ M : ℝ, ∀ n : ℤ, n≠0 →
      bandMass ν (c n) (frequency n) a ≤ M) :
    ContDiffOn ℝ ∞ (synthesis ν c) {p : EisensteinSpatialKernel.Plane | 0 < p.2} :=
  contDiffOn_synthesis ν (subexponential_of_bandMass ν c hmass)

end DirichletWeylBound.FourierBesselCoefficientBounds
