module

public import LeanEval.DirichletWeyl.WeylBoundDraft.TernaryThetaAffineProjectedLifts
public import LeanEval.DirichletWeyl.WeylBoundDraft.TernaryThetaKernelCoefficient
public import LeanEval.DirichletWeyl.WeylBoundDraft.TernaryThetaOddSchwartz
public import LeanEval.DirichletWeyl.WeylBoundDraft.TernaryThetaFrequency
public import LeanEval.DirichletWeyl.WeylBoundDraft.TernaryThetaHalfComponentIntegrability
public import LeanEval.DirichletWeyl.WeylBoundDraft.TernaryThetaRectangularEvenKernel

set_option maxSynthPendingDepth 3

/-!
# Exponential decay of the rectangular projected lifts

Rectangular analogue of `TernaryThetaTargetDecay.lift_series` / `lift_bound`: the abstract series
lemma
`series_decay` removes the zero-frequency terms using the vanishing `x`-mean, and the concrete
lattice
expansion of `TernaryThetaAffineProjectedLifts.even/odd` feeds it.
-/

@[expose] public section

noncomputable section
namespace DirichletWeylBound.ProjectedLiftExpDecay
open MeasureTheory Set TernaryThetaCosetTranslation TernaryThetaFrequency

/-- **Abstract zero-mode removal.**  If `L(x,v) = K(v) ∑ᵢ e(Qᵢ x) aᵢ(v)` with absolutely summable
`aᵢ`, `aᵢ`
exponentially small for non-zero `Qᵢ`, integral `Qᵢ` as soon as one `Qᵢ` vanishes, and zero `x`-mean
over
`[0, P)`, then `L` is exponentially small. -/
theorem series_decay {ι : Type*} [Countable ι] (Q : ι → ℝ) (a : ℝ → ι → ℂ) (K : ℝ → ℂ) (P : ℕ) (hP
    : 0 < P)
    (ρ : ℝ) (b : ι → ℝ) (hb0 : ∀ i, 0 ≤ b i) (hb : Summable b)
    (hsum : ∀ v, 0 < v → Summable (fun i => ‖a v i‖))
    (hdec : ∀ i, Q i ≠ 0 → ∀ v, 1 ≤ v → ‖a v i‖ ≤ Real.exp (-ρ * v) * b i)
    (hint : (∃ i, Q i = 0) → ∀ i, ∃ n : ℤ, Q i = n)
    (L : ℝ → ℝ → ℂ) (hL : ∀ x v, 0 < v → L x v = K v * ∑' i, e (Q i * x) * a v i)
    (hzero : (∃ i, Q i = 0) → ∀ v, 0 < v → ∫ x in Ico 0 (P : ℝ), L x v = 0) :
    ∀ x v, 1 ≤ v → ‖L x v‖ ≤ ‖K v‖ * (Real.exp (-ρ * v) * ∑' i, b i) := by
  intro x v hv
  have hv0 : 0 < v := by linarith
  have hnn : 0 ≤ ‖K v‖ * (Real.exp (-ρ * v) * ∑' i, b i) :=
    mul_nonneg (norm_nonneg _) (mul_nonneg (Real.exp_pos _).le (tsum_nonneg hb0))
  by_cases hK : K v = 0
  · rw [hL x v hv0, hK]; simpa using hnn
  -- the isotropic sum vanishes
  have hiso : ∑' i, (if Q i = 0 then a v i else 0) = 0 := by
    by_cases hex : ∃ i, Q i = 0
    swap
    · push Not at hex
      simp [hex]
    have hint' := hint hex
    have hs := hsum v hv0
    have hP' : (0 : ℝ) < P := by exact_mod_cast hP
    have hint_i : ∀ i, Integrable (fun y : ℝ => e (Q i * y) * a v i) (volume.restrict (Ico 0 (P :
        ℝ))) := by
      intro i
      have : Continuous (fun y : ℝ => e (Q i * y) * a v i) := by
        unfold e; fun_prop
      exact this.integrableOn_Icc.mono_set Ico_subset_Icc_self
    have hnorm : ∀ i, ∫ y in Ico 0 (P : ℝ), ‖e (Q i * y) * a v i‖ = P * ‖a v i‖ := by
      intro i
      have hP' : (0 : ℝ) < P := by exact_mod_cast hP
      simp only [norm_mul, norm_e, one_mul]
      simp [setIntegral_const, Real.volume_real_Ico_of_le hP'.le]
    have hex2 := integral_tsum_of_summable_integral_norm hint_i (by simpa only [hnorm] using
        (hs.mul_left (P : ℝ)))
    have hper : ∀ i, ∫ y in Ico 0 (P : ℝ), e (Q i * y) * a v i = P * (if Q i = 0 then a v i else 0)
        := by
      intro i
      by_cases hq : Q i = 0
      · simp [hq, e, setIntegral_const, Real.volume_real_Ico_of_le hP'.le]
      · obtain ⟨n, hn⟩ := hint' i
        have hn0 : (n : ℝ) ≠ 0 := hn ▸ hq
        have hc : (2 * Real.pi * n : ℂ) * Complex.I ≠ 0 := by
          have : (n : ℂ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by exact_mod_cast hn0)
          simp [Real.pi_ne_zero, this, Complex.I_ne_zero]
        have h1 : ∀ y : ℝ, e (Q i * y) = Complex.exp (((2 * Real.pi * n : ℂ) * Complex.I) * (y :
            ℂ)) := by
          intro y; unfold e; rw [hn]; congr 1; push_cast; ring
        have h2 : Complex.exp (((2 * Real.pi * n : ℂ) * Complex.I) * ((P : ℝ) : ℂ)) = 1 := by
          rw [← h1, hn]
          have := e_int (n * P)
          simpa using this
        rw [if_neg hq, mul_zero, integral_Ico_eq_integral_Ioc, ← intervalIntegral.integral_of_le
            hP'.le,
          show (fun y : ℝ => e (Q i * y) * a v i) = fun y : ℝ => Complex.exp (((2 * Real.pi * n :
              ℂ) * Complex.I) * (y : ℂ)) * a v i from
            funext fun y => by rw [h1 y],
          intervalIntegral.integral_mul_const, integral_exp_mul_complex hc, h2]
        simp
    have h0 := hzero hex v hv0
    have hint_tsum : ∫ y in Ico 0 (P : ℝ), L y v = K v * ∑' i, ∫ y in Ico 0 (P : ℝ), e (Q i * y) *
        a v i := by
      rw [hex2, ← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ico fun y _ => ?_
      exact hL y v hv0
    rw [hint_tsum] at h0
    simp_rw [hper] at h0
    rw [tsum_mul_left] at h0
    have := mul_eq_zero.mp h0
    rcases this with h | h
    · exact absurd h hK
    · rcases mul_eq_zero.mp h with h | h
      · exact absurd h (by exact_mod_cast hP'.ne')
      · exact h
  -- remove the isotropic terms
  have hs := hsum v hv0
  have hsplit : ∑' i, e (Q i * x) * a v i = ∑' i, (if Q i = 0 then 0 else e (Q i * x) * a v i) := by
    have h1 : Summable (fun i => e (Q i * x) * a v i) :=
      hs.of_norm_bounded (fun i => by simp [norm_mul, norm_e])
    have h2 : Summable (fun i => (if Q i = 0 then a v i else 0)) :=
      hs.of_norm_bounded (fun i => by split_ifs <;> simp)
    have h3 : Summable (fun i => (if Q i = 0 then 0 else e (Q i * x) * a v i)) :=
      hs.of_norm_bounded (fun i => by split_ifs <;> simp [norm_mul, norm_e])
    have h4 : (fun i => e (Q i * x) * a v i) =
        fun i => (if Q i = 0 then a v i else 0) + (if Q i = 0 then 0 else e (Q i * x) * a v i) := by
      funext i; by_cases hq : Q i = 0 <;> simp [hq, e]
    rw [h4, h2.tsum_add h3, hiso, zero_add]
  rw [hL x v hv0, hsplit, norm_mul]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  have hbs : Summable (fun i => Real.exp (-ρ * v) * b i) := hb.mul_left _
  calc ‖∑' i, (if Q i = 0 then 0 else e (Q i * x) * a v i)‖
      ≤ ∑' i, ‖(if Q i = 0 then 0 else e (Q i * x) * a v i)‖ := norm_tsum_le_tsum_norm
          (hs.of_norm_bounded (fun i => by split_ifs <;> simp [norm_mul, norm_e]))
    _ ≤ ∑' i, Real.exp (-ρ * v) * b i := by
        refine Summable.tsum_le_tsum (fun i => ?_) ?_ hbs
        · by_cases hq : Q i = 0
          · simp [hq]; exact mul_nonneg (Real.exp_pos _).le (hb0 i)
          · simpa [hq, norm_mul, norm_e] using hdec i hq v hv
        · exact hs.of_norm_bounded (fun i => by split_ifs <;> simp [norm_mul, norm_e])
    _ = _ := tsum_mul_left

open UpperHalfPlane TernaryThetaRectangularDiscriminant TernaryThetaRectangularVectorKernel
  TernaryThetaDomainPairing TernaryThetaPrincipalDomain TernaryThetaSelectedDilation

/-- The polynomial weight of the theta summand: `1` (even) or the negative coordinate (odd). -/
def wt (b : Bool) (z : ℍ) (p : Fin 3 → ℝ) : ℝ := if b then TernaryThetaOddSchwartz.negative z p
    else 1

/-- The height normalisation of the theta kernel: `√v` (even) or `v^{3/2}` (odd). -/
def cf (b : Bool) (v : ℝ) : ℝ := if b then v ^ (3 / 2 : ℝ) else Real.sqrt v

/-- The Gaussian factor of the theta summand. -/
def Eg (v : ℝ) (z : ℍ) (p : Fin 3 → ℝ) : ℝ := Real.exp (-(2 * Real.pi * v) *
    TernaryThetaMajorant.majorant z p)

/-- The rectangular theta kernel of parity `b`. -/
def kern (b : Bool) (M R : ℕ) (s : Residues M R) (z τ : ℍ) : ℂ :=
  if b then TernaryThetaRectangularVectorKernel.normalized M R s z τ
  else TernaryThetaRectangularEvenKernel.normalized M R s z τ

theorem kern_expand (b : Bool) (M R : ℕ) [NeZero M] [NeZero R] (s : Residues M R) (z τ : ℍ) :
    kern b M R s z τ = (cf b τ.im : ℂ) * ∑' w : Fin 3 → ℤ, (wt b z (point M R s w) : ℂ) *
      (e (TernaryTraceZero.quadratic (point M R s w) * τ.re) * (Eg τ.im z (point M R s w) : ℂ)) :=
          by
  cases b
  · simp only [kern, cf, wt, Bool.false_eq_true, if_false, Complex.ofReal_one, one_mul,
      TernaryThetaRectangularEvenKernel.normalized, TernaryThetaRectangularEvenKernel.raw,
      TernaryThetaRectangularEvenKernel.term, TernaryThetaSchwartz.gaussian_apply,
      TernaryThetaFrequency.scalar_factor, Eg]
  · simp only [kern, cf, wt, if_true, TernaryThetaRectangularVectorKernel.normalized, raw, term,
      TernaryThetaOddSchwartz.test_apply, TernaryThetaFrequency.scalar_factor, Eg, mul_assoc]

theorem eg_pos (v : ℝ) (z : ℍ) (p : Fin 3 → ℝ) : 0 < Eg v z p := Real.exp_pos _

theorem eg_half (v : ℝ) (z : ℍ) (p : Fin 3 → ℝ) :
    Eg v z p = Real.exp (-(Real.pi * v) * TernaryThetaMajorant.majorant z p) *
      Real.exp (-(Real.pi * v) * TernaryThetaMajorant.majorant z p) := by
  rw [← Real.exp_add]; unfold Eg; congr 1; ring

theorem eg_half' (v : ℝ) (z : ℍ) (p : Fin 3 → ℝ) :
    Eg (v / 2) z p = Real.exp (-(Real.pi * v) * TernaryThetaMajorant.majorant z p) := by
  unfold Eg; congr 1; ring

theorem abs_negative_le (z : ℍ) (p : Fin 3 → ℝ) :
    |TernaryThetaOddSchwartz.negative z p| ≤ 1 + TernaryThetaMajorant.majorant z p := by
  unfold TernaryThetaOddSchwartz.negative TernaryThetaMajorant.majorant
      TernaryThetaOddSchwartz.negativeBase
  set u := TernaryTraceZero.conjugate z.toSL2R⁻¹ p with hu
  have hb : TernaryThetaMajorant.base u = u 0 ^ 2 + (u 1 ^ 2 + u 2 ^ 2) / 2 := rfl
  have hb0 := TernaryThetaMajorant.base_nonneg u
  apply abs_le_of_sq_le_sq _ (by linarith)
  nlinarith [sq_nonneg (u 0), sq_nonneg (u 1 + u 2), sq_nonneg (1 - TernaryThetaMajorant.base u)]

/-- The weight times the Gaussian at height `v` is dominated by a constant times the Gaussian at
`v/2`. -/
theorem wt_bound (b : Bool) {v : ℝ} (hv : 0 < v) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (z : ℍ) (p : Fin 3 → ℝ), |wt b z p| * Eg v z p ≤ C * Eg (v / 2) z p := by
  have hm : ∀ z p, 0 ≤ TernaryThetaMajorant.majorant z p := fun z p => TernaryThetaMajorant.nonneg
      z p
  refine ⟨1 + 1 / (Real.pi * v), by positivity, fun z p => ?_⟩
  rw [eg_half, eg_half']
  have h1 : Real.exp (-(Real.pi * v) * TernaryThetaMajorant.majorant z p) ≤ 1 := by
    rw [Real.exp_le_one_iff]; have := hm z p; have := mul_pos Real.pi_pos hv; nlinarith
  have hE := Real.exp_pos (-(Real.pi * v) * TernaryThetaMajorant.majorant z p)
  cases b
  · simp only [wt, Bool.false_eq_true, if_false, abs_one, one_mul]
    nlinarith [show (0:ℝ) ≤ 1 / (Real.pi * v) by positivity]
  · simp only [wt, if_true]
    have hneg := abs_negative_le z p
    have ha : 0 < Real.pi * v := by positivity
    have hme : TernaryThetaMajorant.majorant z p * Real.exp (-(Real.pi * v) *
        TernaryThetaMajorant.majorant z p)
        ≤ 1 / (Real.pi * v) := by
      rw [le_div_iff₀ ha]
      have := Real.add_one_le_exp (Real.pi * v * TernaryThetaMajorant.majorant z p)
      have h2 : Real.exp (Real.pi * v * TernaryThetaMajorant.majorant z p) *
          Real.exp (-(Real.pi * v) * TernaryThetaMajorant.majorant z p) = 1 := by
        rw [← Real.exp_add]; simp
      nlinarith [mul_le_mul_of_nonneg_right this hE.le]
    calc |TernaryThetaOddSchwartz.negative z p| * (Real.exp (-(Real.pi * v) *
        TernaryThetaMajorant.majorant z p) *
          Real.exp (-(Real.pi * v) * TernaryThetaMajorant.majorant z p))
        = (|TernaryThetaOddSchwartz.negative z p| * Real.exp (-(Real.pi * v) *
            TernaryThetaMajorant.majorant z p)) *
          Real.exp (-(Real.pi * v) * TernaryThetaMajorant.majorant z p) := by ring
      _ ≤ (1 + 1 / (Real.pi * v)) * Real.exp (-(Real.pi * v) * TernaryThetaMajorant.majorant z p)
          := by
        refine mul_le_mul_of_nonneg_right ?_ hE.le
        nlinarith [mul_le_mul_of_nonneg_right hneg hE.le]

theorem continuous_wt (b : Bool) (p : Fin 3 → ℝ) : Continuous (fun z : ℍ => wt b z p) := by
  cases b
  · simp only [wt, Bool.false_eq_true, if_false]; exact continuous_const
  · simp only [wt, if_true]
    have : (fun z : ℍ => TernaryThetaOddSchwartz.negative z p) = fun z : ℍ =>
        (p 1 + 2 * z.re * p 0 - z.re ^ 2 * p 2) / z.im - z.im * p 2 := funext fun z =>
      TernaryThetaOddSchwartz.negative_formula z p
    rw [this]
    exact ((by fun_prop : Continuous fun z : ℍ => p 1 + 2 * z.re * p 0 - z.re ^ 2 * p 2).div
      UpperHalfPlane.continuous_im (fun z => z.im_pos.ne')).sub (by fun_prop)

theorem continuous_eg (v : ℝ) (p : Fin 3 → ℝ) : Continuous (fun z : ℍ => Eg v z p) :=
  (continuous_const.mul (TernaryThetaCoercivity.continuous_majorant.comp
    (f := fun z : ℍ => (z, p)) (continuous_id.prodMk continuous_const))).rexp

/-- Non-zero values of the quadratic form on the rectangular coset are bounded below. -/
theorem quad_gap (M R : ℕ) [NeZero M] [NeZero R] (s : Residues M R) (w : Fin 3 → ℤ)
    (h : TernaryTraceZero.quadratic (point M R s w) ≠ 0) :
    1 / (4 * (M : ℝ) ^ 2 * R) ≤ |TernaryTraceZero.quadratic (point M R s w)| := by
  have hM : (0 : ℝ) < M := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne M)
  have hR : (0 : ℝ) < R := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne R)
  set u : Fin 3 → ℤ := TernaryThetaRectangularCosetArithmetic.representative M R s + scale M R w
      with hu
  have hp : point M R s w = realParameter M R u := rfl
  have hq : TernaryTraceZero.quadratic (point M R s w) =
      ((R * u 0 ^ 2 + 4 * M ^ 2 * u 1 * u 2 : ℤ) : ℝ) / (4 * (M : ℝ) ^ 2 * R) := by
    rw [hp, realParameter_formula]
    simp only [TernaryTraceZero.quadratic, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val]
    push_cast
    field_simp
    ring
  rw [hq] at h ⊢
  have hn : ((R * u 0 ^ 2 + 4 * M ^ 2 * u 1 * u 2 : ℤ) : ℝ) ≠ 0 := by
    intro h0; apply h; rw [h0]; simp
  have h1 : (1 : ℝ) ≤ |((R * u 0 ^ 2 + 4 * M ^ 2 * u 1 * u 2 : ℤ) : ℝ)| := by
    have := Int.one_le_abs (show (R * u 0 ^ 2 + 4 * M ^ 2 * u 1 * u 2 : ℤ) ≠ 0 by exact_mod_cast hn)
    exact_mod_cast this
  rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 4 * (M : ℝ) ^ 2 * R)]
  exact div_le_div_of_nonneg_right h1 (by positivity)

open TernaryThetaKernelCoefficient in
theorem even_term_eq (M R : ℕ) (s : Residues M R) (z : ℍ) (v : ℝ) (hv : 0 < v) (w : Fin 3 → ℤ) :
    TernaryThetaRectangularEvenKernel.term M R s z (horizontal v hv 0) w =
      ((Eg v z (point M R s w) : ℝ) : ℂ) := by
  simp [TernaryThetaRectangularEvenKernel.term, TernaryThetaSchwartz.gaussian_apply,
    TernaryThetaFrequency.scalar_factor, horizontal, e, Eg]

theorem summable_eg (M R : ℕ) [NeZero M] [NeZero R] (s : Residues M R) (z : ℍ) (v : ℝ) (hv : 0 < v)
    :
    Summable (fun w : Fin 3 → ℤ => Eg v z (point M R s w)) := by
  have h := (TernaryThetaRectangularEvenKernel.summable M R s z
      (TernaryThetaKernelCoefficient.horizontal v hv 0)).norm
  refine h.congr fun w => ?_
  rw [even_term_eq, Complex.norm_real, Real.norm_of_nonneg (eg_pos _ _ _).le]

theorem even_raw_eq (M R : ℕ) [NeZero M] [NeZero R] (s : Residues M R) (z : ℍ) (v : ℝ) (hv : 0 < v)
    :
    TernaryThetaRectangularEvenKernel.raw M R s z (TernaryThetaKernelCoefficient.horizontal v hv 0)
        =
      ((∑' w : Fin 3 → ℤ, Eg v z (point M R s w) : ℝ) : ℂ) := by
  unfold TernaryThetaRectangularEvenKernel.raw
  simp_rw [even_term_eq]
  rw [Complex.ofReal_tsum]

section Periods
variable (N : ℕ) [NeZero N] {F : ℍ → ℂ} (hF : Continuous F) (hd : AllCuspDecay F)
  (s : Residues (TernaryThetaAffineCoordinates.width N) (TernaryThetaAffineCoordinates.period N))

include hF hd in
theorem integrable_eg_sum (v : ℝ) (hv : 0 < v) :
    Integrable (fun z : ℍ => ‖F z‖ * ∑' w : Fin 3 → ℤ,
      Eg v (halfSource z) (point _ _ s w)) (volume.restrict (domain N)) := by
  have h := (TernaryThetaHalfComponentIntegrability.integrable_even N _ _ F hF hd s
    (TernaryThetaKernelCoefficient.horizontal v hv 0)).norm.const_mul (Real.sqrt v)⁻¹
  refine h.congr (ae_of_all _ fun z => ?_)
  simp only [TernaryThetaHalfComponentIntegrability.evenKernel,
    TernaryThetaRectangularEvenKernel.normalized, even_raw_eq _ _ s _ v hv, norm_mul,
        Complex.norm_real,
    norm_star, ← Complex.ofReal_mul]
  have hs : 0 < Real.sqrt v := Real.sqrt_pos.mpr hv
  have h0 : 0 ≤ ∑' w : Fin 3 → ℤ, Eg v (halfSource z) (point _ _ s w) := tsum_nonneg fun w =>
      (eg_pos _ _ _).le
  have him : (TernaryThetaKernelCoefficient.horizontal v hv 0).im = v := rfl
  simp only [him, Real.norm_of_nonneg h0, Real.norm_of_nonneg hs.le]
  field_simp

include hF hd in
theorem hasSum_eg_periods (v : ℝ) (hv : 0 < v) :
    HasSum (fun w : Fin 3 → ℤ => ∫ z in domain N, ‖F z‖ * Eg v (halfSource z) (point _ _ s w))
      (∫ z in domain N, ‖F z‖ * ∑' w : Fin 3 → ℤ, Eg v (halfSource z) (point _ _ s w)) := by
  apply MeasureTheory.hasSum_integral_of_dominated_convergence
    (fun w z => ‖F z‖ * Eg v (halfSource z) (point _ _ s w))
  · intro w
    exact (hF.norm.mul ((continuous_eg v _).comp
        TernaryThetaHalfCuspCoercivity.continuous_halfSource)).aestronglyMeasurable
  · intro w
    exact ae_of_all _ fun z => by
      rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (eg_pos _ _ _).le)]
  · exact ae_of_all _ fun z => (summable_eg _ _ s (halfSource z) v hv).mul_left _
  · refine (integrable_eg_sum N hF hd s v hv).congr (ae_of_all _ fun z => ?_)
    simp only [tsum_mul_left]
  · exact ae_of_all _ fun z => ((summable_eg _ _ s (halfSource z) v hv).hasSum).mul_left ‖F z‖

/-- The `w`-th Gaussian period of the weighted theta summand over the principal domain. -/
def wperiod (b : Bool) (F : ℍ → ℂ) (N : ℕ) [NeZero N] (s : Residues
    (TernaryThetaAffineCoordinates.width N)
    (TernaryThetaAffineCoordinates.period N)) (w : Fin 3 → ℤ) (v : ℝ) : ℂ :=
  ∫ z in domain N, star (F z) * ((wt b (halfSource z) (point _ _ s w) *
    Eg v (halfSource z) (point _ _ s w) : ℝ) : ℂ)

include hF hd in
theorem integrable_wterm (b : Bool) (v : ℝ) (hv : 0 < v) (w : Fin 3 → ℤ) :
    Integrable (fun z : ℍ => star (F z) * ((wt b (halfSource z) (point _ _ s w) *
      Eg v (halfSource z) (point _ _ s w) : ℝ) : ℂ)) (volume.restrict (domain N)) := by
  obtain ⟨C, hC, hCb⟩ := wt_bound b hv
  have hi := (integrable_eg_sum N hF hd s (v / 2) (by positivity)).const_mul C
  refine hi.mono' ?_ (ae_of_all _ fun z => ?_)
  · exact (hF.star.mul (Complex.continuous_ofReal.comp
      (((continuous_wt b _).comp TernaryThetaHalfCuspCoercivity.continuous_halfSource).mul
        ((continuous_eg v _).comp
            TernaryThetaHalfCuspCoercivity.continuous_halfSource)))).aestronglyMeasurable
  · rw [norm_mul, norm_star, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos (eg_pos _ _
      _)]
    calc ‖F z‖ * (|wt b (halfSource z) (point _ _ s w)| * Eg v (halfSource z) (point _ _ s w))
        ≤ ‖F z‖ * (C * Eg (v / 2) (halfSource z) (point _ _ s w)) :=
          mul_le_mul_of_nonneg_left (hCb _ _) (norm_nonneg _)
      _ ≤ ‖F z‖ * (C * ∑' w' : Fin 3 → ℤ, Eg (v / 2) (halfSource z) (point _ _ s w')) := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ hC) (norm_nonneg _)
          exact (summable_eg _ _ s (halfSource z) (v / 2) (by positivity)).le_tsum w
            (fun _ _ => (eg_pos _ _ _).le)
      _ = C * (‖F z‖ * ∑' w' : Fin 3 → ℤ, Eg (v / 2) (halfSource z) (point _ _ s w')) := by ring

include hF hd in
theorem integrable_eg_single (v : ℝ) (hv : 0 < v) (w : Fin 3 → ℤ) :
    Integrable (fun z : ℍ => ‖F z‖ * Eg v (halfSource z) (point _ _ s w)) (volume.restrict (domain
        N)) := by
  refine (integrable_eg_sum N hF hd s v hv).mono'
    (hF.norm.mul ((continuous_eg v _).comp
        TernaryThetaHalfCuspCoercivity.continuous_halfSource)).aestronglyMeasurable
    (ae_of_all _ fun z => ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (eg_pos _ _ _).le)]
  exact mul_le_mul_of_nonneg_left ((summable_eg _ _ s (halfSource z) v hv).le_tsum w
    (fun _ _ => (eg_pos _ _ _).le)) (norm_nonneg _)

include hF hd in
theorem summable_wperiod (b : Bool) (v : ℝ) (hv : 0 < v) :
    Summable (fun w : Fin 3 → ℤ => ∫ z in domain N, ‖star (F z) * ((wt b (halfSource z) (point _ _
        s w) *
      Eg v (halfSource z) (point _ _ s w) : ℝ) : ℂ)‖) := by
  obtain ⟨C, hC, hCb⟩ := wt_bound b hv
  have hs := (hasSum_eg_periods N hF hd s (v / 2) (by positivity)).summable.mul_left C
  refine Summable.of_nonneg_of_le (fun w => integral_nonneg fun z => norm_nonneg _) (fun w => ?_) hs
  rw [← integral_const_mul]
  refine integral_mono (integrable_wterm N hF hd s b v hv w).norm
    ((integrable_eg_single N hF hd s (v / 2) (by positivity) w).const_mul C) (fun z => ?_)
  show ‖_‖ ≤ C * (‖F z‖ * Eg (v / 2) _ _)
  rw [norm_mul, norm_star, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos (eg_pos _ _ _)]
  calc ‖F z‖ * (|wt b (halfSource z) (point _ _ s w)| * Eg v (halfSource z) (point _ _ s w))
      ≤ ‖F z‖ * (C * Eg (v / 2) (halfSource z) (point _ _ s w)) :=
        mul_le_mul_of_nonneg_left (hCb _ _) (norm_nonneg _)
    _ = _ := by ring

include hF hd in
/-- Exchange of the principal-domain integral with the lattice sum. -/
theorem integral_kern (b : Bool) (τ : ℍ) :
    (∫ z in domain N, star (F z) * kern b _ _ s (halfSource z) τ) =
      (cf b τ.im : ℂ) * ∑' w : Fin 3 → ℤ,
        e (TernaryTraceZero.quadratic (point _ _ s w) * τ.re) * wperiod b F N s w τ.im := by
  have key : ∀ z : ℍ, star (F z) * kern b _ _ s (halfSource z) τ = (cf b τ.im : ℂ) *
      ∑' w : Fin 3 → ℤ, e (TernaryTraceZero.quadratic (point _ _ s w) * τ.re) *
        (star (F z) * ((wt b (halfSource z) (point _ _ s w) * Eg τ.im (halfSource z) (point _ _ s
            w) : ℝ) : ℂ)) := by
    intro z
    rw [kern_expand, mul_left_comm]
    congr 1
    rw [← tsum_mul_left]
    refine tsum_congr fun w => ?_
    push_cast
    ring
  simp_rw [key]
  rw [integral_const_mul]
  congr 1
  rw [← integral_tsum_of_summable_integral_norm]
  · refine tsum_congr fun w => ?_
    rw [integral_const_mul]; rfl
  · intro w
    exact (integrable_wterm N hF hd s b τ.im τ.im_pos w).const_mul _
  · simpa only [norm_mul, norm_e, one_mul] using summable_wperiod N hF hd s b τ.im τ.im_pos

/-- Gaussian decay for a nonisotropic summand. -/
theorem eg_decay {g m v : ℝ} (hg : 0 < g) (hm : g ≤ m) (hv : 1 ≤ v) (z : ℍ) (p : Fin 3 → ℝ)
    (hmz : TernaryThetaMajorant.majorant z p = m) :
    Eg v z p ≤ Real.exp (-(Real.pi * g) * v) * Eg (1 / 2) z p := by
  unfold Eg
  rw [← Real.exp_add, Real.exp_le_exp, hmz]
  have := Real.pi_pos
  nlinarith [mul_nonneg Real.pi_pos.le (mul_nonneg (by linarith : (0:ℝ) ≤ 2 * v - 1)
      (sub_nonneg.mpr hm)),
    mul_nonneg Real.pi_pos.le (mul_nonneg (sub_nonneg.mpr hv) hg.le)]

theorem wt_eg_decay (b : Bool) {g : ℝ} (hg : 0 < g) (z : ℍ) (p : Fin 3 → ℝ)
    (hw : g ≤ |TernaryTraceZero.quadratic p|) (v : ℝ) (hv : 1 ≤ v) :
    |wt b z p| * Eg v z p ≤ Real.exp (-(Real.pi * g) * v) * (|wt b z p| * Eg (1 / 2) z p) := by
  have hm := (TernaryThetaMajorant.controls_quadratic z p).trans' hw
  have := eg_decay hg hm hv z p rfl
  calc |wt b z p| * Eg v z p
    _ ≤ |wt b z p| * (Real.exp (-(Real.pi * g) * v) * Eg (1 / 2) z p) := by
      gcongr
    _ = _ := by ring

include hF hd in
theorem wperiod_decay (b : Bool) {g : ℝ} (hg : 0 < g) (w : Fin 3 → ℤ)
    (hw : g ≤ |TernaryTraceZero.quadratic (point _ _ s w)|) (v : ℝ) (hv : 1 ≤ v) :
    ‖wperiod b F N s w v‖ ≤ Real.exp (-(Real.pi * g) * v) *
      ∫ z in domain N, ‖star (F z) * ((wt b (halfSource z) (point _ _ s w) *
        Eg (1 / 2) (halfSource z) (point _ _ s w) : ℝ) : ℂ)‖ := by
  have hv0 : 0 < v := by linarith
  unfold wperiod
  refine (norm_integral_le_integral_norm _).trans ?_
  rw [← integral_const_mul]
  refine integral_mono (integrable_wterm N hF hd s b v hv0 w).norm
    ((integrable_wterm N hF hd s b (1 / 2) (by norm_num) w).norm.const_mul _) (fun z => ?_)
  have h1 := wt_eg_decay b hg (halfSource z) (point _ _ s w) hw v hv
  simp only [norm_mul, norm_star, Complex.norm_real, Real.norm_eq_abs, abs_mul,
    abs_of_pos (eg_pos v (halfSource z) (point _ _ s w)),
    abs_of_pos (eg_pos (1 / 2) (halfSource z) (point _ _ s w))]
  calc ‖F z‖ * (|wt b (halfSource z) (point _ _ s w)| * Eg v (halfSource z) (point _ _ s w))
      ≤ ‖F z‖ * (Real.exp (-(Real.pi * g) * v) * (|wt b (halfSource z) (point _ _ s w)| *
          Eg (1 / 2) (halfSource z) (point _ _ s w))) := mul_le_mul_of_nonneg_left h1 (norm_nonneg
              _)
    _ = _ := by ring

end Periods

theorem pow_mul_exp_neg_le (n : ℕ) {a : ℝ} (ha : 0 < a) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ v : ℝ, 0 ≤ v → v ^ n * Real.exp (-a * v) ≤ M := by
  refine ⟨(n.factorial : ℝ) / a ^ n, by positivity, fun v hv => ?_⟩
  have h1 := Real.pow_div_factorial_le_exp (a * v) (by positivity) n
  have hf : (0 : ℝ) < n.factorial := by exact_mod_cast n.factorial_pos
  have h2 : (a * v) ^ n ≤ n.factorial * Real.exp (a * v) := by
    rw [div_le_iff₀ hf] at h1
    rw [mul_comm (n.factorial : ℝ)]
    exact h1
  have h3 : (a * v) ^ n * Real.exp (-a * v) ≤ n.factorial := by
    calc (a * v) ^ n * Real.exp (-a * v) ≤ (n.factorial * Real.exp (a * v)) * Real.exp (-a * v) :=
          mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le
      _ = n.factorial := by
          rw [mul_assoc, ← Real.exp_add]; simp
  have hpa : (0 : ℝ) < a ^ n := by positivity
  rw [le_div_iff₀ hpa, mul_pow] at *
  nlinarith [h3]

theorem cf_le (b : Bool) {v : ℝ} (hv : 1 ≤ v) : |cf b v| ≤ v ^ 2 := by
  have hv0 : 0 < v := by linarith
  cases b
  · simp only [cf, Bool.false_eq_true, if_false]
    rw [abs_of_nonneg (Real.sqrt_nonneg _)]
    calc Real.sqrt v ≤ v := by
          rw [Real.sqrt_le_left hv0.le]; nlinarith
      _ ≤ v ^ 2 := by nlinarith
  · simp only [cf, if_true]
    rw [abs_of_nonneg (Real.rpow_nonneg hv0.le _)]
    calc v ^ (3 / 2 : ℝ) ≤ v ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hv (by norm_num)
      _ = v ^ 2 := by norm_cast

/-- Sum over a finite index times a summable family. -/
theorem summable_prod_fin {H W : Type*} [Fintype H] [Countable W] (f : H × W → ℂ)
    (hf : ∀ h, Summable (fun w => f (h, w))) :
    Summable f ∧ ∑' p, f p = ∑ h, ∑' w, f (h, w) := by
  have hn : Summable (fun p => ‖f p‖) := by
    refine summable_prod_of_nonneg (fun p => norm_nonneg _) |>.mpr ⟨fun h => (hf h).norm, ?_⟩
    exact (Summable.of_finite)
  have hs : Summable f := hn.of_norm
  refine ⟨hs, ?_⟩
  rw [hs.tsum_prod' hf, tsum_fintype]

section Assembly
open TernaryThetaAffineCoordinates TernaryThetaAffineSourceSpace
variable (N : ℕ) [NeZero N] {F : ℍ → ℂ} (hF : Continuous F) (hd : AllCuspDecay F)
  (r : Residues (width N) (period N))

/-- The projected lift of parity `b`. -/
def liftB (b : Bool) (F : ℍ → ℂ) (r : Residues (width N) (period N)) (τ : ℍ) : ℂ :=
  if b then TernaryThetaAffineProjectedLifts.odd N F r τ else TernaryThetaAffineProjectedLifts.even
      N F r τ

include hF hd in
/-- The rectangular analogue of `TernaryThetaLatticeLift.lift_series`. -/
theorem lift_series (b : Bool) (τ : ℍ) :
    liftB N b F r τ = ((coveringDegree N : ℂ)⁻¹ * (Fintype.card (image N) : ℂ)⁻¹ * (cf b τ.im : ℂ))
        *
      ∑' i : image N × (Fin 3 → ℤ), e (TernaryTraceZero.quadratic (point _ _ (i.1.val r) i.2) *
          τ.re) *
        wperiod b F N (i.1.val r) i.2 τ.im := by
  have h1 : liftB N b F r τ = (coveringDegree N : ℂ)⁻¹ * ∫ z in domain N, star (F z) *
      ((Fintype.card (image N) : ℂ)⁻¹ * ∑ h : image N, kern b _ _ (h.1 r) (halfSource z) τ) := by
    cases b <;> rfl
  have hint : ∀ h : image N, Integrable (fun z : ℍ => star (F z) * kern b _ _ (h.1 r) (halfSource
      z) τ)
      (volume.restrict (domain N)) := by
    intro h
    cases b
    · exact TernaryThetaHalfComponentIntegrability.integrable_even N _ _ F hF hd (h.1 r) τ
    · exact TernaryThetaHalfComponentIntegrability.integrable_odd N _ _ F hF hd (h.1 r) τ
  have h2 : (∫ z in domain N, star (F z) * ((Fintype.card (image N) : ℂ)⁻¹ *
      ∑ h : image N, kern b _ _ (h.1 r) (halfSource z) τ)) =
      (Fintype.card (image N) : ℂ)⁻¹ * ∑ h : image N, ∫ z in domain N,
        star (F z) * kern b _ _ (h.1 r) (halfSource z) τ := by
    have hc : ∀ z : ℍ, star (F z) * ((Fintype.card (image N) : ℂ)⁻¹ *
        ∑ h : image N, kern b _ _ (h.1 r) (halfSource z) τ) = (Fintype.card (image N) : ℂ)⁻¹ *
        ∑ h : image N, star (F z) * kern b _ _ (h.1 r) (halfSource z) τ := by
      intro z; rw [mul_left_comm, Finset.mul_sum]
    simp_rw [hc]
    rw [integral_const_mul]
    congr 1
    exact integral_finset_sum _ fun h _ => hint h
  have hfib : ∀ h : image N, Summable (fun w : Fin 3 → ℤ =>
      e (TernaryTraceZero.quadratic (point _ _ (h.1 r) w) * τ.re) * wperiod b F N (h.1 r) w τ.im)
          := by
    intro h
    refine (summable_wperiod N hF hd (h.1 r) b τ.im τ.im_pos).of_norm_bounded fun w => ?_
    rw [norm_mul, norm_e, one_mul]
    exact norm_integral_le_integral_norm _
  rw [h1, h2]
  simp_rw [integral_kern N hF hd _ b τ]
  rw [(summable_prod_fin _ hfib).2, ← Finset.mul_sum]
  ring

include hF hd in
/-- **.**  Exponential decay of the rectangular projected lifts with vanishing `x`-mean (the
period `4N`
of the statement is a multiple of the true period of the phases `e(Q)`, which is `1` whenever a zero
frequency occurs). -/
theorem projectedLift_expDecay (b : Bool)
    (hzero : TernaryThetaRectangularVectorTranslation.tPhase (width N) (period N) r = 1 →
      ∀ (v : ℝ) (hv : 0 < v),
      (∫ x in Set.Ico (0 : ℝ) ((4 * N : ℕ) : ℝ),
        (if b then TernaryThetaAffineProjectedLifts.odd N F r else
            TernaryThetaAffineProjectedLifts.even N F r)
          (TernaryThetaKernelCoefficient.horizontal v hv x)) = 0) :
    ∃ B c' : ℝ, 0 ≤ B ∧ 0 < c' ∧ ∀ τ : ℍ, 1 ≤ τ.im →
      ‖(if b then TernaryThetaAffineProjectedLifts.odd N F r else
          TernaryThetaAffineProjectedLifts.even N F r) τ‖
        ≤ B * Real.exp (-c' * τ.im) := by
  have hM : (0 : ℝ) < (width N : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
  have hR : (0 : ℝ) < (period N : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
  set g : ℝ := 1 / (4 * (width N : ℝ) ^ 2 * (period N : ℝ)) with hgdef
  have hg : 0 < g := by positivity
  set ρ : ℝ := Real.pi * g with hρ
  have hρ0 : 0 < ρ := mul_pos Real.pi_pos hg
  have hLift : ∀ τ : ℍ, (if b then TernaryThetaAffineProjectedLifts.odd N F r
      else TernaryThetaAffineProjectedLifts.even N F r) τ = liftB N b F r τ := by
    intro τ; cases b <;> rfl
  -- the phases
  have hphase : ∀ (h : image N) (w : Fin 3 → ℤ),
      e (TernaryTraceZero.quadratic (point _ _ (h.1 r) w)) =
          TernaryThetaRectangularVectorTranslation.tPhase (width N) (period N) r := by
    intro h w
    rw [TernaryThetaRectangularVectorTranslation.tPhase_point]
    obtain ⟨gg, hgg⟩ := h.2
    have : h.1 r = TernaryThetaAffineSourceAction.act gg r := by rw [← hgg]; rfl
    rw [this, TernaryThetaAffineSourcePhases.tPhase_act]
  let Qf : image N × (Fin 3 → ℤ) → ℝ := fun i => TernaryTraceZero.quadratic (point _ _ (i.1.1 r)
      i.2)
  let af : ℝ → image N × (Fin 3 → ℤ) → ℂ := fun v i => wperiod b F N (i.1.1 r) i.2 v
  let bf : image N × (Fin 3 → ℤ) → ℝ := fun i => ∫ z in domain N,
    ‖star (F z) * ((wt b (halfSource z) (point _ _ (i.1.1 r) i.2) *
      Eg (1 / 2) (halfSource z) (point _ _ (i.1.1 r) i.2) : ℝ) : ℂ)‖
  let Kf : ℝ → ℂ := fun v => (coveringDegree N : ℂ)⁻¹ * (Fintype.card (image N) : ℂ)⁻¹ * (cf b v :
      ℂ)
  have hsumf : ∀ (v : ℝ), 0 < v → Summable (fun i : image N × (Fin 3 → ℤ) =>
      ‖wperiod b F N (i.1.1 r) i.2 v‖) := by
    intro v hv
    have hfib : ∀ h : image N, Summable (fun w : Fin 3 → ℤ => wperiod b F N (h.1 r) w v) := fun h =>
      (summable_wperiod N hF hd (h.1 r) b v hv).of_norm_bounded fun w =>
          norm_integral_le_integral_norm _
    exact (summable_prod_fin (fun i : image N × (Fin 3 → ℤ) => wperiod b F N (i.1.1 r) i.2 v)
      (fun h => hfib h)).1.norm
  have hbs : Summable bf := by
    have := (summable_prod_fin (fun i : image N × (Fin 3 → ℤ) => ((bf i : ℝ) : ℂ))
      (fun h => (Complex.ofRealCLM.summable (summable_wperiod N hF hd (h.1 r) b (1 / 2) (by
          norm_num))))).1
    exact Complex.summable_ofReal.mp this
  have hb0 : ∀ i, 0 ≤ bf i := fun i => integral_nonneg fun z => norm_nonneg _
  have key := series_decay (ι := image N × (Fin 3 → ℤ)) Qf af Kf (4 * N) (by
      have := NeZero.pos N
      omega)
    ρ bf hb0 hbs hsumf
    (fun i hi v hv => by
      have := wperiod_decay N hF hd (i.1.1 r) b hg i.2 (quad_gap _ _ _ _ hi) v hv
      exact this)
    (by
      rintro ⟨i0, hi0⟩ i
      have h1 : TernaryThetaRectangularVectorTranslation.tPhase (width N) (period N) r = 1 := by
        rw [← hphase i0.1 i0.2]; simp only [Qf] at hi0; rw [hi0]; simp [e]
      have h2 := hphase i.1 i.2
      rw [h1] at h2
      unfold e at h2
      rw [Complex.exp_eq_one_iff] at h2
      obtain ⟨n, hn⟩ := h2
      refine ⟨n, ?_⟩
      have := congrArg Complex.im hn
      have h3 : (2 * Real.pi * Qf i : ℝ) = n * (2 * Real.pi) := by
        simpa using this
      have := Real.pi_pos
      nlinarith [h3])
    (fun x v => if hv : 0 < v then liftB N b F r (TernaryThetaKernelCoefficient.horizontal v hv x)
        else 0)
    (fun x v hv => by
      rw [dif_pos hv, lift_series N hF hd r b]
      rfl)
    (fun ⟨i0, hi0⟩ v hv => by
      have h1 : TernaryThetaRectangularVectorTranslation.tPhase (width N) (period N) r = 1 := by
        rw [← hphase i0.1 i0.2]; simp only [Qf] at hi0; rw [hi0]; simp [e]
      rw [← hzero h1 v hv]
      refine setIntegral_congr_fun measurableSet_Ico fun x _ => ?_
      simp only [dif_pos hv, hLift])
  obtain ⟨Mx, hMx0, hMx⟩ := pow_mul_exp_neg_le 2 (a := ρ / 2) (by positivity)
  set S := ∑' i, bf i
  have hS : 0 ≤ S := tsum_nonneg hb0
  set D : ℝ := ‖(coveringDegree N : ℂ)⁻¹ * (Fintype.card (image N) : ℂ)⁻¹‖
  refine ⟨D * Mx * S, ρ / 2, by positivity, by positivity, fun τ hτ => ?_⟩
  rw [hLift]
  have hk := key τ.re τ.im hτ
  have hv0 : 0 < τ.im := by linarith
  rw [dif_pos hv0] at hk
  have hτeq : TernaryThetaKernelCoefficient.horizontal τ.im hv0 τ.re = τ := by
    ext <;> rfl
  rw [hτeq] at hk
  refine hk.trans ?_
  have hKn : ‖Kf τ.im‖ ≤ D * τ.im ^ 2 := by
    simp only [Kf, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have := cf_le b hτ
    simp only [D, norm_mul] at *
    nlinarith [norm_nonneg ((coveringDegree N : ℂ)⁻¹), norm_nonneg ((Fintype.card (image N) : ℂ)⁻¹),
      mul_nonneg (norm_nonneg ((coveringDegree N : ℂ)⁻¹)) (norm_nonneg ((Fintype.card (image N) :
          ℂ)⁻¹))]
  have hm := hMx τ.im hv0.le
  have hexp : Real.exp (-ρ * τ.im) = Real.exp (-(ρ / 2) * τ.im) * Real.exp (-(ρ / 2) * τ.im) := by
    rw [← Real.exp_add]; congr 1; ring
  calc ‖Kf τ.im‖ * (Real.exp (-ρ * τ.im) * S) ≤ (D * τ.im ^ 2) * (Real.exp (-ρ * τ.im) * S) :=
        mul_le_mul_of_nonneg_right hKn (mul_nonneg (Real.exp_pos _).le hS)
    _ = D * S * ((τ.im ^ 2 * Real.exp (-(ρ / 2) * τ.im)) * Real.exp (-(ρ / 2) * τ.im)) := by
        rw [hexp]; ring
    _ ≤ D * S * (Mx * Real.exp (-(ρ / 2) * τ.im)) := by
        gcongr
    _ = _ := by ring

end Assembly

end DirichletWeylBound.ProjectedLiftExpDecay
