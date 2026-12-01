module

public import LeanEval.DirichletWeyl.WeylBoundDraft.POS.Unit.Xi.Defs
public import LeanEval.DirichletWeyl.WeylBoundDraft.POS.Unit.DeltaMvecU
public import LeanEval.DirichletWeyl.WeylBoundDraft.TernaryThetaFrequency
public import LeanEval.DirichletWeyl.WeylBoundDraft.TernaryThetaHalfComponentIntegrability
public import LeanEval.DirichletWeyl.WeylBoundDraft.TernaryThetaAffineProjectedLifts
public import LeanEval.DirichletWeyl.WeylBoundDraft.ThetaPolynomialDomainPairing
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

set_option maxSynthPendingDepth 3

/-!
# POS-Ξ X1, X2: lattice description of the `u`-coefficients and of `Ξ` (BLUEPRINT-POS-R7.md §2.1)

* X1 `uCoeff_lattice`: `uCoeff μ (θ*F_s) v = cov⁻¹ ∫_{domain} conj F · kernelCoeff_s(μ)` (any component `s`, any frequency `μ`;
  generalises the ported `s₀` case `TernaryThetaKernelCoefficient.raw_coefficient`).
* X2 `xi_lattice`: the same for `Ξ` of the *projected* lift: weights `n^{e}`, phases, and the `imageU`-average.
-/

@[expose] public section

noncomputable section

namespace DirichletWeylBound.POS.Unit.Xi

open UpperHalfPlane MeasureTheory Set TernaryThetaRectangularDiscriminant TernaryThetaAffineCoordinates
open TernaryThetaCosetTranslation (e)
open TernaryThetaSelectedDilation (halfSource dilateVector)
open TernaryThetaPrincipalDomain (domain coveringDegree)
open scoped Classical

variable {q : ℕ} [NeZero q]

/-! ### Fourier coefficient of a lattice sum -/

open TernaryThetaFrequency (norm_e continuous_e integral_e_int)

/-- Termwise Fourier coefficient of an absolutely summable family of characters `a_i e(Q_i x)` on `(0,1]`,
when all `Q_i - μ` are integers: only the terms with `Q_i = μ` survive. -/
theorem integral_e_tsum {ι : Type*} [Countable ι] (a : ι → ℂ) (Q : ι → ℝ) (μ : ℝ)
    (ha : Summable fun i => ‖a i‖) (hQ : ∀ i, ∃ m : ℤ, Q i - μ = m) :
    ∫ x in Ioc (0 : ℝ) 1, e (-μ * x) * ∑' i, a i * e (Q i * x) =
      ∑' i, if Q i = μ then a i else 0 := by
  have hterm : ∀ i x, e (-μ * x) * (a i * e (Q i * x)) =
      a i * e (((Classical.choose (hQ i) : ℤ) : ℝ) * x) := by
    intro i x
    have := Classical.choose_spec (hQ i)
    rw [mul_left_comm, ← TernaryThetaCosetTranslation.e_add]
    congr 2
    rw [← this]; ring
  have h := MeasureTheory.hasSum_integral_of_dominated_convergence
    (μ := volume.restrict (Ioc (0 : ℝ) 1))
    (F := fun i x => e (-μ * x) * (a i * e (Q i * x)))
    (f := fun x => e (-μ * x) * ∑' i, a i * e (Q i * x))
    (fun i _ => ‖a i‖)
    (fun i => (((continuous_e.comp (continuous_const.mul continuous_id)).mul
      (continuous_const.mul (continuous_e.comp (continuous_const.mul continuous_id))))).aestronglyMeasurable)
    (fun i => ae_of_all _ (fun x => by
      simp [norm_mul, norm_e]))
    (ae_of_all _ (fun _ => ha)) (integrableOn_const (by simp))
    (ae_of_all _ (fun x => by
      have hs : Summable fun i => a i * e (Q i * x) :=
        Summable.of_norm (by simpa [norm_mul, norm_e] using ha)
      exact hs.hasSum.mul_left _))
  refine h.tsum_eq.symm.trans (tsum_congr fun i => ?_)
  simp_rw [hterm]
  rw [integral_const_mul, ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1), integral_e_int]
  have := Classical.choose_spec (hQ i)
  by_cases hi : Q i = μ
  · have h0 : Classical.choose (hQ i) = 0 := by
      have : ((Classical.choose (hQ i) : ℤ) : ℝ) = 0 := by rw [← this, hi, sub_self]
      exact_mod_cast this
    rw [if_pos hi, if_pos h0, mul_one]
  · have h0 : Classical.choose (hQ i) ≠ 0 := by
      intro h0
      rw [h0] at this
      apply hi
      simpa [sub_eq_zero] using this
    rw [if_neg hi, if_neg h0, mul_zero]

/-! ### The theta kernel in the coordinates `cosetPt` -/

section Kernel

variable (N : ℕ) [NeZero N]

/-- The (unprojected) theta kernel of the component `s`, at the half-source `z/2`, of the parity `b`. -/
def Knorm : Bool → Residues (width N) (period N) → ℍ → ℍ → ℂ
  | false, s, z, τ => TernaryThetaRectangularEvenKernel.normalized (width N) (period N) s (halfSource z) τ
  | true, s, z, τ => TernaryThetaRectangularVectorKernel.normalized (width N) (period N) s (halfSource z) τ

theorem dilate_point (s : Residues (width N) (period N)) (w : Fin 3 → ℤ) :
    dilateVector (TernaryThetaRectangularVectorKernel.point (width N) (period N) s w) = cosetPt N s w := by
  have hN : (N : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne N
  unfold TernaryThetaRectangularVectorKernel.point cosetPt
  rw [TernaryThetaRectangularVectorKernel.realParameter_formula]
  funext i
  fin_cases i
  all_goals
    simp only [dilateVector, TernaryThetaRectangularCosetArithmetic.representative,
      TernaryThetaRectangularDiscriminant.scale, AddMonoidHom.coe_mk, ZeroHom.coe_mk, ZMod.cast_eq_val, width, period]
    simp
    push_cast
    field_simp
    try ring

theorem quadForm_cosetPt_sub (s : Residues (width N) (period N)) (w : Fin 3 → ℤ) :
    ∃ m : ℤ, quadForm (cosetPt N s w) - quadForm (cosetPt N s 0) = m := by
  have hN : (N : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne N
  refine ⟨(s.1.val : ℤ) * w 0 + 4 * N ^ 2 * (w 0) ^ 2 + (s.2.1.val : ℤ) * w 2 + (s.2.2.val : ℤ) * w 1
    + 4 * N * w 1 * w 2, ?_⟩
  simp only [quadForm, cosetPt]
  simp
  field_simp
  ring

open TernaryThetaOddSchwartz (negative) in
theorem negative_eq_neg_delta (z : ℍ) (V : Fin 3 → ℝ) : negative z V = -delta z V := by
  have := z.im_pos.ne'
  rw [TernaryThetaOddSchwartz.negative_formula]
  simp only [delta, Complex.normSq_apply, UpperHalfPlane.coe_re, UpperHalfPlane.coe_im]
  field_simp
  ring

theorem majorant_eq_quad_add (z : ℍ) (V : Fin 3 → ℝ) :
    TernaryThetaMajorant.majorant z V = quadForm V + delta z V ^ 2 / 2 := by
  have := z.im_pos.ne'
  rw [TernaryThetaCoordinates.majorant_coordinates]
  simp only [delta, quadForm, Complex.normSq_apply, UpperHalfPlane.coe_re, UpperHalfPlane.coe_im]
  field_simp
  ring

/-- The amplitude of the `w`-th term of the kernel, at height `v`. -/
def ampl : Bool → Residues (width N) (period N) → ℍ → ℝ → (Fin 3 → ℤ) → ℂ
  | false, s, z, v, w => ((Real.exp (-(2 * Real.pi * v) * TernaryThetaMajorant.majorant z (cosetPt N s w)) : ℝ) : ℂ)
  | true, s, z, v, w => ((TernaryThetaOddSchwartz.negative z (cosetPt N s w) : ℝ) : ℂ) *
      ((Real.exp (-(2 * Real.pi * v) * TernaryThetaMajorant.majorant z (cosetPt N s w)) : ℝ) : ℂ)

/-- The normalising factor of the kernel of parity `b` at height `v`. -/
def kfac : Bool → ℝ → ℂ
  | false, v => (Real.sqrt v : ℂ)
  | true, v => ((v ^ (3 / 2 : ℝ) : ℝ) : ℂ)

theorem lat_term_eq (b : Bool) (s : Residues (width N) (period N)) (z τ : ℍ) (w : Fin 3 → ℤ) :
    (match b with
      | false => TernaryThetaRectangularEvenKernel.term (width N) (period N) s (halfSource z) τ w
      | true => TernaryThetaRectangularVectorKernel.term (width N) (period N) s (halfSource z) τ w) =
      ampl N b s z τ.im w * e (quadForm (cosetPt N s w) * τ.re) := by
  cases b
  · unfold TernaryThetaRectangularEvenKernel.term
    rw [← TernaryThetaSelectedDilation.gaussian_dilate, dilate_point,
      TernaryThetaSchwartz.gaussian_apply, TernaryThetaFrequency.scalar_factor, ampl, mul_comm]
    rfl
  · unfold TernaryThetaRectangularVectorKernel.term
    rw [← TernaryThetaSelectedDilation.test_dilate, dilate_point,
      TernaryThetaOddSchwartz.test_apply, TernaryThetaFrequency.scalar_factor, ampl]
    show _ * (_ * _) = _ * _ * _
    rw [show TernaryTraceZero.quadratic (cosetPt N s w) = quadForm (cosetPt N s w) from rfl]
    ring

theorem Knorm_eq (b : Bool) (s : Residues (width N) (period N)) (z τ : ℍ) :
    Knorm N b s z τ = kfac b τ.im * ∑' w, ampl N b s z τ.im w * e (quadForm (cosetPt N s w) * τ.re) := by
  cases b
  · simp only [Knorm, TernaryThetaRectangularEvenKernel.normalized, TernaryThetaRectangularEvenKernel.raw, kfac]
    congr 1
    exact tsum_congr fun w => lat_term_eq N false s z τ w
  · simp only [Knorm, TernaryThetaRectangularVectorKernel.normalized, TernaryThetaRectangularVectorKernel.raw, kfac]
    congr 1
    exact tsum_congr fun w => lat_term_eq N true s z τ w

theorem summable_ampl (b : Bool) (s : Residues (width N) (period N)) (z τ : ℍ) :
    Summable fun w => ‖ampl N b s z τ.im w‖ := by
  have h : Summable fun w => ampl N b s z τ.im w * e (quadForm (cosetPt N s w) * τ.re) := by
    cases b
    · exact (TernaryThetaRectangularEvenKernel.summable (width N) (period N) s (halfSource z) τ).congr
        fun w => lat_term_eq N false s z τ w
    · exact (TernaryThetaRectangularVectorKernel.summable (width N) (period N) s (halfSource z) τ).congr
        fun w => lat_term_eq N true s z τ w
  simpa [norm_mul, TernaryThetaFrequency.norm_e] using h.norm

/-- The Gaussian part of a kernel summand with `Q = μ` (parity `b`). -/
def kerTerm : Bool → ℝ → ℍ → (Fin 3 → ℝ) → ℂ
  | false, v, z, V => ((Real.exp (-Real.pi * v * delta z V ^ 2) : ℝ) : ℂ)
  | true, v, z, V => ((-delta z V * Real.exp (-Real.pi * v * delta z V ^ 2) : ℝ) : ℂ)

theorem exp_ampl (b : Bool) (s : Residues (width N) (period N)) (z : ℍ) (μ v : ℝ) (w : Fin 3 → ℤ)
    (h : quadForm (cosetPt N s w) = μ) :
    ampl N b s z v w = ((Real.exp (-2 * Real.pi * μ * v) : ℝ) : ℂ) *
      kerTerm b v z (cosetPt N s w) := by
  have hm : -(2 * Real.pi * v) * TernaryThetaMajorant.majorant z (cosetPt N s w) =
      -2 * Real.pi * μ * v + -Real.pi * v * delta z (cosetPt N s w) ^ 2 := by
    rw [majorant_eq_quad_add, h]; ring
  cases b
  · simp only [ampl, hm, Real.exp_add, kerTerm]
    push_cast; rfl
  · simp only [ampl, hm, Real.exp_add, negative_eq_neg_delta, kerTerm]
    push_cast; ring

/-- **Fourier coefficient of the theta kernel** in lattice form (any parity, any component `s`, any `μ` in the
coset class `Q(s) + ℤ`): `∫₀¹ e(−μu) Θ_s(z, u+iv) du = kernelCoeff_s(μ, v, z)`.  Generalises
`TernaryThetaKernelCoefficient.raw_coefficient`. -/
theorem kernel_coeff (b : Bool) (s : Residues (width N) (period N)) (z : ℍ) (μ v : ℝ) (hv : 0 < v)
    (hμ : ∃ k : ℤ, μ = quadForm (cosetPt N s 0) + k) :
    ∫ x in Ioc (0 : ℝ) 1, e (-μ * x) * Knorm N b s z (UpperHalfPlane.ofComplex (⟨x, v⟩ : ℂ)) =
      kernelCoeff N b s μ v z := by
  have hτ : ∀ x : ℝ, (UpperHalfPlane.ofComplex (⟨x, v⟩ : ℂ)).im = v ∧
      (UpperHalfPlane.ofComplex (⟨x, v⟩ : ℂ)).re = x := by
    intro x
    have : 0 < (⟨x, v⟩ : ℂ).im := hv
    rw [UpperHalfPlane.ofComplex_apply_of_im_pos this]
    exact ⟨rfl, rfl⟩
  have hK : ∀ x : ℝ, Knorm N b s z (UpperHalfPlane.ofComplex (⟨x, v⟩ : ℂ)) =
      kfac b v * ∑' w, ampl N b s z v w * e (quadForm (cosetPt N s w) * x) := by
    intro x
    rw [Knorm_eq, (hτ x).1, (hτ x).2]
  simp_rw [hK, mul_left_comm (e _), MeasureTheory.integral_const_mul]
  obtain ⟨k, hk⟩ := hμ
  rw [integral_e_tsum (ι := Fin 3 → ℤ) (fun w => ampl N b s z v w) (fun w => quadForm (cosetPt N s w)) μ
    (by simpa [(hτ 0).1] using summable_ampl N b s z (UpperHalfPlane.ofComplex (⟨0, v⟩ : ℂ)))
    (by
      intro w
      obtain ⟨m, hm⟩ := quadForm_cosetPt_sub N s w
      exact ⟨m - k, by push_cast; linarith⟩)]
  have key : ∀ w : Fin 3 → ℤ, (if quadForm (cosetPt N s w) = μ then ampl N b s z v w else 0) =
      ((Real.exp (-2 * Real.pi * μ * v) : ℝ) : ℂ) *
        (if quadForm (cosetPt N s w) = μ then
          kerTerm b v z (cosetPt N s w) else 0) := by
    intro w
    by_cases h : quadForm (cosetPt N s w) = μ
    · rw [if_pos h, if_pos h, exp_ampl N b s z μ v w h]
    · rw [if_neg h, if_neg h, mul_zero]
  simp_rw [key]
  rw [tsum_mul_left]
  cases b
  · simp only [kfac, kernelCoeff, kerTerm]
    push_cast
    ring
  · simp only [kfac, kernelCoeff, kerTerm]
    push_cast
    ring

theorem continuous_Knorm (b : Bool) (s : Residues (width N) (period N)) :
    Continuous (fun p : ℍ × ℍ => Knorm N b s p.1 p.2) := by
  cases b
  · exact TernaryThetaHalfComponentIntegrability.continuous_evenKernel (width N) (period N) s
  · exact TernaryThetaHalfComponentIntegrability.continuous_oddKernel (width N) (period N) s

theorem growth_Knorm (b : Bool) (s : Residues (width N) (period N)) :
    ThetaPolynomialDomainPairing.Growth 6 (Knorm N b s) := by
  cases b
  · exact TernaryThetaHalfComponentIntegrability.even_growth (width N) (period N) s
  · exact TernaryThetaHalfComponentIntegrability.odd_growth (width N) (period N) s

/-- **Fubini for the `u`-coefficient of a kernel pairing**: the `μ`-th coefficient of `τ ↦ ∫_{domain} conj F · Θ_s(z,τ)`
is `∫_{domain} conj F · kernelCoeff_s(μ,v,·)`. -/
theorem fubini_coeff {F : ℍ → ℂ} (hF : Continuous F) (hd : TernaryThetaDomainPairing.AllCuspDecay F)
    (Θ : ℍ → ℍ → ℂ) (Kc : ℍ → ℂ) (hcont : Continuous (fun p : ℍ × ℍ => Θ p.1 p.2))
    (hg : ThetaPolynomialDomainPairing.Growth 6 Θ) (μ v : ℝ) (hv : 0 < v)
    (hμ : ∀ z : ℍ, ∫ x in Ioc (0 : ℝ) 1, e (-μ * x) * Θ z (UpperHalfPlane.ofComplex (⟨x, v⟩ : ℂ)) = Kc z) :
    ∫ x in Ioc (0 : ℝ) 1, e (-μ * x) *
        ∫ z in domain N, star (F z) * Θ z (UpperHalfPlane.ofComplex (⟨x, v⟩ : ℂ)) =
      ∫ z in domain N, star (F z) * Kc z := by
  have hh : ∀ x : ℝ, UpperHalfPlane.ofComplex (⟨x, v⟩ : ℂ) = TernaryThetaKernelCoefficient.horizontal v hv x := by
    intro x
    have : 0 < (⟨x, v⟩ : ℂ).im := hv
    rw [UpperHalfPlane.ofComplex_apply_of_im_pos this]
    rfl
  simp_rw [hh]
  obtain ⟨B, hB, hbound⟩ := ThetaPolynomialDomainPairing.domain_bound N F Θ hF hcont
    hg hd
    ((isCompact_Icc (a := (0 : ℝ)) (b := 1)).image (TernaryThetaKernelCoefficient.continuous_horizontal v hv))
  haveI : IsFiniteMeasure (volume.restrict (domain N)) := ⟨by simpa using TernaryThetaPrincipalDomain.volume_lt_top N⟩
  haveI : IsFiniteMeasure (volume.restrict (Ioc (0 : ℝ) 1)) := ⟨by simp⟩
  have hint : Integrable (Function.uncurry fun (x : ℝ) (z : ℍ) =>
      e (-μ * x) * (star (F z) * Θ z (TernaryThetaKernelCoefficient.horizontal v hv x)))
      ((volume.restrict (Ioc (0 : ℝ) 1)).prod (volume.restrict (domain N))) := by
    have hc : Continuous (Function.uncurry fun (x : ℝ) (z : ℍ) =>
        e (-μ * x) * (star (F z) * Θ z (TernaryThetaKernelCoefficient.horizontal v hv x))) := by
      have h1 : Continuous fun p : ℝ × ℍ => e (-μ * p.1) :=
        TernaryThetaFrequency.continuous_e.comp (continuous_const.mul continuous_fst)
      have h2 : Continuous fun p : ℝ × ℍ => star (F p.2) := continuous_star.comp (hF.comp continuous_snd)
      have h3 : Continuous fun p : ℝ × ℍ => Θ p.2 (TernaryThetaKernelCoefficient.horizontal v hv p.1) :=
        hcont.comp (continuous_snd.prodMk
          ((TernaryThetaKernelCoefficient.continuous_horizontal v hv).comp continuous_fst))
      exact h1.mul (h2.mul h3)
    refine (integrable_const B).mono' hc.aestronglyMeasurable ?_
    rw [Measure.prod_restrict]
    refine (ae_restrict_iff' ((measurableSet_Ioc).prod (TernaryThetaPrincipalDomain.measurableSet_domain N))).2 (ae_of_all _ ?_)
    rintro ⟨x, z⟩ ⟨hx, hz⟩
    have := hbound z hz (TernaryThetaKernelCoefficient.horizontal v hv x)
      ⟨x, ⟨hx.1.le, hx.2⟩, rfl⟩
    simpa [ThetaPolynomialDomainPairing.pairing, norm_mul, TernaryThetaFrequency.norm_e] using this
  have hswap := MeasureTheory.integral_integral_swap hint
  calc _ = ∫ x in Ioc (0 : ℝ) 1, ∫ z in domain N, e (-μ * x) *
          (star (F z) * Θ z (TernaryThetaKernelCoefficient.horizontal v hv x)) := by
        simp_rw [MeasureTheory.integral_const_mul]
    _ = ∫ z in domain N, ∫ x in Ioc (0 : ℝ) 1, e (-μ * x) *
          (star (F z) * Θ z (TernaryThetaKernelCoefficient.horizontal v hv x)) := hswap
    _ = _ := by
        refine integral_congr_ae (ae_of_all _ fun z => ?_)
        simp_rw [mul_left_comm (e _) (star (F z)), MeasureTheory.integral_const_mul]
        congr 1
        rw [← hμ z]
        simp_rw [hh]

/-- The frequency class `Q(s) + ℤ` of a component is invariant under the source action. -/
theorem quadClass_act (g : CongruenceSubgroup.Gamma0 N) (s : Residues (width N) (period N)) :
    ∃ m : ℤ, quadForm (cosetPt N (TernaryThetaAffineSourceAction.act g s) 0) - quadForm (cosetPt N s 0) = m := by
  have h := TernaryThetaAffineSourceCovariance.physical_point_action g s 0
  rw [dilate_point, dilate_point] at h
  have hq : quadForm (cosetPt N (TernaryThetaAffineSourceAction.act g s)
      (TernaryThetaAffineSourceCovariance.reindex g s 0)) = quadForm (cosetPt N s 0) := by
    rw [h]
    exact TernaryTraceZero.quadratic_conjugate _ _
  obtain ⟨m, hm⟩ := quadForm_cosetPt_sub N (TernaryThetaAffineSourceAction.act g s)
    (TernaryThetaAffineSourceCovariance.reindex g s 0)
  exact ⟨-m, by push_cast; linarith⟩

theorem growth_sum {ι : Type*} (t : Finset ι) (Θ : ι → ℍ → ℍ → ℂ) (c : ℂ) {k : ℕ}
    (h : ∀ i, ThetaPolynomialDomainPairing.Growth k (Θ i)) :
    ThetaPolynomialDomainPairing.Growth k (fun z τ => c * ∑ i ∈ t, Θ i z τ) := by
  intro σ δ hδ H
  choose C hC0 hC using fun i => h i σ δ hδ H
  refine ⟨‖c‖ * ∑ i ∈ t, C i, mul_nonneg (norm_nonneg _) (Finset.sum_nonneg fun i _ => hC0 i), ?_⟩
  intro z hz1 hz2 τ hτ1 hτ2
  rw [norm_mul]
  calc ‖c‖ * ‖∑ i ∈ t, Θ i (σ • z) τ‖ ≤ ‖c‖ * ∑ i ∈ t, C i * z.im ^ k :=
        mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans
          (Finset.sum_le_sum fun i _ => hC i z hz1 hz2 τ hτ1 hτ2)) (norm_nonneg _)
    _ = ‖c‖ * (∑ i ∈ t, C i) * z.im ^ k := by rw [← Finset.sum_mul]; ring

end Kernel

/-- **X1 (uCoeff_lattice).**  The `μ`-th `u`-Fourier coefficient at height `v` of the component `s` of the Shintani lift
is the integral of `conj F` against the `image`-average of the `μ`-th coefficients of the theta kernels of the cosets `h·s`:
`uCoeff μ (θ*F_s) v = cov⁻¹ ∫_{domain(q²)} conj(F z) · |image|⁻¹ Σ_{h ∈ image} kernelCoeff_{h s}(μ, v, z) dμ(z)`.

*Statement fixed*: (i) the lift `shintaniVec` uses the **projected** kernel (average over the finite image of `Γ₀(q²)`
in the permutations of the residues), so the plain `kernelCoeff_s` is wrong in general (`Γ(N)` does not act trivially on the
residues, hence `∫_D conj F · Θ_{h s} ≠ ∫_D conj F · Θ_s` for the fundamental domain `D` of `Γ(N)`); the `image`-average is
exactly what the lift contains.  (ii) `μ` must lie in the class `Q(s) + ℤ` (else the Fourier coefficient of the lattice sum is not
the indicator `Q = μ`); this class is `image`-invariant (`quadClass_act`).  (iii) The odd kernel carries `−δ` (see `kernelCoeff`).
Proof: Fubini over `u ∈ [0,1]`, `z ∈ domain` (`fubini_coeff`, kernel bounded on the compact segment by `domain_bound`),
termwise integration of the absolutely convergent lattice sum (`kernel_coeff`; the model is
`TernaryThetaKernelCoefficient.raw_coefficient`).  R7 §2.1. -/
theorem uCoeff_lattice (b : Bool) {F : ℍ → ℂ} (hF : POS.IsRegTest q F)
    (s : VecIndex q) (μ : ℝ) (v : ℝ) (hv : 0 < v)
    (hμ : ∃ k : ℤ, μ = quadForm (cosetPt (q * q) s 0) + k) :
    uCoeff μ (POS.shintaniVec b F s) v =
      (coveringDegree (q * q) : ℂ)⁻¹ *
        ∫ z in domain (q * q), star (F z) *
          ((Fintype.card (TernaryThetaAffineSourceSpace.image (q * q)) : ℂ)⁻¹ *
            ∑ h : TernaryThetaAffineSourceSpace.image (q * q), kernelCoeff (q * q) b (h.val s) μ v z) := by
  set N := q * q with hN
  let Θ : ℍ → ℍ → ℂ := fun z τ => (Fintype.card (TernaryThetaAffineSourceSpace.image N) : ℂ)⁻¹ *
    ∑ h : TernaryThetaAffineSourceSpace.image N, Knorm N b (h.val s) z τ
  have hshin : ∀ τ, POS.shintaniVec b F s τ =
      (coveringDegree N : ℂ)⁻¹ * ∫ z in domain N, star (F z) * Θ z τ := by
    intro τ
    cases b <;> rfl
  have hμh : ∀ h : TernaryThetaAffineSourceSpace.image N,
      ∃ k : ℤ, μ = quadForm (cosetPt N (h.val s) 0) + k := by
    intro h
    obtain ⟨k, hk⟩ := hμ
    obtain ⟨g, hg⟩ := h.property
    obtain ⟨m, hm⟩ := quadClass_act N g s
    have : h.val s = TernaryThetaAffineSourceAction.act g s := by rw [← hg]; rfl
    rw [this]
    exact ⟨k - m, by push_cast; linarith⟩
  have hcoef : ∀ z : ℍ, ∫ x in Ioc (0 : ℝ) 1, e (-μ * x) * Θ z (UpperHalfPlane.ofComplex (⟨x, v⟩ : ℂ)) =
      (Fintype.card (TernaryThetaAffineSourceSpace.image N) : ℂ)⁻¹ *
        ∑ h : TernaryThetaAffineSourceSpace.image N, kernelCoeff N b (h.val s) μ v z := by
    intro z
    have hh : ∀ x : ℝ, UpperHalfPlane.ofComplex (⟨x, v⟩ : ℂ) = TernaryThetaKernelCoefficient.horizontal v hv x := by
      intro x
      have h0 : 0 < (⟨x, v⟩ : ℂ).im := hv
      rw [UpperHalfPlane.ofComplex_apply_of_im_pos h0]; rfl
    have e1 : ∀ x : ℝ, e (-μ * x) * Θ z (UpperHalfPlane.ofComplex (⟨x, v⟩ : ℂ)) =
        (Fintype.card (TernaryThetaAffineSourceSpace.image N) : ℂ)⁻¹ *
          ∑ h : TernaryThetaAffineSourceSpace.image N,
            e (-μ * x) * Knorm N b (h.val s) z (UpperHalfPlane.ofComplex (⟨x, v⟩ : ℂ)) := by
      intro x
      simp only [Θ]
      rw [mul_left_comm, Finset.mul_sum]
    simp_rw [e1]
    rw [MeasureTheory.integral_const_mul, MeasureTheory.integral_finset_sum]
    · congr 1
      exact Finset.sum_congr rfl fun h _ => kernel_coeff N b (h.val s) z μ v hv (hμh h)
    · intro h _
      have hc : Continuous fun x : ℝ => e (-μ * x) *
          Knorm N b (h.val s) z (TernaryThetaKernelCoefficient.horizontal v hv x) :=
        (TernaryThetaFrequency.continuous_e.comp (continuous_const.mul continuous_id)).mul
          ((continuous_Knorm N b (h.val s)).comp (continuous_const.prodMk
            (TernaryThetaKernelCoefficient.continuous_horizontal v hv)))
      simp_rw [hh]
      exact hc.integrableOn_Ioc
  have hΘc : Continuous (fun p : ℍ × ℍ => Θ p.1 p.2) :=
    continuous_const.mul (continuous_finset_sum _ fun h _ => continuous_Knorm N b (h.val s))
  have hΘg : ThetaPolynomialDomainPairing.Growth 6 Θ :=
    growth_sum Finset.univ (fun h : TernaryThetaAffineSourceSpace.image N => Knorm N b (h.val s)) _
      (fun h => growth_Knorm N b (h.val s))
  have := fubini_coeff N hF.2.continuous hF.2.decay Θ _ hΘc hΘg μ v hv hcoef
  unfold uCoeff
  simp_rw [hshin, mul_left_comm (e _), MeasureTheory.integral_const_mul]
  rw [this]

/-- **X1 for the Kohnen component** `residueIndex` (fixed by the `image`, so no average): 
`uCoeff 1 (θ*F_{s₀}) v = cov⁻¹ ∫_{domain} conj F · kernelCoeff_{s₀}(1, v, z)`. -/
theorem uCoeff_lattice_residue (b : Bool) {F : ℍ → ℂ} (hF : POS.IsRegTest q F) (v : ℝ) (hv : 0 < v) :
    uCoeff 1 (POS.shintaniVec b F (TernaryThetaAffineIndex.residueIndex (q * q))) v =
      (coveringDegree (q * q) : ℂ)⁻¹ *
        ∫ z in domain (q * q), star (F z) *
          kernelCoeff (q * q) b (TernaryThetaAffineIndex.residueIndex (q * q)) 1 v z := by
  have hμ : ∃ k : ℤ, (1 : ℝ) = quadForm (cosetPt (q * q) (TernaryThetaAffineIndex.residueIndex (q * q)) 0) + k := by
    refine ⟨0, ?_⟩
    rw [← dilate_point, TernaryThetaAffineIndex.point_formula]
    simp [quadForm, TernaryThetaSelectedDilation.dilateVector]
  rw [uCoeff_lattice b hF _ 1 v hv hμ]
  congr 1
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
  simp only [TernaryThetaAffineSourceSpace.image_fixes_affine, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have : (Fintype.card (TernaryThetaAffineSourceSpace.image (q * q)) : ℂ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  field_simp

/-- The frequency class `Q(s) + ℤ` is invariant under the unit scalings. -/
theorem quadClass_unitAct (N : ℕ) [NeZero N] (a : (ZMod (period N))ˣ) (s : Residues (width N) (period N)) :
    ∃ m : ℤ, quadForm (cosetPt N (POS.Unit.unitAct N a s) 0) - quadForm (cosetPt N s 0) = m := by
  have hN : (N : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne N
  set p' : ℤ := ((a * s.2.1 : ZMod (period N)).val : ℤ) * (((a⁻¹ : (ZMod (period N))ˣ) : ZMod (period N)) * s.2.2).val
  set p : ℤ := (s.2.1.val : ℤ) * (s.2.2.val : ℤ)
  have hdvd : ((period N : ℕ) : ℤ) ∣ p' - p := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    simp only [p', p, Int.cast_sub, Int.cast_mul, Int.cast_natCast, ZMod.natCast_zmod_val]
    have : (a : ZMod (period N)) * s.2.1 * (((a⁻¹ : (ZMod (period N))ˣ) : ZMod (period N)) * s.2.2) =
        s.2.1 * s.2.2 := by
      calc _ = ((a * (a⁻¹ : (ZMod (period N))ˣ) : (ZMod (period N))ˣ) : ZMod (period N)) * (s.2.1 * s.2.2) := by
            push_cast; ring
        _ = _ := by simp
    rw [this]; ring
  obtain ⟨m, hm⟩ := hdvd
  refine ⟨m, ?_⟩
  have hm' : (p' : ℝ) - p = (4 * N : ℝ) * m := by
    have := congrArg (fun x : ℤ => (x : ℝ)) hm
    simpa [period] using this
  simp only [quadForm, cosetPt, POS.Unit.unitAct, Equiv.coe_fn_mk]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
    Nat.cast_zero, Pi.zero_apply, Int.cast_zero, mul_zero, add_zero]
  have hp' : (((a * s.2.1 : ZMod (period N)).val : ℝ)) * ((((a⁻¹ : (ZMod (period N))ˣ) : ZMod (period N)) * s.2.2).val : ℝ) = p' := by
    simp [p']
  have hp : (s.2.1.val : ℝ) * (s.2.2.val : ℝ) = p := by simp [p]
  have : ∀ x y : ℝ, (x / (2 * N)) * (y / 2) = x * y / (4 * N) := fun x y => by field_simp; ring
  rw [this, this, hp', hp]
  field_simp
  linear_combination (4 * (N : ℝ)) * hm'

/-- The frequency class `Q(s) + ℤ` is invariant under the whole group `imageU`. -/
theorem quadClass_imageU (N : ℕ) [NeZero N] (σ : Equiv.Perm (Residues (width N) (period N)))
    (hσ : σ ∈ POS.Unit.imageU N) (s : Residues (width N) (period N)) :
    ∃ m : ℤ, quadForm (cosetPt N (σ s) 0) - quadForm (cosetPt N s 0) = m := by
  induction hσ using Subgroup.closure_induction generalizing s with
  | mem x hx =>
    rcases hx with ⟨g, rfl⟩ | ⟨a, rfl⟩
    · exact quadClass_act N g s
    · exact quadClass_unitAct N a s
  | one => exact ⟨0, by simp⟩
  | mul x y _ _ hx hy =>
    obtain ⟨m1, h1⟩ := hx (y s)
    obtain ⟨m2, h2⟩ := hy s
    exact ⟨m1 + m2, by push_cast; simp only [Equiv.Perm.coe_mul, Function.comp_apply]; linarith⟩
  | inv x _ hx =>
    obtain ⟨m, h⟩ := hx (x⁻¹ s)
    have e : x (x⁻¹ s) = s := by simp
    rw [e] at h
    exact ⟨-m, by push_cast; linarith⟩

/-- The frequency class of the components `s(n,j)` is `1/n²` for `n ∣ 4N`. -/
theorem quadClass_firstFamily (N : ℕ) [NeZero N] (n : ℕ) (hn : n ∈ (4 * N).divisors) (j : ZMod (period N)) :
    ∃ m : ℤ, (1 / (n : ℝ) ^ 2) = quadForm (cosetPt N (firstFamily N n j) 0) + m := by
  have hn' := Nat.dvd_of_mem_divisors hn
  have hn0 : 0 < n := Nat.pos_of_mem_divisors hn
  have hN : (N : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne N
  refine ⟨0, ?_⟩
  have hval : ((((4 * N / n : ℕ) : ZMod (2 * (width N) ^ 2))).val) = 4 * N / n := by
    apply ZMod.val_natCast_of_lt
    have h1 : 4 * N / n ≤ 4 * N := Nat.div_le_self _ _
    have : 0 < N := NeZero.pos N
    simp only [width]
    nlinarith
  obtain ⟨c, hc⟩ := hn'
  have hc0 : 0 < c := by
    rcases Nat.eq_zero_or_pos c with h | h
    · subst h; simp at hc; exact absurd hc (NeZero.ne N)
    · exact h
  have hq : 4 * N / n = c := by
    rw [hc]; exact Nat.mul_div_cancel_left c hn0
  have hval' := hval.trans hq
  simp only [quadForm, cosetPt, firstFamily]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
    Nat.cast_zero, Pi.zero_apply, Int.cast_zero, mul_zero, add_zero, hval', ZMod.val_zero]
  have hnr : (n : ℝ) ≠ 0 := by exact_mod_cast hn0.ne'
  have hcr : (4 * N : ℝ) = n * c := by exact_mod_cast hc
  have hc' : ((c : ℕ) : ℝ) ≠ 0 := by exact_mod_cast hc0.ne'
  have h4 : (c : ℝ) / (4 * N) = 1 / n := by rw [hcr]; field_simp
  rw [h4]; ring

/-- Integrability of `conj F · kernelCoeff` on the principal domain (absolute convergence of the lattice sum;
needed to interchange the finite sums of `xi_lattice` with the integral). -/
theorem integrableOn_star_kernelCoeff (b : Bool) {F : ℍ → ℂ} (hF : POS.IsRegTest q F)
    (s : VecIndex q) (μ : ℝ) (v : ℝ) (hv : 0 < v) :
    IntegrableOn (fun z => star (F z) * kernelCoeff (q * q) b s μ v z) (domain (q * q)) := by
  by_cases hμ : ∃ k : ℤ, μ = quadForm (cosetPt (q * q) s 0) + k
  swap
  · have h0 : ∀ z, kernelCoeff (q * q) b s μ v z = 0 := by
      intro z
      have hne : ∀ w, quadForm (cosetPt (q * q) s w) ≠ μ := by
        intro w hw
        obtain ⟨m, hm⟩ := quadForm_cosetPt_sub (q * q) s w
        exact hμ ⟨m, by linarith⟩
      cases b <;> simp [kernelCoeff, hne]
    simp [h0]
  have hFc := hF.2.continuous
  have hFd := hF.2.decay
  set Θ := Knorm (q * q) b s
  obtain ⟨B, hB, hbound⟩ := ThetaPolynomialDomainPairing.domain_bound (q * q) F Θ hFc
    (continuous_Knorm (q * q) b s) (growth_Knorm (q * q) b s) hFd
    ((isCompact_Icc (a := (0 : ℝ)) (b := 1)).image (TernaryThetaKernelCoefficient.continuous_horizontal v hv))
  haveI : IsFiniteMeasure (volume.restrict (domain (q * q))) :=
    ⟨by simpa using TernaryThetaPrincipalDomain.volume_lt_top (q * q)⟩
  haveI : IsFiniteMeasure (volume.restrict (Ioc (0 : ℝ) 1)) := ⟨by simp⟩
  have hint : Integrable (Function.uncurry fun (x : ℝ) (z : ℍ) =>
      e (-μ * x) * (star (F z) * Θ z (TernaryThetaKernelCoefficient.horizontal v hv x)))
      ((volume.restrict (Ioc (0 : ℝ) 1)).prod (volume.restrict (domain (q * q)))) := by
    have hc : Continuous (Function.uncurry fun (x : ℝ) (z : ℍ) =>
        e (-μ * x) * (star (F z) * Θ z (TernaryThetaKernelCoefficient.horizontal v hv x))) := by
      have h1 : Continuous fun p : ℝ × ℍ => e (-μ * p.1) :=
        TernaryThetaFrequency.continuous_e.comp (continuous_const.mul continuous_fst)
      have h2 : Continuous fun p : ℝ × ℍ => star (F p.2) := continuous_star.comp (hFc.comp continuous_snd)
      have h3 : Continuous fun p : ℝ × ℍ => Θ p.2 (TernaryThetaKernelCoefficient.horizontal v hv p.1) :=
        (continuous_Knorm (q * q) b s).comp (continuous_snd.prodMk
          ((TernaryThetaKernelCoefficient.continuous_horizontal v hv).comp continuous_fst))
      exact h1.mul (h2.mul h3)
    refine (integrable_const B).mono' hc.aestronglyMeasurable ?_
    rw [Measure.prod_restrict]
    refine (ae_restrict_iff' ((measurableSet_Ioc).prod
      (TernaryThetaPrincipalDomain.measurableSet_domain (q * q)))).2 (ae_of_all _ ?_)
    rintro ⟨x, z⟩ ⟨hx, hz⟩
    have := hbound z hz (TernaryThetaKernelCoefficient.horizontal v hv x)
      ⟨x, ⟨hx.1.le, hx.2⟩, rfl⟩
    simpa [ThetaPolynomialDomainPairing.pairing, norm_mul, TernaryThetaFrequency.norm_e] using this
  have h := hint.integral_prod_right
  refine h.congr (ae_of_all _ fun z => ?_)
  have hh : ∀ x : ℝ, UpperHalfPlane.ofComplex (⟨x, v⟩ : ℂ) =
      TernaryThetaKernelCoefficient.horizontal v hv x := by
    intro x
    have : 0 < (⟨x, v⟩ : ℂ).im := hv
    rw [UpperHalfPlane.ofComplex_apply_of_im_pos this]
    rfl
  simp only [Function.uncurry_apply_pair]
  simp_rw [mul_left_comm (e _) (star (F z)), MeasureTheory.integral_const_mul]
  congr 1
  rw [← kernel_coeff (q * q) b s z μ v hv hμ]
  simp_rw [hh]
  rfl

/-- `uCoeff` of the projected lift is the group average of `uCoeff` of the components. -/
theorem uCoeff_shintaniVecU (b : Bool) {F : ℍ → ℂ} (hF : POS.IsRegTest q F)
    (r : VecIndex q) (μ : ℝ) (v : ℝ) (hv : 0 < v) :
    uCoeff μ (POS.Unit.shintaniVecU b F r) v =
      (Fintype.card (imageU (q * q)) : ℂ)⁻¹ *
        ∑ h : imageU (q * q), uCoeff μ (POS.shintaniVec b F (h.val r)) v := by
  have hc : ∀ s, Continuous (fun u : ℝ => e (-μ * u) *
      POS.shintaniVec (q := q) b F s (UpperHalfPlane.ofComplex (⟨u, v⟩ : ℂ))) := by
    intro s
    have h1 : Continuous (fun u : ℝ => e (-μ * u)) := by
      unfold e; fun_prop
    have h2 : Continuous (fun u : ℝ => UpperHalfPlane.ofComplex (⟨u, v⟩ : ℂ)) := by
      have : (fun u : ℝ => UpperHalfPlane.ofComplex (⟨u, v⟩ : ℂ)) =
          fun u : ℝ => (⟨⟨u, v⟩, hv⟩ : ℍ) := by
        funext u
        exact UpperHalfPlane.ofComplex_apply_of_im_pos (z := (⟨u, v⟩ : ℂ)) hv
      rw [this]
      exact Continuous.upperHalfPlaneMk (Complex.equivRealProdCLM.symm.continuous.comp (continuous_id.prodMk continuous_const) :
        Continuous fun u : ℝ => (⟨u, v⟩ : ℂ)) (fun _ => hv)
    exact h1.mul ((POS.shintaniVec_continuous (q := q) b hF.2 s).comp h2)
  unfold uCoeff
  have e1 : ∀ u : ℝ, e (-μ * u) * POS.Unit.shintaniVecU b F r (UpperHalfPlane.ofComplex (⟨u, v⟩ : ℂ)) =
      ∑ h : imageU (q * q), (Fintype.card (imageU (q * q)) : ℂ)⁻¹ *
        (e (-μ * u) * POS.shintaniVec b F (h.val r) (UpperHalfPlane.ofComplex (⟨u, v⟩ : ℂ))) := by
    intro u
    unfold POS.Unit.shintaniVecU
    rw [POS.Unit.projectU_apply_eq_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun h _ => by ring
  simp_rw [e1]
  rw [MeasureTheory.integral_finset_sum, Finset.mul_sum]
  · exact Finset.sum_congr rfl fun h _ => MeasureTheory.integral_const_mul _ _
  · intro h _
    exact ((hc _).integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self).const_mul _

/-- **X2 (xi_lattice).**  `Ξ` of the *projected* lift as a weighted lattice sum:
`Ξ(projectU θ*F, v) = cov⁻¹ ∫_{domain} conj F · Θ^U_v dμ`, where
`Θ^U_v(z) = |H|⁻¹ Σ_{h ∈ imageU} Σ_{n∣4N} n^{e} Σ_j e(−nj/4N) kernelCoeff_{h·s(n,j)}(1/n², n²v, z)`.
Follows from X1 applied to the components `h·s(n,j)` (`projectU g r = |H|⁻¹ Σ_h g(h r)`, `FinitePermutationProjector.project`)
and linearity of the integral.  R7 §2.1.

*Note*: `uCoeff_lattice` contains the `image`-average of the kernels, which is absorbed here since
`image ≤ imageU` is a group (`avg_{h∈U} avg_{h'∈image} f(h'h s) = avg_{h∈U} f(h s)`).  The frequency-class hypothesis
`μ ∈ Q(h s) + ℤ` of `uCoeff_lattice` holds for `μ = 1/n²`, `h s = h·firstFamily n j` (`Q(cosetPt (firstFamily n j) 0) − 1/n² ∈ ℤ`
because `n ∣ 4N`; invariance under `image` is `quadClass_act`, under `unitAct` since `(a r₁)(a⁻¹ r₂) ≡ r₁ r₂ mod 4N`). -/
theorem xi_lattice (b : Bool) {F : ℍ → ℂ} (hF : POS.IsRegTest q F) (v : ℝ) (hv : 0 < v) :
    Xi (q * q) b (shintaniVecU b F) v =
      (coveringDegree (q * q) : ℂ)⁻¹ *
        ∫ z in domain (q * q), star (F z) *
          ((Fintype.card (imageU (q * q)) : ℂ)⁻¹ * ∑ h : imageU (q * q),
            ∑ n ∈ (4 * (q * q)).divisors, (((n : ℝ) ^ (xiExp b) : ℝ) : ℂ) *
              ∑ j : ZMod (period (q * q)), e (-((n : ℝ) * (j.val : ℝ) / (4 * (q * q : ℕ)))) *
                kernelCoeff (q * q) b (h.val (firstFamily (q * q) n j)) (1 / (n : ℝ) ^ 2) ((n : ℝ) ^ 2 * v) z) := by
  set c : ℂ := (Fintype.card (imageU (q * q)) : ℂ)⁻¹ with hc
  set cov : ℂ := (coveringDegree (q * q) : ℂ)⁻¹ with hcov
  have hn : ∀ n ∈ (4 * (q * q)).divisors, 0 < (n : ℝ) ^ 2 * v := fun n hn =>
    mul_pos (by have := Nat.pos_of_mem_divisors hn; positivity) hv
  have himg : ∀ h' : TernaryThetaAffineSourceSpace.image (q * q), h'.val ∈ imageU (q * q) := by
    intro h'
    obtain ⟨g, hg⟩ := h'.property
    exact Subgroup.subset_closure (Or.inl ⟨g, hg⟩)
  have step : ∀ n ∈ (4 * (q * q)).divisors, ∀ j : ZMod (period (q * q)),
      uCoeff (1 / (n : ℝ) ^ 2) (shintaniVecU b F (firstFamily (q * q) n j)) ((n : ℝ) ^ 2 * v) =
        c * cov * ∑ h : imageU (q * q), ∫ z in domain (q * q), star (F z) *
          kernelCoeff (q * q) b (h.val (firstFamily (q * q) n j)) (1 / (n : ℝ) ^ 2) ((n : ℝ) ^ 2 * v) z := by
    intro n hn' j
    set I : VecIndex q → ℂ := fun t => ∫ z in domain (q * q), star (F z) *
      kernelCoeff (q * q) b t (1 / (n : ℝ) ^ 2) ((n : ℝ) ^ 2 * v) z with hI
    have each : ∀ h : imageU (q * q),
        uCoeff (1 / (n : ℝ) ^ 2) (POS.shintaniVec b F (h.val (firstFamily (q * q) n j))) ((n : ℝ) ^ 2 * v) =
          cov * ((Fintype.card (TernaryThetaAffineSourceSpace.image (q * q)) : ℂ)⁻¹ *
            ∑ h' : TernaryThetaAffineSourceSpace.image (q * q), I (h'.val (h.val (firstFamily (q * q) n j)))) := by
      intro h
      have hμh : ∀ h' : TernaryThetaAffineSourceSpace.image (q * q),
          ∃ k : ℤ, (1 / (n : ℝ) ^ 2) =
            quadForm (cosetPt (q * q) (h'.val (h.val (firstFamily (q * q) n j))) 0) + k := by
        intro h'
        obtain ⟨m1, h1⟩ := quadClass_firstFamily (q * q) n hn' j
        obtain ⟨m2, h2⟩ := quadClass_imageU (q * q) (h'.val * h.val) (mul_mem (himg h') h.property)
          (firstFamily (q * q) n j)
        exact ⟨m1 - m2, by push_cast; simp only [Equiv.Perm.coe_mul, Function.comp_apply] at h2; linarith⟩
      rw [uCoeff_lattice b hF _ _ _ (hn n hn') (by simpa using hμh 1)]
      congr 1
      rw [show (fun z => star (F z) * ((Fintype.card (TernaryThetaAffineSourceSpace.image (q * q)) : ℂ)⁻¹ *
          ∑ h' : TernaryThetaAffineSourceSpace.image (q * q), kernelCoeff (q * q) b (h'.val (h.val (firstFamily (q * q) n j)))
            (1 / (n : ℝ) ^ 2) ((n : ℝ) ^ 2 * v) z)) = fun z =>
          (Fintype.card (TernaryThetaAffineSourceSpace.image (q * q)) : ℂ)⁻¹ *
            ∑ h' : TernaryThetaAffineSourceSpace.image (q * q), (star (F z) * kernelCoeff (q * q) b (h'.val (h.val (firstFamily (q * q) n j)))
            (1 / (n : ℝ) ^ 2) ((n : ℝ) ^ 2 * v) z) from by
        funext z; rw [mul_left_comm, Finset.mul_sum]]
      rw [MeasureTheory.integral_const_mul, MeasureTheory.integral_finset_sum]
      intro h' _
      exact integrableOn_star_kernelCoeff b hF _ _ _ (hn n hn')
    rw [uCoeff_shintaniVecU b hF _ _ _ (hn n hn'), Finset.sum_congr rfl fun h _ => each h]
    have hcard : (Fintype.card (TernaryThetaAffineSourceSpace.image (q * q)) : ℂ) ≠ 0 := by
      exact_mod_cast Fintype.card_ne_zero
    have hshift : ∀ h' : TernaryThetaAffineSourceSpace.image (q * q),
        ∑ h : imageU (q * q), I (h'.val (h.val (firstFamily (q * q) n j))) =
          ∑ h : imageU (q * q), I (h.val (firstFamily (q * q) n j)) := by
      intro h'
      exact Fintype.sum_equiv (Equiv.mulLeft (⟨h'.val, himg h'⟩ : imageU (q * q))) _ _ (fun h => rfl)
    rw [← Finset.mul_sum, ← Finset.mul_sum]
    rw [Finset.sum_comm, Finset.sum_congr rfl fun h' _ => hshift h', Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul]
    simp only [hI]
    have hcardU : (Fintype.card (imageU (q * q)) : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    rw [hc]
    field_simp
  unfold Xi
  rw [Finset.sum_congr rfl fun n hn' => by
    rw [Finset.sum_congr rfl fun j _ => by rw [step n hn' j]]]
  have hint : ∀ h : imageU (q * q), ∀ n ∈ (4 * (q * q)).divisors, ∀ j : ZMod (period (q * q)),
      Integrable (fun z => star (F z) * kernelCoeff (q * q) b (h.val (firstFamily (q * q) n j))
        (1 / (n : ℝ) ^ 2) ((n : ℝ) ^ 2 * v) z) (volume.restrict (domain (q * q))) :=
    fun h n hn' j => integrableOn_star_kernelCoeff b hF _ _ _ (hn n hn')
  have rhs : (∫ z in domain (q * q), star (F z) *
      (c * ∑ h : imageU (q * q), ∑ n ∈ (4 * (q * q)).divisors, (((n : ℝ) ^ (xiExp b) : ℝ) : ℂ) *
        ∑ j : ZMod (period (q * q)), e (-((n : ℝ) * (j.val : ℝ) / (4 * (q * q : ℕ)))) *
          kernelCoeff (q * q) b (h.val (firstFamily (q * q) n j)) (1 / (n : ℝ) ^ 2) ((n : ℝ) ^ 2 * v) z)) =
      c * ∑ h : imageU (q * q), ∑ n ∈ (4 * (q * q)).divisors, (((n : ℝ) ^ (xiExp b) : ℝ) : ℂ) *
        ∑ j : ZMod (period (q * q)), e (-((n : ℝ) * (j.val : ℝ) / (4 * (q * q : ℕ)))) *
          ∫ z in domain (q * q), star (F z) *
            kernelCoeff (q * q) b (h.val (firstFamily (q * q) n j)) (1 / (n : ℝ) ^ 2) ((n : ℝ) ^ 2 * v) z := by
    have e1 : ∀ z : ℍ, star (F z) *
      (c * ∑ h : imageU (q * q), ∑ n ∈ (4 * (q * q)).divisors, (((n : ℝ) ^ (xiExp b) : ℝ) : ℂ) *
        ∑ j : ZMod (period (q * q)), e (-((n : ℝ) * (j.val : ℝ) / (4 * (q * q : ℕ)))) *
          kernelCoeff (q * q) b (h.val (firstFamily (q * q) n j)) (1 / (n : ℝ) ^ 2) ((n : ℝ) ^ 2 * v) z) =
      c * ∑ h : imageU (q * q), ∑ n ∈ (4 * (q * q)).divisors, (((n : ℝ) ^ (xiExp b) : ℝ) : ℂ) *
        ∑ j : ZMod (period (q * q)), e (-((n : ℝ) * (j.val : ℝ) / (4 * (q * q : ℕ)))) *
          (star (F z) * kernelCoeff (q * q) b (h.val (firstFamily (q * q) n j)) (1 / (n : ℝ) ^ 2) ((n : ℝ) ^ 2 * v) z) := by
      intro z
      simp only [Finset.mul_sum]
      refine Finset.sum_congr rfl fun h _ => Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun j _ => ?_
      ring
    simp_rw [e1]
    rw [integral_const_mul, integral_finset_sum _ fun h _ => ?_]
    · congr 1
      refine Finset.sum_congr rfl fun h _ => ?_
      rw [integral_finset_sum _ fun n hn' => ?_]
      · refine Finset.sum_congr rfl fun n hn' => ?_
        rw [integral_const_mul, integral_finset_sum _ fun j _ => ?_]
        · congr 1
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [integral_const_mul]
        · exact (hint h n hn' j).const_mul _
      · refine (integrable_finset_sum _ fun j _ => ?_).const_mul _
        exact (hint h n hn' j).const_mul _
    · refine integrable_finset_sum _ fun n hn' => (integrable_finset_sum _ fun j _ => ?_).const_mul _
      exact (hint h n hn' j).const_mul _
  rw [rhs]
  simp only [Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun n hn' => ?_
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun h _ => ?_
  ring

end DirichletWeylBound.POS.Unit.Xi
