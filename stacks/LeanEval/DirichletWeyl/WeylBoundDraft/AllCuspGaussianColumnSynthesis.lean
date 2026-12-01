module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AllCuspColumnPrimitiveExponential
public import LeanEval.DirichletWeyl.WeylBoundDraft.CompactGaussianInversion
public import LeanEval.DirichletWeyl.WeylBoundDraft.AllCuspGaussianColumnContour
public import LeanEval.DirichletWeyl.WeylBoundDraft.AllCuspGaussianPhysicalWave

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.AllCuspGaussianColumnSynthesis
open Classical Complex MeasureTheory AllCuspLogPackets AllCuspCellCode
open AllCuspColumnPrimitiveExponential
variable {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)

lemma integrable_value {ε : ℝ} (hε : 0<ε) (a : CompactSmoothL2Tests.space) (σ : ℝ) :
    Integrable (fun t : ℝ=>CompactGaussianMellin.value ε a ((σ:ℂ)+(t:ℂ)*Complex.I)) := by
  obtain ⟨C,hC,hc⟩ := CompactGaussianMellin.strip_bound hε a (abs_nonneg (σ-1/2))
  have hg : Integrable (fun t : ℝ=>Real.exp (-t^2/(8*ε))) := by
    convert integrable_exp_neg_mul_sq (by positivity : 0<1/(8*ε)) using 1
    ext t
    congr 1
    ring
  apply (hg.const_mul C).mono'
    (((CompactGaussianMellin.analytic_value ε a).continuous.comp (by fun_prop)).aestronglyMeasurable)
  filter_upwards [] with t
  simpa using hc ((σ:ℂ)+(t:ℂ)*Complex.I) (by simp)

lemma integrable_term {ε : ℝ} (hε : 0<ε) (a : CompactSmoothL2Tests.space)
    (j : SingularCusp χ) (z : UpperHalfPlane) (σ : ℝ) (n : BinaryLatticeGCD.Primitive) :
    Integrable (fun t : ℝ=>CompactGaussianMellin.value ε a ((σ:ℂ)+(t:ℂ)*Complex.I)*
      term χ j z ((σ:ℂ)+(t:ℂ)*Complex.I) n) := by
  have hc : Continuous (fun t : ℝ=>CompactGaussianMellin.value ε a ((σ:ℂ)+(t:ℂ)*Complex.I)*
      term χ j z ((σ:ℂ)+(t:ℂ)*Complex.I) n) := by
    apply ((CompactGaussianMellin.analytic_value ε a).continuous.comp (by fun_prop)).mul
    unfold term
    fun_prop
  apply ((integrable_value hε a σ).norm.mul_const ‖term χ j z (σ:ℂ) n‖).mono' hc.aestronglyMeasurable
  filter_upwards [] with t
  rw [norm_mul,norm_term]

lemma summable_integral_norm {ε : ℝ} (hε : 0<ε) (a : CompactSmoothL2Tests.space)
    (j : SingularCusp χ) (z : UpperHalfPlane) {σ : ℝ} (hσ : 1<σ) :
    Summable (fun n : BinaryLatticeGCD.Primitive=>∫t : ℝ,
      ‖CompactGaussianMellin.value ε a ((σ:ℂ)+(t:ℂ)*Complex.I)*
        term χ j z ((σ:ℂ)+(t:ℂ)*Complex.I) n‖) := by
  simp only [norm_mul,norm_term,integral_mul_const]
  exact (summable_norm χ j z (s:=(σ:ℂ)) hσ).mul_left _

lemma integral_term {ε : ℝ} (hε : 0<ε) (a : CompactSmoothL2Tests.space)
    (j : SingularCusp χ) (z : UpperHalfPlane) (σ : ℝ) (n : BinaryLatticeGCD.Primitive) :
    (2*Real.pi:ℂ)⁻¹*(∫t : ℝ,CompactGaussianMellin.value ε a ((σ:ℂ)+(t:ℂ)*Complex.I)*
      term χ j z ((σ:ℂ)+(t:ℂ)*Complex.I) n)=
      AllCuspSchwartzPrimitiveWave.term χ j
        (SchwartzGaussianMultiplier.smooth ε hε (AllCuspCompactFrequency.seed a)) z n := by
  unfold term
  simp_rw [mul_left_comm (CompactGaussianMellin.value ε a _)]
  rw [integral_const_mul,mul_left_comm,CompactGaussianInversion.normalized_integral hε]
  simp only [coefficient,AllCuspSchwartzPrimitiveWave.term,mul_assoc]

/-- Genuine vertical synthesis on the absolute-convergence half-plane, from norm-summable
primitive terms and the exact compact Gaussian inversion formula. -/
lemma integral_column {ε : ℝ} (hε : 0<ε) (a : CompactSmoothL2Tests.space)
    (j : SingularCusp χ) (z : UpperHalfPlane) {σ : ℝ} (hσ : 1<σ) :
    (2*Real.pi:ℂ)⁻¹*(∫t : ℝ,CompactGaussianMellin.value ε a ((σ:ℂ)+(t:ℂ)*Complex.I)*
      AllCuspNormalizedContinuation.column χ j z ((σ:ℂ)+(t:ℂ)*Complex.I))=
      AllCuspSchwartzPrimitiveWave.value χ j
        (SchwartzGaussianMultiplier.smooth ε hε (AllCuspCompactFrequency.seed a)) z := by
  have hs (t : ℝ) : 1<((σ:ℂ)+(t:ℂ)*Complex.I).re := by simpa using hσ
  simp_rw [AllCuspColumnPrimitiveExponential.column_eq χ j z (hs _)]
  have hr (t : ℝ) : CompactGaussianMellin.value ε a ((σ:ℂ)+(t:ℂ)*Complex.I)*
      ((width χ j:ℂ)/(2*(q:ℂ))*∑'n : BinaryLatticeGCD.Primitive,term χ j z ((σ:ℂ)+(t:ℂ)*Complex.I) n)=
      (width χ j:ℂ)/(2*(q:ℂ))*∑'n : BinaryLatticeGCD.Primitive,
        CompactGaussianMellin.value ε a ((σ:ℂ)+(t:ℂ)*Complex.I)*term χ j z ((σ:ℂ)+(t:ℂ)*Complex.I) n := by
    rw [tsum_mul_left]
    ring
  simp_rw [hr]
  rw [integral_const_mul]
  rw [←(hasSum_integral_of_summable_integral_norm (integrable_term χ hε a j z σ)
    (summable_integral_norm χ hε a j z hσ)).tsum_eq]
  rw [mul_left_comm,←tsum_mul_left]
  simp only [integral_term χ hε]
  rfl

/-- The actual shifted column integral equals the literal Gaussian primitive wave on the
critical line; the contour crosses only genuinely removed singularities. -/
lemma critical_column {ε : ℝ} (hε : 0<ε) (hχ : χ^2≠1) (a : CompactSmoothL2Tests.space)
    (j : SingularCusp χ) (z : UpperHalfPlane) :
    (2*Real.pi:ℂ)⁻¹*(∫t : ℝ,CompactGaussianMellin.value ε a ((1/2:ℂ)+(t:ℂ)*Complex.I)*
      AllCuspExtendedColumn.column χ j z ((1/2:ℂ)+(t:ℂ)*Complex.I))=
      AllCuspSchwartzPrimitiveWave.value χ j
        (SchwartzGaussianMultiplier.smooth ε hε (AllCuspCompactFrequency.seed a)) z := by
  have hshift := AllCuspGaussianColumnContour.shift χ hχ hε a j z
  norm_num [VerticalContour.verticalIntegral,AllCuspGaussianColumnContour.kernel] at hshift
  rw [←hshift]
  have he (t : ℝ) : ((3/2:ℂ)+(t:ℂ)*Complex.I)≠1/2 := by
    intro h
    have hr := congrArg Complex.re h
    norm_num at hr
  simp_rw [AllCuspExtendedColumn.column_eq χ j z (he _)]
  convert integral_column χ hε a j z (by norm_num : (1:ℝ)<3/2) using 1 <;> norm_num

/-- Original quotient-L2 Gaussian wave identified with the actual continued columns a.e. -/
lemma wave_ae {ε : ℝ} (hε : 0<ε) (hχ : χ^2≠1)
    (a : SingularCusp χ→CompactSmoothL2Tests.space) :
    (AllCuspSchwartzSynthesis.wave χ (fun j=>SchwartzGaussianMultiplier.smooth ε hε
      (AllCuspCompactFrequency.seed (a j))) : UpperHalfPlane→ℂ)
      =ᵐ[volume.restrict (HyperbolicQuotient.gamma0Domain q)]
        fun z=>∑ j : SingularCusp χ,(2*Real.pi:ℂ)⁻¹*(∫t : ℝ,
          CompactGaussianMellin.value ε (a j) ((1/2:ℂ)+(t:ℂ)*Complex.I)*
            AllCuspExtendedColumn.column χ j z ((1/2:ℂ)+(t:ℂ)*Complex.I)) := by
  exact (AllCuspGaussianPhysicalWave.wave_ae χ hχ ε hε (fun j=>AllCuspCompactFrequency.seed (a j))).trans
    (Filter.Eventually.of_forall (fun z=>Finset.sum_congr rfl
      (fun j _=>(critical_column χ hε hχ (a j) j z).symm)))

end DirichletWeylBound.AllCuspGaussianColumnSynthesis
