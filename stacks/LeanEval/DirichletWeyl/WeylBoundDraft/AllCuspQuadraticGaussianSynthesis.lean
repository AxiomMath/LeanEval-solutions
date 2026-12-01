module

public import LeanEval.DirichletWeyl.WeylBoundDraft.CompactGaussianConstantMoment
public import LeanEval.DirichletWeyl.WeylBoundDraft.AllCuspQuadraticPrimitiveWave
public import LeanEval.DirichletWeyl.WeylBoundDraft.AllCuspQuadraticGaussianContour
public import LeanEval.DirichletWeyl.WeylBoundDraft.AllCuspGaussianColumnSynthesis

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.AllCuspQuadraticGaussianSynthesis
open Classical Complex MeasureTheory AllCuspLogPackets
variable {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)

lemma integrable_moment {ε : ℝ} (hε : 0<ε) (g : SchwartzMap ℝ ℂ) :
    Integrable (fun r : ℝ=>SchwartzGaussianMultiplier.smooth ε hε g r*(Real.exp (-r/2):ℂ)) := by
  have hg := GaussianExponentialBound.integrable_weight hε (1/2) 0
  apply (hg.const_mul (SchwartzMap.seminorm ℂ 0 0 g)).mono'
    (((SchwartzGaussianMultiplier.smooth ε hε g).continuous.mul (by fun_prop)).aestronglyMeasurable)
  filter_upwards [] with r
  simp only [Pi.mul_apply]
  rw [SchwartzGaussianMultiplier.smooth_apply,norm_mul,norm_mul]
  simp only [Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _),pow_zero,one_mul]
  calc
    _ ≤ Real.exp (-ε*r^2)*(SchwartzMap.seminorm ℂ 0 0 g)*Real.exp (-r/2) := by
      gcongr
      exact g.norm_le_seminorm ℂ r
    _ ≤ _ := by
      rw [mul_comm (Real.exp (-ε*r^2)),mul_assoc,mul_comm (Real.exp (-ε*r^2))]
      gcongr
      linarith [neg_le_abs r]

/-- The genuine shifted critical column is the physical Gaussian primitive wave minus its actual constant projection. -/
lemma critical_column {ε : ℝ} (hε : 0<ε) (hχ : χ^2=1) (a : CompactSmoothL2Tests.space)
    (j : SingularCusp χ) (z : UpperHalfPlane) :
    (2*Real.pi:ℂ)⁻¹*(∫t : ℝ,CompactGaussianMellin.value ε a ((1/2:ℂ)+(t:ℂ)*Complex.I)*
      AllCuspExtendedColumn.column χ j z ((1/2:ℂ)+(t:ℂ)*Complex.I))=
      AllCuspSchwartzPrimitiveWave.value χ j
        (SchwartzGaussianMultiplier.smooth ε hε (AllCuspCompactFrequency.seed a)) z-
          CompactGaussianMellin.value ε a 1/(QuadraticConstantVector.covolume q:ℂ) := by
  have hshift := AllCuspQuadraticGaussianContour.shift χ hχ hε a j z
  have he (t : ℝ) : ((3/2:ℂ)+(t:ℂ)*Complex.I)≠1/2 := by
    intro h
    have hr := congrArg Complex.re h
    norm_num at hr
  have habs : (2*Real.pi:ℂ)⁻¹*(∫t : ℝ,AllCuspGaussianColumnContour.kernel χ ε a j z
      ((3/2:ℂ)+(t:ℂ)*Complex.I))=AllCuspSchwartzPrimitiveWave.value χ j
        (SchwartzGaussianMultiplier.smooth ε hε (AllCuspCompactFrequency.seed a)) z := by
    simp_rw [AllCuspGaussianColumnContour.kernel,AllCuspExtendedColumn.column_eq χ j z (he _)]
    convert AllCuspGaussianColumnSynthesis.integral_column χ hε a j z (by norm_num : (1:ℝ)<3/2) using 1; norm_num
  have H := congrArg (fun w : ℂ=>(2*Real.pi:ℂ)⁻¹*w) hshift
  rw [mul_sub,←mul_assoc,inv_mul_cancel₀ (by exact_mod_cast (show (2*Real.pi:ℝ)≠0 by positivity)),one_mul,habs] at H
  change _ - ((2*Real.pi:ℂ)⁻¹*(∫t : ℝ,CompactGaussianMellin.value ε a ((1/2:ℂ)+(t:ℂ)*Complex.I)*
    AllCuspExtendedColumn.column χ j z ((1/2:ℂ)+(t:ℂ)*Complex.I)))=_ at H
  linear_combination -H

/-- Literal quadratic Gaussian L2 synthesis represented by the actual full-cusp continued columns. -/
lemma wave_ae {ε : ℝ} (hε : 0<ε) (hχ : χ^2=1)
    (a : SingularCusp χ→CompactSmoothL2Tests.space) :
    (AllCuspQuadraticSchwartzSynthesis.wave χ (fun j=>SchwartzGaussianMultiplier.smooth ε hε
      (AllCuspCompactFrequency.seed (a j))) : UpperHalfPlane→ℂ)
      =ᵐ[volume.restrict (HyperbolicQuotient.gamma0Domain q)] fun z=>
        ∑j : SingularCusp χ,(2*Real.pi:ℂ)⁻¹*(∫t : ℝ,
          CompactGaussianMellin.value ε (a j) ((1/2:ℂ)+(t:ℂ)*Complex.I)*
            AllCuspExtendedColumn.column χ j z ((1/2:ℂ)+(t:ℂ)*Complex.I)) := by
  have H := AllCuspQuadraticPrimitiveWave.wave_ae χ hχ
    (fun j=>SchwartzGaussianMultiplier.smooth ε hε (AllCuspCompactFrequency.seed (a j)))
    (fun j z=>AllCuspGaussianPhysicalWave.summable_term χ j ε hε _ z)
    (fun j=>integrable_moment hε _)
  apply H.trans
  filter_upwards [] with z
  simp only [AllCuspQuadraticPrimitiveWave.moment,CompactGaussianConstantMoment.integral_smooth hε,
    critical_column χ hε hχ,Finset.sum_sub_distrib,Finset.sum_div]

end DirichletWeylBound.AllCuspQuadraticGaussianSynthesis
