module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AllCuspSchwartzPrimitiveWave
public import LeanEval.DirichletWeyl.WeylBoundDraft.AllCuspQuadraticSchwartzSynthesis
public import LeanEval.DirichletWeyl.WeylBoundDraft.AllCuspQuadraticConstantPairing

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.AllCuspQuadraticPrimitiveWave
open Classical Complex MeasureTheory Filter Topology AllCuspLogPackets
variable {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)

def moment (g : ℝ→ℂ) : ℂ := ∫r : ℝ,g r*(Real.exp (-r/2):ℂ)

lemma compact_moment (g : ℝ→ℂ) : CompactRealLaplace.transform g (1/2)=moment g := by
  unfold CompactRealLaplace.transform moment
  apply integral_congr_ae
  filter_upwards [] with r
  rw [Complex.ofReal_exp]
  congr 2
  push_cast
  ring

lemma tendsto_moment (g : SchwartzMap ℝ ℂ)
    (hg : Integrable (fun r : ℝ=>g r*(Real.exp (-r/2):ℂ))) :
    Tendsto (fun n : ℕ=>moment (SchwartzCompactCutoff.approx g n).val) atTop (𝓝 (moment g)) := by
  apply tendsto_integral_of_dominated_convergence (fun r : ℝ=>‖g r*(Real.exp (-r/2):ℂ)‖)
  · intro n
    exact ((SchwartzCompactCutoff.approx g n).val.continuous.mul (by fun_prop)).aestronglyMeasurable
  · exact hg.norm
  · intro n
    filter_upwards [] with r
    rw [SchwartzCompactCutoff.approx_apply,mul_assoc,norm_mul]
    exact (mul_le_mul_of_nonneg_right (ShortSmallCutoff.norm_le_one _) (norm_nonneg _)).trans_eq (one_mul _)
  · filter_upwards [] with r
    apply tendsto_const_nhds.congr'
    filter_upwards [SchwartzCompactCutoff.eventually_approx g r] with n hn
    rw [hn.self_of_nhds]

lemma approximant_eq (hχ : χ^2=1) (g : SingularCusp χ→SchwartzMap ℝ ℂ) (n : ℕ) :
    AllCuspQuadraticSchwartzSynthesis.approximant χ g n=
      AllCuspSchwartzSynthesis.approximant χ g n-
        ((∑j : SingularCusp χ,moment (SchwartzCompactCutoff.approx (g j) n).val)/
          (QuadraticConstantVector.covolume q:ℂ)) • QuadraticConstantVector.oneVector q := by
  change AllCuspConstantSubtractedGram.synthesis χ (AllCuspSchwartzSynthesis.tests χ g n)=_
  rw [AllCuspConstantSubtractedGram.synthesis,QuadraticConstantProjection.projection,
    NormalizedConstantProjection.projection_apply,AllCuspQuadraticConstantPairing.inner_synthesis χ hχ]
  simp only [compact_moment]
  rfl

lemma approximant_ae (hχ : χ^2=1) (g : SingularCusp χ→SchwartzMap ℝ ℂ) (n : ℕ) :
    (AllCuspQuadraticSchwartzSynthesis.approximant χ g n : UpperHalfPlane→ℂ)
      =ᵐ[volume.restrict (HyperbolicQuotient.gamma0Domain q)] fun z=>
        (∑j : SingularCusp χ,AllCuspSchwartzPrimitiveWave.value χ j (SchwartzCompactCutoff.approx (g j) n).val z)-
          (∑j : SingularCusp χ,moment (SchwartzCompactCutoff.approx (g j) n).val)/
            (QuadraticConstantVector.covolume q:ℂ) := by
  rw [approximant_eq χ hχ]
  have hs := Lp.coeFn_sub (AllCuspSchwartzSynthesis.approximant χ g n)
    (((∑j : SingularCusp χ,moment (SchwartzCompactCutoff.approx (g j) n).val)/
      (QuadraticConstantVector.covolume q:ℂ)) • QuadraticConstantVector.oneVector q)
  have hm := Lp.coeFn_smul ((∑j : SingularCusp χ,moment (SchwartzCompactCutoff.approx (g j) n).val)/
      (QuadraticConstantVector.covolume q:ℂ)) (QuadraticConstantVector.oneVector q)
  filter_upwards [hs,hm,AllCuspSchwartzPrimitiveWave.approximant_ae χ g n,
    QuadraticConstantVector.oneVector_ae q] with z hz hmz hgz h1
  simpa only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,hgz,hmz,h1,mul_one] using hz

/-- The actual constant-subtracted quadratic L2 wave agrees with its literal primitive series and true constant moment. -/
lemma wave_ae (hχ : χ^2=1) (g : SingularCusp χ→SchwartzMap ℝ ℂ)
    (hs : ∀(j : SingularCusp χ)(z : UpperHalfPlane),Summable (fun n : BinaryLatticeGCD.Primitive=>
      ‖AllCuspSchwartzPrimitiveWave.term χ j (g j) z n‖))
    (hg : ∀j : SingularCusp χ,Integrable (fun r : ℝ=>g j r*(Real.exp (-r/2):ℂ))) :
    (AllCuspQuadraticSchwartzSynthesis.wave χ g : UpperHalfPlane→ℂ)
      =ᵐ[volume.restrict (HyperbolicQuotient.gamma0Domain q)] fun z=>
        (∑j : SingularCusp χ,AllCuspSchwartzPrimitiveWave.value χ j (g j) z)-
          (∑j : SingularCusp χ,moment (g j))/(QuadraticConstantVector.covolume q:ℂ) := by
  apply L2BoundaryIdentification.ae_eq _ _ _ _
    (AllCuspQuadraticSchwartzSynthesis.tendsto_wave χ hχ g) (approximant_ae χ hχ g)
  intro z
  exact (tendsto_finsetSum _ (fun j hj=>AllCuspSchwartzPrimitiveWave.tendsto_value_approx χ j (g j) z (hs j z))).sub
    ((tendsto_finsetSum _ (fun j hj=>tendsto_moment (g j) (hg j))).div_const _)

end DirichletWeylBound.AllCuspQuadraticPrimitiveWave
