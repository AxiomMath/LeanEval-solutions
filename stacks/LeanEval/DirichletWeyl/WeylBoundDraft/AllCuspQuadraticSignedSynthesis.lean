module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AllCuspPositiveCompactReflection
public import LeanEval.DirichletWeyl.WeylBoundDraft.AllCuspQuadraticCompactColumnSynthesis
public import LeanEval.DirichletWeyl.WeylBoundDraft.AllCuspQuadraticRange
public import LeanEval.DirichletWeyl.WeylBoundDraft.AllCuspSignedCompactSynthesis

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.AllCuspQuadraticSignedSynthesis
open Classical Complex MeasureTheory Filter Topology AllCuspLogPackets
open AllCuspQuadraticRange SignedCompactWeightedL2
variable {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ^2=1)

lemma positive_wave_mem (g : SingularCusp χ→AllCuspCompactFrequency.positiveSpace) :
    AllCuspQuadraticSchwartzSynthesis.wave χ (fun i=>AllCuspCompactFrequency.seed (g i).val)∈range χ hχ := by
  refine ⟨(Real.sqrt (2*Real.pi):ℂ)⁻¹ • AllCuspPositiveL2Data.data χ g,?_⟩
  change AllCuspQuadraticPositiveIsometry.isometry χ hχ
    ((Real.sqrt (2*Real.pi):ℂ)⁻¹ • AllCuspPositiveL2Data.data χ g)=_
  rw [map_smul,AllCuspQuadraticPositiveIsometry.isometry_compact,smul_smul,inv_mul_cancel₀,one_smul]
  exact ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by positivity)).ne'

include hχ in
lemma reflected_wave (g : SingularCusp χ→AllCuspCompactFrequency.positiveSpace) :
    AllCuspQuadraticSchwartzSynthesis.wave χ (fun i=>AllCuspCompactFrequency.seed
      (CompactFrequencyReflection.reflect (g i).val))=
      AllCuspQuadraticSchwartzSynthesis.wave χ (fun i=>AllCuspCompactFrequency.seed
        (AllCuspScatteredCompact.scattered χ g i).val) := by
  apply Lp.ext
  filter_upwards [AllCuspQuadraticCompactColumnSynthesis.wave_ae χ hχ
    (fun i=>CompactFrequencyReflection.reflect (g i).val),
    AllCuspQuadraticCompactColumnSynthesis.wave_ae χ hχ
      (fun i=>(AllCuspScatteredCompact.scattered χ g i).val)] with z hn hp
  rw [hn,hp]
  exact AllCuspPositiveCompactReflection.sum_scattered χ g z

lemma negative_wave_mem (g : SingularCusp χ→SignedCompactWeightedL2.negative) :
    AllCuspQuadraticSchwartzSynthesis.wave χ (fun i=>AllCuspCompactFrequency.seed (g i).val)∈range χ hχ := by
  let a : SingularCusp χ→AllCuspCompactFrequency.positiveSpace := fun i=>
    ⟨CompactFrequencyReflection.reflect (g i).val,by
      intro t ht
      change (g i).val.val (-t)=0
      exact (g i).property (-t) (by linarith)⟩
  have he (i : SingularCusp χ) : CompactFrequencyReflection.reflect (a i).val=(g i).val := by
    ext t
    change (g i).val.val (-(-t))=(g i).val.val t
    rw [neg_neg]
  have H := reflected_wave χ hχ a
  simp_rw [he] at H
  rw [H]
  exact positive_wave_mem χ hχ _

/-- Every actual signed compact-frequency quadratic wave lies in the genuine positive range. -/
lemma signed_wave_mem (p : SingularCusp χ→Signed) :
    AllCuspQuadraticSchwartzSynthesis.wave χ (fun i=>AllCuspSignedCompactSynthesis.seed (p i))∈range χ hχ := by
  have he : (fun i=>AllCuspSignedCompactSynthesis.seed (p i))=
      (fun i=>AllCuspCompactFrequency.seed (p i).1.val)+
      (fun i=>AllCuspCompactFrequency.seed (p i).2.val) := by
    funext i
    exact AllCuspCompactFrequency.seed_add _ _
  rw [he,AllCuspQuadraticSchwartzExtension.wave_add χ hχ]
  apply (range χ hχ).add_mem
  · exact positive_wave_mem χ hχ (fun i=>⟨(p i).1.val,(p i).1.property⟩)
  · exact negative_wave_mem χ hχ (fun i=>(p i).2)

include hχ in
lemma tendsto_wave (g : SingularCusp χ→SchwartzMap ℝ ℂ) :
    Tendsto (fun n=>AllCuspQuadraticSchwartzSynthesis.wave χ
      (fun i=>AllCuspSignedCompactSynthesis.seed (AllCuspSignedCompactSynthesis.approx χ g n i))) atTop
      (𝓝 (AllCuspQuadraticSchwartzSynthesis.wave χ g)) :=
  AllCuspQuadraticGaussianConvergence.tendsto_wave_of_weighted χ hχ _ g
    (AllCuspSignedCompactSynthesis.tendsto_weighted χ g)

/-- Full actual quadratic Schwartz synthesis lies in the positive range by signed weighted approximation. -/
lemma schwartz_wave_mem (g : SingularCusp χ→SchwartzMap ℝ ℂ) :
    AllCuspQuadraticSchwartzSynthesis.wave χ g∈range χ hχ :=
  (closed_range χ hχ).mem_of_tendsto (tendsto_wave χ hχ g)
    (Filter.Eventually.of_forall (fun n=>signed_wave_mem χ hχ (AllCuspSignedCompactSynthesis.approx χ g n)))

end DirichletWeylBound.AllCuspQuadraticSignedSynthesis
