module

public import LeanEval.DirichletWeyl.WeylBoundDraft.SignedCompactWeightedL2
public import LeanEval.DirichletWeyl.WeylBoundDraft.AllCuspActualNegativeChannel
public import LeanEval.DirichletWeyl.WeylBoundDraft.AllCuspSchwartzResolvent

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.AllCuspSignedCompactSynthesis
open Classical Complex Set MeasureTheory Filter Topology AllCuspLogPackets
open AllCuspPositiveL2Projection SignedCompactWeightedL2
open scoped ComplexConjugate

lemma continuous_weight : Continuous SchwartzWeightedL2.weight := by
  unfold SchwartzWeightedL2.weight
  fun_prop

lemma weight_ne_zero (t : ℝ) : SchwartzWeightedL2.weight t≠0 := by
  unfold SchwartzWeightedL2.weight
  positivity

/-- The original inverse angular Fourier seed of an actual signed compact amplitude. -/
def seed (p : Signed) : SchwartzMap ℝ ℂ := AllCuspCompactFrequency.seed (amplitude p)

lemma value_seed (p : Signed) : SchwartzWeightedL2.value (seed p)=
    SignedCompactWeightedL2.data SchwartzWeightedL2.weight continuous_weight p := by
  apply Lp.ext
  filter_upwards [SchwartzWeightedL2.value_ae (seed p),
    SignedCompactWeightedL2.value_ae SchwartzWeightedL2.weight continuous_weight p] with t hs hp
  change (SchwartzWeightedL2.value (seed p)) t=(SignedCompactWeightedL2.value SchwartzWeightedL2.weight continuous_weight p) t
  rw [hs,hp,SchwartzWeightedL2.function,seed,AllCuspCompactFrequency.transform_seed]

variable {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ^2≠1)

lemma positive_wave_mem (a : SingularCusp χ→AllCuspCompactFrequency.positiveSpace) :
    AllCuspCompactFrequency.wave χ a∈range χ hχ := by
  refine ⟨(Real.sqrt (2*Real.pi):ℂ)⁻¹ • AllCuspPositiveL2Data.data χ a,?_⟩
  change AllCuspPositiveL2Isometry.isometry χ hχ ((Real.sqrt (2*Real.pi):ℂ)⁻¹ • AllCuspPositiveL2Data.data χ a)=_
  rw [map_smul,AllCuspPositiveL2Isometry.isometry_compact,smul_smul,inv_mul_cancel₀,one_smul]
  exact ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by positivity)).ne'

lemma negative_wave_mem (g : SingularCusp χ→SchwartzMap ℝ ℂ)
    (hg : ∀i,AllCuspNegativeSchwartz.Negative (g i)) :
    AllCuspSchwartzSynthesis.wave χ g∈range χ hχ := by
  have hz := AllCuspActualNegativeChannel.schwartz_residual χ hχ g hg
  change AllCuspSchwartzSynthesis.wave χ g-projection χ hχ (AllCuspSchwartzSynthesis.wave χ g)=0 at hz
  exact (projection_self_iff χ hχ _).mp (sub_eq_zero.mp hz).symm

/-- Every genuine signed compact-frequency wave lies in the original positive range. -/
lemma signed_wave_mem (p : SingularCusp χ→Signed) :
    AllCuspSchwartzSynthesis.wave χ (fun i=>seed (p i))∈range χ hχ := by
  have he : (fun i=>seed (p i))=
      (fun i=>AllCuspCompactFrequency.seed (p i).1.val)+
      (fun i=>AllCuspCompactFrequency.seed (p i).2.val) := by
    funext i
    exact AllCuspCompactFrequency.seed_add _ _
  rw [he,AllCuspSchwartzExtension.wave_add χ hχ]
  apply (range χ hχ).add_mem
  · exact positive_wave_mem χ hχ (fun i=>⟨(p i).1.val,(p i).1.property⟩)
  · apply negative_wave_mem χ hχ
    intro i t ht
    rw [AllCuspCompactFrequency.transform_seed]
    exact (p i).2.property t ht

/-- Signed compact data approximate each original weighted Schwartz Fourier class. -/
def approx (g : SingularCusp χ→SchwartzMap ℝ ℂ) (n : ℕ) : SingularCusp χ→Signed :=
  fun i=>SignedCompactWeightedL2.approx SchwartzWeightedL2.weight continuous_weight weight_ne_zero
    (SchwartzWeightedL2.value (g i)) n

lemma tendsto_weighted (g : SingularCusp χ→SchwartzMap ℝ ℂ) :
    Tendsto (fun n=>AllCuspSchwartzSynthesis.data χ (fun i=>seed (approx χ g n i))) atTop
      (𝓝 (AllCuspSchwartzSynthesis.data χ g)) := by
  apply tendsto_pi_nhds.mpr
  intro i
  simp only [AllCuspSchwartzSynthesis.data,value_seed,approx]
  exact SignedCompactWeightedL2.tendsto_approx SchwartzWeightedL2.weight continuous_weight
    weight_ne_zero (SchwartzWeightedL2.value (g i))

include hχ in
lemma tendsto_wave (g : SingularCusp χ→SchwartzMap ℝ ℂ) :
    Tendsto (fun n=>AllCuspSchwartzSynthesis.wave χ (fun i=>seed (approx χ g n i))) atTop
      (𝓝 (AllCuspSchwartzSynthesis.wave χ g)) :=
  AllCuspSchwartzResolvent.tendsto_wave_of_weighted χ hχ _ g (tendsto_weighted χ g)

/-- Full Schwartz synthesis belongs to the positive range by actual weighted approximation;
the negative-channel theorem alone would not prove this density statement. -/
lemma schwartz_wave_mem (g : SingularCusp χ→SchwartzMap ℝ ℂ) :
    AllCuspSchwartzSynthesis.wave χ g∈range χ hχ :=
  (closed_range χ hχ).mem_of_tendsto (tendsto_wave χ hχ g)
    (Filter.Eventually.of_forall (fun n=>signed_wave_mem χ hχ (approx χ g n)))

end DirichletWeylBound.AllCuspSignedCompactSynthesis
