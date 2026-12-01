module

public import LeanEval.DirichletWeyl.WeylBoundDraft.PositiveSmoothL2Density
public import LeanEval.DirichletWeyl.WeylBoundDraft.AllCuspFrequencyIsometry

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.AllCuspPositiveL2Data
open Classical Complex MeasureTheory Filter Topology AllCuspLogPackets AllCuspCompactFrequency
open scoped ContDiff
variable {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)

/-- The original finite cusp family of genuine positive-half-line Lebesgue L2 classes. -/
abbrev H := PiLp 2 (fun _ : SingularCusp χ=>PositiveHalfLineL2.space)

/-- Forget only the proved support condition, retaining the actual L2 classes and cusp indices. -/
def forget : H χ→ₗᵢ[ℂ] AllCuspFrequencyIsometry.H χ where
  toFun F := WithLp.toLp 2 (fun i=>(F i).val)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' F := by
    change ‖WithLp.toLp 2 (fun i=>(F i).val)‖=‖F‖
    have hs : ‖WithLp.toLp 2 (fun i=>(F i).val)‖^2=‖F‖^2 := by
      rw [PiLp.norm_sq_eq_of_L2,PiLp.norm_sq_eq_of_L2]
      rfl
    nlinarith [norm_nonneg (WithLp.toLp 2 (fun i=>(F i).val)),norm_nonneg F]

lemma forget_apply (F : H χ) (i : SingularCusp χ) : forget χ F i=(F i).val := rfl

def data : (SingularCusp χ→positiveSpace)→ₗ[ℂ] H χ where
  toFun g := WithLp.toLp 2 (fun i=>PositiveSmoothL2Density.data (g i))
  map_add' g h := by apply (WithLp.ofLp_injective 2); funext i; exact map_add PositiveSmoothL2Density.data _ _
  map_smul' c g := by apply (WithLp.ofLp_injective 2); funext i; exact map_smul PositiveSmoothL2Density.data c _

lemma forget_data (g : SingularCusp χ→positiveSpace) :
    forget χ (data χ g)=AllCuspFrequencyIsometry.data χ g := rfl

/-- Actual coordinatewise compact smooth positive approximants, with the original cusp labels. -/
def approx (F : H χ) (n : ℕ) : SingularCusp χ→positiveSpace :=
  fun i=>PositiveSmoothL2Density.approx (F i) n

lemma approx_dist (F : H χ) (n : ℕ) (i : SingularCusp χ) :
    dist (PositiveSmoothL2Density.data (approx χ F n i)) (F i)<1/((n:ℝ)+1) :=
  PositiveSmoothL2Density.approx_dist (F i) n

lemma approx_smooth (F : H χ) (n : ℕ) (i : SingularCusp χ) :
    ContDiff ℝ ∞ (approx χ F n i).val.val := PositiveSmoothL2Density.approx_smooth (F i) n

lemma approx_compact (F : H χ) (n : ℕ) (i : SingularCusp χ) :
    HasCompactSupport (approx χ F n i).val.val := PositiveSmoothL2Density.approx_compact (F i) n

lemma approx_positive (F : H χ) (n : ℕ) (i : SingularCusp χ) (t : ℝ) (ht : t≤0) :
    (approx χ F n i).val.val t=0 := PositiveSmoothL2Density.approx_positive (F i) n t ht

lemma tendsto_data_approx (F : H χ) : Tendsto (fun n=>data χ (approx χ F n)) atTop (𝓝 F) := by
  have h : Tendsto (fun n i=>PositiveSmoothL2Density.data (approx χ F n i)) atTop (𝓝 F.ofLp) :=
    tendsto_pi_nhds.mpr (fun i=>PositiveSmoothL2Density.tendsto_approx (F i))
  exact (PiLp.continuous_toLp 2 (fun _ : SingularCusp χ=>PositiveHalfLineL2.space)).continuousAt.tendsto.comp h

lemma denseRange_data : DenseRange (data χ) := by
  intro F
  apply isClosed_closure.mem_of_tendsto (tendsto_data_approx χ F)
  exact Filter.Eventually.of_forall (fun n=>subset_closure (Set.mem_range_self (approx χ F n)))

end DirichletWeylBound.AllCuspPositiveL2Data
