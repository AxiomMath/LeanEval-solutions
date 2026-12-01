module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AllCuspStrictPositiveData

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.AllCuspCompactAdjoint
open Classical Complex MeasureTheory AllCuspLogPackets AllCuspStrictPositiveData
open scoped ComplexConjugate ContDiff
variable {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)

/-- The literal unreflected matrix entry acting on genuine strict compact amplitudes. -/
def entry (i j : SingularCusp χ) (g : StrictPositiveSmoothL2.space) : StrictPositiveSmoothL2.space :=
  ⟨⟨fun t=>AllCuspBoundaryMatrix.matrix χ t i j*g.val.val t,
    (AllCuspScatteredCompact.smooth_matrix χ i j).mul (CompactSmoothL2Tests.smooth g.val),
    (CompactSmoothL2Tests.compact g.val).mul_left⟩,tsupport_mul_subset_right.trans g.property⟩

def backscattered (g : SingularCusp χ→StrictPositiveSmoothL2.space) (i : SingularCusp χ) :
    StrictPositiveSmoothL2.space := ∑ j : SingularCusp χ,entry χ i j (g j)

lemma backscattered_apply (g : SingularCusp χ→StrictPositiveSmoothL2.space) (i : SingularCusp χ) (t : ℝ) :
    (backscattered χ g i).val.val t=∑ j : SingularCusp χ,AllCuspBoundaryMatrix.matrix χ t i j*(g j).val.val t := by
  simp only [backscattered,Submodule.coe_sum,Finset.sum_apply,entry]

lemma entry_adjoint (i j : SingularCusp χ) (t : ℝ) :
    AllCuspBoundaryMatrix.matrix χ t i j=conj (AllCuspBoundaryMatrix.matrix χ (-t) j i) := by
  have h := congrArg (fun M=>M i j) (AllCuspBoundaryMatrix.matrix_adjoint χ (-t))
  change conj (AllCuspBoundaryMatrix.matrix χ (-t) j i)=AllCuspBoundaryMatrix.matrix χ (-(-t)) i j at h
  simpa only [neg_neg] using h.symm

lemma integrable_pair (g h : StrictPositiveSmoothL2.space) :
    Integrable (fun t : ℝ=>h.val.val t*conj (g.val.val t)) := by
  have hg := (CompactSmoothL2Tests.smooth g.val).continuous
  have hh := (CompactSmoothL2Tests.smooth h.val).continuous
  exact (hh.mul (Complex.continuous_conj.comp hg)).integrable_of_hasCompactSupport (CompactSmoothL2Tests.compact h.val).mul_right

lemma inner_data (g h : SingularCusp χ→StrictPositiveSmoothL2.space) :
    inner ℂ (data χ g) (data χ h)=∫ t : ℝ,∑ i : SingularCusp χ,(h i).val.val t*conj ((g i).val.val t) := by
  rw [PiLp.inner_apply,integral_finsetSum _ (fun i _=>integrable_pair (g i) (h i))]
  apply Finset.sum_congr rfl
  intro i _
  change inner ℂ (StrictPositiveSmoothL2.data (g i)).val (StrictPositiveSmoothL2.data (h i)).val=_
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [StrictPositiveSmoothL2.data_ae (g i),StrictPositiveSmoothL2.data_ae (h i)] with t hg hh
  rw [hg,hh,RCLike.inner_apply]

/-- Genuine finite-cusp L2 adjoint pairing of literal S(-t) and S(t) on compact amplitudes. -/
lemma adjoint_pairing (g h : SingularCusp χ→StrictPositiveSmoothL2.space) :
    inner ℂ (data χ g) (data χ (backscattered χ h))=
      inner ℂ (data χ (scattered χ g)) (data χ h) := by
  rw [inner_data,inner_data]
  apply integral_congr_ae
  filter_upwards [] with t
  simp only [backscattered_apply,scattered_apply,map_sum,map_mul,Finset.sum_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [entry_adjoint]
  ring

lemma data_injective : Function.Injective (data χ) := by
  intro g h he
  funext i
  apply Subtype.ext
  apply AllCuspFrequencyIsometry.toLp_injective
  exact congrArg (fun F : AllCuspPositiveL2Data.H χ=>(F i).val) he

lemma operator_inner_of_norm_preserving (hχ : χ^2≠1)
    (hn : ∀ F : AllCuspPositiveL2Data.H χ,‖AllCuspScatteringContraction.operator χ hχ F‖=‖F‖)
    (F G : AllCuspPositiveL2Data.H χ) :
    inner ℂ (AllCuspScatteringContraction.operator χ hχ F) (AllCuspScatteringContraction.operator χ hχ G)=inner ℂ F G := by
  exact (LinearMap.norm_map_iff_inner_map_map (𝕜:=ℂ)
    (E:=AllCuspPositiveL2Data.H χ) (E':=AllCuspPositiveL2Data.H χ)
    (AllCuspScatteringContraction.operator χ hχ).toLinearMap).mp hn F G

/-- Norm preservation of the original operator forces the actual compact adjoint composition
identity. The norm-preservation premise is the still-open wave synthesis obligation. -/
lemma backscattered_scattered_of_norm_preserving (hχ : χ^2≠1)
    (hn : ∀ F : AllCuspPositiveL2Data.H χ,‖AllCuspScatteringContraction.operator χ hχ F‖=‖F‖)
    (g : SingularCusp χ→StrictPositiveSmoothL2.space) : backscattered χ (scattered χ g)=g := by
  apply data_injective χ
  apply ext_inner_left ℂ
  intro F
  refine (denseRange_data χ).induction_on (p:=fun F=>inner ℂ F (data χ (backscattered χ (scattered χ g)))=inner ℂ F (data χ g)) F
    (isClosed_eq (by fun_prop) (by fun_prop)) ?_
  intro h
  rw [adjoint_pairing,←operator_data χ hχ,←operator_data χ hχ]
  exact operator_inner_of_norm_preserving χ hχ hn _ _

end DirichletWeylBound.AllCuspCompactAdjoint
