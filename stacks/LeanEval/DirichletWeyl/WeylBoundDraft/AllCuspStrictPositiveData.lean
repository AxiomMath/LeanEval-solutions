module

public import LeanEval.DirichletWeyl.WeylBoundDraft.StrictPositiveSmoothL2
public import LeanEval.DirichletWeyl.WeylBoundDraft.AllCuspScatteredCompact

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.AllCuspStrictPositiveData
open Classical Complex MeasureTheory Filter Topology AllCuspLogPackets AllCuspCompactFrequency
open StrictPositiveSmoothL2 AllCuspColumnFunctionalEquation
variable {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)

def positive (g : SingularCusp χ→StrictPositiveSmoothL2.space) : SingularCusp χ→positiveSpace :=
  fun i=>StrictPositiveSmoothL2.positive (g i)

def data (g : SingularCusp χ→StrictPositiveSmoothL2.space) : AllCuspPositiveL2Data.H χ :=
  AllCuspPositiveL2Data.data χ (positive χ g)

lemma data_apply (g : SingularCusp χ→StrictPositiveSmoothL2.space) (i : SingularCusp χ) :
    data χ g i=StrictPositiveSmoothL2.data (g i) := rfl

def approx (F : AllCuspPositiveL2Data.H χ) (n : ℕ) : SingularCusp χ→StrictPositiveSmoothL2.space :=
  fun i=>StrictPositiveSmoothL2.approx (F i) n

lemma tendsto_data_approx (F : AllCuspPositiveL2Data.H χ) :
    Tendsto (fun n=>data χ (approx χ F n)) atTop (𝓝 F) := by
  have h : Tendsto (fun n i=>StrictPositiveSmoothL2.data (approx χ F n i)) atTop (𝓝 F.ofLp) :=
    tendsto_pi_nhds.mpr (fun i=>StrictPositiveSmoothL2.tendsto_approx (F i))
  exact (PiLp.continuous_toLp 2 (fun _ : SingularCusp χ=>PositiveHalfLineL2.space)).continuousAt.tendsto.comp h

lemma denseRange_data : DenseRange (data χ) := by
  intro F
  apply isClosed_closure.mem_of_tendsto (tendsto_data_approx χ F)
  exact Filter.Eventually.of_forall (fun n=>subset_closure (Set.mem_range_self (approx χ F n)))

/-- The literal reflected scattering entry preserves strict separation of compact support from zero. -/
def entryAmplitude (i j : SingularCusp χ) (g : StrictPositiveSmoothL2.space) : StrictPositiveSmoothL2.space :=
  ⟨(AllCuspScatteredCompact.entryAmplitude χ i j (StrictPositiveSmoothL2.positive g)).val,
    tsupport_mul_subset_right.trans g.property⟩

def scattered (g : SingularCusp χ→StrictPositiveSmoothL2.space) (i : SingularCusp χ) :
    StrictPositiveSmoothL2.space := ∑ j : SingularCusp χ,entryAmplitude χ i j (g j)

lemma positive_scattered (g : SingularCusp χ→StrictPositiveSmoothL2.space) :
    positive χ (scattered χ g)=AllCuspScatteredCompact.scattered χ (positive χ g) := by
  funext i
  change StrictPositiveSmoothL2.positiveLinear (∑ j,entryAmplitude χ i j (g j))=_
  rw [map_sum]
  rfl

lemma scattered_apply (g : SingularCusp χ→StrictPositiveSmoothL2.space) (i : SingularCusp χ) (t : ℝ) :
    (scattered χ g i).val.val t=∑ j : SingularCusp χ,AllCuspBoundaryMatrix.matrix χ (-t) i j*(g j).val.val t := by
  have h := congrArg (fun a : SingularCusp χ→positiveSpace=>(a i).val.val t) (positive_scattered χ g)
  exact h.trans (AllCuspScatteredCompact.scattered_apply χ (positive χ g) i t)

lemma operator_data (hχ : χ^2≠1) (g : SingularCusp χ→StrictPositiveSmoothL2.space) :
    AllCuspScatteringContraction.operator χ hχ (data χ g)=data χ (scattered χ g) := by
  rw [data,data,positive_scattered,AllCuspScatteredCompact.operator_data]

/-- The exact finite linear combination of original negative-frequency columns becomes the genuine
scattered positive-frequency combination. At zero both strict amplitudes vanish. -/
lemma column_combination (g : SingularCusp χ→StrictPositiveSmoothL2.space)
    (z : UpperHalfPlane) (t : ℝ) :
    (∑ j : SingularCusp χ,(g j).val.val t*AllCuspNormalizedContinuation.column χ j z (point (-t)))=
      ∑ i : SingularCusp χ,(scattered χ g i).val.val t*AllCuspNormalizedContinuation.column χ i z (point t) := by
  by_cases ht : t=0
  · subst t
    have hg (j : SingularCusp χ) : (g j).val.val 0=0 := (StrictPositiveSmoothL2.positive (g j)).property 0 le_rfl
    simp only [hg,scattered_apply,mul_zero,Finset.sum_const_zero,zero_mul]
  · simp_rw [column_functional_equation χ _ z (neg_ne_zero.mpr ht),neg_neg,Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    rw [scattered_apply,Finset.sum_mul]
    exact Finset.sum_congr rfl (fun j _=>by ring)

/-- Exact equality of the actual Bochner-integral column combinations; this is an integral identity,
not yet an identification with original quotient-L2 wave synthesis. -/
lemma integral_column_combination (g : SingularCusp χ→StrictPositiveSmoothL2.space) (z : UpperHalfPlane) :
    (∫ t : ℝ,∑ j : SingularCusp χ,(g j).val.val t*AllCuspNormalizedContinuation.column χ j z (point (-t)))=
      ∫ t : ℝ,∑ i : SingularCusp χ,(scattered χ g i).val.val t*AllCuspNormalizedContinuation.column χ i z (point t) := by
  apply integral_congr_ae
  exact Filter.Eventually.of_forall (column_combination χ g z)

end DirichletWeylBound.AllCuspStrictPositiveData
