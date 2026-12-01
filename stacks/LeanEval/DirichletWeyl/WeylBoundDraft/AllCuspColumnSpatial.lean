module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AllCuspColumnDomain
public import LeanEval.DirichletWeyl.WeylBoundDraft.BinaryEpsteinSpatial
public import LeanEval.DirichletWeyl.WeylBoundDraft.AllCuspNormalizedContinuation

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.AllCuspColumnSpatial
open Classical Complex UpperHalfPlane Set
open AllCuspLogPackets AllCuspColumnDomain AllCuspPrimitiveContinuation
open scoped ComplexConjugate
variable {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)

lemma analyticAt_row (i j : SingularCusp χ) (z : ℍ) {s : ℂ} (hs : regular q s) :
    AnalyticAt ℂ (row χ i j z) s := by
  have h0 : s≠0 := by
    intro he
    have hp := hs.1
    rw [he,zero_re] at hp
    exact (lt_irrefl _ hp)
  unfold row BinaryPrimitiveContinuation.continued
  apply Finset.analyticAt_fun_sum
  intro ψ _
  exact (BinaryEpsteinContinuation.analyticAt_completed q _ z h0 hs.2.2.1).div
    (BinaryPrimitiveContinuation.analyticAt_denominator q ψ hs.1 hs.2.1) (hs.2.2.2 ψ)

lemma continuousAt_row (i j : SingularCusp χ) (z : ℍ) {s : ℂ} (hs : regular q s) :
    ContinuousAt (fun p : ℍ × ℂ =>row χ i j p.1 p.2) (z,s) := by
  have h0 : s≠0 := by
    intro he
    have hp := hs.1
    rw [he,zero_re] at hp
    exact (lt_irrefl _ hp)
  unfold row BinaryPrimitiveContinuation.continued
  apply tendsto_finsetSum
  intro ψ _
  have hd : ContinuousAt (fun p : ℍ × ℂ =>BinaryPrimitiveContinuation.denominator q ψ p.2) (z,s) := by
    simpa only [Function.comp_def] using
      (BinaryPrimitiveContinuation.analyticAt_denominator q ψ hs.1 hs.2.1).continuousAt.comp
        (f:=fun p : ℍ × ℂ =>p.2) (x:=(z,s)) continuousAt_snd
  exact (BinaryEpsteinSpatial.continuousAt_completed q _ z h0 hs.2.2.1).div hd (hs.2.2.2 ψ)

lemma continuous_spatial_row (i j : SingularCusp χ) (s : ℂ) :
    Continuous (fun z : ℍ=>row χ i j z s) := by
  unfold row BinaryPrimitiveContinuation.continued
  apply continuous_finsetSum
  intro ψ _
  exact (BinaryEpsteinSpatial.continuous_spatial q _ s).div_const _

lemma analyticAt_column (j : SingularCusp χ) (z : ℍ) {s : ℂ} (hs : s∈domain q) :
    AnalyticAt ℂ (AllCuspNormalizedContinuation.column χ j z) s := by
  apply (AllCuspNormalizedContinuation.analyticAt_factor χ j s).mul
  exact AnalyticConjugate.analyticAt_conj_conj (analyticAt_row χ j j _ hs)

lemma continuousAt_column (j : SingularCusp χ) (z : ℍ) {s : ℂ} (hs : s∈domain q) :
    ContinuousAt (fun p : ℍ × ℂ =>AllCuspNormalizedContinuation.column χ j p.1 p.2) (z,s) := by
  let M := (RationalCuspAtlas.matrix j.val)⁻¹
  have hr := continuousAt_row χ j j (M • z) hs
  have hM : Continuous (fun w : ℍ=>M • w) :=
    continuous_const_smul (Matrix.SpecialLinearGroup.mapGL ℝ M)
  have hmap : ContinuousAt (fun p : ℍ × ℂ =>(M • p.1,conj p.2)) (z,s) :=
    (hM.comp continuous_fst).continuousAt.prodMk (Complex.continuous_conj.comp continuous_snd).continuousAt
  have h := ContinuousAt.comp (f:=fun p : ℍ × ℂ =>(M • p.1,conj p.2)) (x:=(z,s)) hr hmap
  exact ((AllCuspNormalizedContinuation.analyticAt_factor χ j s).continuousAt.comp continuousAt_snd).mul
    (Complex.continuous_conj.continuousAt.comp h)

lemma continuous_spatial_column (j : SingularCusp χ) (s : ℂ) :
    Continuous (fun z : ℍ=>AllCuspNormalizedContinuation.column χ j z s) := by
  unfold AllCuspNormalizedContinuation.column global corrected
  apply continuous_const.mul
  apply Complex.continuous_conj.comp
  exact (continuous_spatial_row χ j j (conj s)).comp
    (continuous_const_smul (Matrix.SpecialLinearGroup.mapGL ℝ (RationalCuspAtlas.matrix j.val)⁻¹))

/-- Genuine compact joint bounds for the original normalized columns, including all widths and
finite L-denominators. The domain records their actual nonvanishing, not an assumed bound. -/
lemma compact_bound (j : SingularCusp χ) {K : Set ℍ} (hK : IsCompact K)
    {S : Set ℂ} (hS : IsCompact S) (hSD : S⊆domain q) :
    ∃ C : ℝ, 0≤C ∧ ∀ z∈K,∀ s∈S,‖AllCuspNormalizedContinuation.column χ j z s‖≤C := by
  have hc : ContinuousOn (fun p : ℍ × ℂ =>AllCuspNormalizedContinuation.column χ j p.1 p.2) (K×ˢS) := by
    intro p hp
    exact (continuousAt_column χ j p.1 (hSD hp.2)).continuousWithinAt
  obtain ⟨C,hC⟩ := (hK.prod hS).exists_bound_of_continuousOn hc
  refine ⟨max C 0,le_max_right _ _,?_⟩
  intro z hz s hs
  exact (hC (z,s) ⟨hz,hs⟩).trans (le_max_left _ _)

end DirichletWeylBound.AllCuspColumnSpatial
