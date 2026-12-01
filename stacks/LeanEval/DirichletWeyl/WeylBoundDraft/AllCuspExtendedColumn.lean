module

public import LeanEval.DirichletWeyl.WeylBoundDraft.BinaryPrimitiveThresholdExtension
public import LeanEval.DirichletWeyl.WeylBoundDraft.AllCuspColumnPoleCancellation
public import LeanEval.DirichletWeyl.WeylBoundDraft.AllCuspColumnVerticalBounds

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.AllCuspExtendedColumn
open Classical Complex UpperHalfPlane Set AllCuspLogPackets
open scoped ComplexConjugate
variable {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)

/-- The original projected row, with the genuine removable reciprocal-L value filled at threshold. -/
def row (i j : SingularCusp χ) (z : ℍ) (s : ℂ) : ℂ :=
  ∑ ψ : DirichletCharacter ℂ q,BinaryPrimitiveThresholdExtension.value q
    (AllCuspBinaryEpstein.coefficient χ i j ψ) ψ z s

/-- The original normalized column with only its threshold point filled by its analytic germ. -/
def column (j : SingularCusp χ) (z : ℍ) (s : ℂ) : ℂ :=
  AllCuspNormalizedContinuation.factor χ j s*
    conj (row χ j j ((RationalCuspAtlas.matrix j.val)⁻¹ • z) (conj s))

lemma row_eq (i j : SingularCusp χ) (z : ℍ) {s : ℂ} (hs : s≠1/2) :
    row χ i j z s=AllCuspPrimitiveContinuation.row χ i j z s := by
  unfold row AllCuspPrimitiveContinuation.row
  exact Finset.sum_congr rfl (fun ψ _=>BinaryPrimitiveThresholdExtension.value_eq q _ ψ z hs)

lemma column_eq (j : SingularCusp χ) (z : ℍ) {s : ℂ} (hs : s≠1/2) :
    column χ j z s=AllCuspNormalizedContinuation.column χ j z s := by
  have hc : conj s≠1/2 := by
    intro he
    apply hs
    have h2 : conj (2:ℂ)=2 := map_ofNat (starRingEnd ℂ) 2
    simpa only [conj_conj,map_div₀,map_one,h2] using congrArg conj he
  unfold column AllCuspNormalizedContinuation.column AllCuspPrimitiveContinuation.global
    AllCuspPrimitiveContinuation.corrected
  rw [row_eq χ j j _ hc]

lemma analyticAt_row (hχ : χ^2≠1) (i j : SingularCusp χ) (z : ℍ) {s : ℂ}
    (hs : 1/2≤s.re) : AnalyticAt ℂ (row χ i j z) s := by
  unfold row
  apply Finset.analyticAt_fun_sum
  intro ψ _
  have h0 : s≠0 := by intro he;rw [he,zero_re] at hs;linarith
  exact BinaryPrimitiveThresholdExtension.analyticAt_value q _ ψ z hs
    (AllCuspColumnPoleCancellation.analyticAt_completed χ hχ i j ψ z h0)

lemma continuousAt_row (hχ : χ^2≠1) (i j : SingularCusp χ) (z : ℍ) {s : ℂ}
    (hs : 1/2≤s.re) : ContinuousAt (fun p : ℍ × ℂ=>row χ i j p.1 p.2) (z,s) := by
  unfold row
  apply tendsto_finsetSum
  intro ψ _
  have h0 : s≠0 := by intro he;rw [he,zero_re] at hs;linarith
  exact BinaryPrimitiveThresholdExtension.continuousAt_value q _ ψ z hs
    (AllCuspColumnPoleCancellation.continuousAt_completed χ hχ i j ψ z h0)

lemma analyticAt_column (hχ : χ^2≠1) (j : SingularCusp χ) (z : ℍ) {s : ℂ}
    (hs : 1/2≤s.re) : AnalyticAt ℂ (column χ j z) s := by
  exact (AllCuspNormalizedContinuation.analyticAt_factor χ j s).mul
    (AnalyticConjugate.analyticAt_conj_conj
      (analyticAt_row χ hχ j j _ (by simpa only [conj_re] using hs)))

lemma continuousAt_column (hχ : χ^2≠1) (j : SingularCusp χ) (z : ℍ) {s : ℂ}
    (hs : 1/2≤s.re) : ContinuousAt (fun p : ℍ × ℂ=>column χ j p.1 p.2) (z,s) := by
  let M := (RationalCuspAtlas.matrix j.val)⁻¹
  have hM : Continuous (fun w : ℍ=>M • w) :=
    continuous_const_smul (Matrix.SpecialLinearGroup.mapGL ℝ M)
  have hr := continuousAt_row χ hχ j j (M • z) (s:=conj s) (by simpa only [conj_re] using hs)
  have hmap : ContinuousAt (fun p : ℍ × ℂ=>(M • p.1,conj p.2)) (z,s) :=
    (hM.comp continuous_fst).continuousAt.prodMk (Complex.continuous_conj.comp continuous_snd).continuousAt
  have h := hr.comp (f:=fun p : ℍ × ℂ=>(M • p.1,conj p.2)) (x:=(z,s)) hmap
  exact ((AllCuspNormalizedContinuation.analyticAt_factor χ j s).continuousAt.comp continuousAt_snd).mul
    (Complex.continuous_conj.continuousAt.comp h)

/-- Compact bounds now include the true removable points at one-half and at one. -/
lemma compact_bound (hχ : χ^2≠1) (j : SingularCusp χ) {K : Set ℍ} (hK : IsCompact K)
    {S : Set ℂ} (hS : IsCompact S) (hs : ∀s∈S,1/2≤s.re) :
    ∃ C : ℝ,0≤C ∧ ∀z∈K,∀s∈S,‖column χ j z s‖≤C := by
  have hc : ContinuousOn (fun p : ℍ × ℂ=>column χ j p.1 p.2) (K×ˢS) := by
    intro p hp
    exact (continuousAt_column χ hχ j p.1 (hs p.2 hp.2)).continuousWithinAt
  obtain ⟨C,hC⟩ := (hK.prod hS).exists_bound_of_continuousOn hc
  exact ⟨max C 0,le_max_right _ _,fun z hz s hs=>(hC (z,s) ⟨hz,hs⟩).trans (le_max_left _ _)⟩

/-- The actual analytically filled columns satisfy a full-strip bound, including every real point. -/
lemma strip_bound (hχ : χ^2≠1) (j : SingularCusp χ) {K : Set ℍ} (hK : IsCompact K) :
    ∃ C : ℝ,0≤C ∧ ∀z∈K,∀s : ℂ,1/2≤s.re→s.re≤3/2→
      ‖column χ j z s‖≤C*((1+|s.im|)^13*Real.exp (Real.pi*|s.im|)) := by
  let S : Set ℂ := Metric.closedBall 0 3∩{s : ℂ | 1/2≤s.re}
  have hS : IsCompact S := (isCompact_closedBall (0:ℂ) 3).inter_right
    (isClosed_le continuous_const Complex.continuous_re)
  obtain ⟨C,hC,hc⟩ := compact_bound χ hχ j hK hS (fun s hs=>hs.2)
  obtain ⟨D,hD,hd⟩ := AllCuspColumnVerticalBounds.column_bound χ j hK
  refine ⟨C+D,by positivity,?_⟩
  intro z hz s hs hsu
  have hp : 1≤(1+|s.im|)^13*Real.exp (Real.pi*|s.im|) :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by linarith [abs_nonneg s.im]))
      (Real.one_le_exp (by positivity))
  by_cases ht : 1≤|s.im|
  · have hhalf : s≠1/2 := by intro he;rw [he] at ht;norm_num at ht
    rw [column_eq χ j z hhalf]
    exact (hd z hz s hs hsu ht).trans
      (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
  · have hn : ‖s‖≤3 := by
      have h := Complex.norm_le_abs_re_add_abs_im s
      rw [abs_of_nonneg (by linarith : 0≤s.re)] at h
      linarith
    have hmem : s∈S := ⟨by simpa only [Metric.mem_closedBall,dist_zero_right] using hn,hs⟩
    exact (hc z hz s hmem).trans ((show C≤C+D by linarith).trans
      (le_mul_of_one_le_right (by positivity) hp))

end DirichletWeylBound.AllCuspExtendedColumn
