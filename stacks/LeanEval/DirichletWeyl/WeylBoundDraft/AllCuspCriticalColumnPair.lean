module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AllCuspColumnSeedPair
public import LeanEval.DirichletWeyl.WeylBoundDraft.EisensteinCriticalDomain

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.AllCuspCriticalColumnPair
open Complex UpperHalfPlane Set AllCuspLogPackets WeightedGradientL2
open AllCuspColumnDomain EisensteinCriticalDomain
variable {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)

lemma critical_mem (t : ℝ) (ht : t≠0) : criticalPoint t∈domain q := by
  apply mem_domain q (by rw [criticalPoint_re])
  · intro he
    apply ht
    simpa using congrArg Complex.im he
  · intro he
    have h := congrArg Complex.re he
    norm_num at h

lemma analyticAt_pair (j : SingularCusp χ) (φ : SmoothSeed) (t : ℝ) (ht : t≠0) :
    AnalyticAt ℂ (AllCuspColumnSeedPair.pair χ j φ) (criticalPoint t) :=
  AllCuspColumnSeedPair.analytic_pair χ j φ _ (critical_mem (q:=q) t ht)

lemma continuousAt_column (j : SingularCusp χ) (z : ℍ) {t : ℝ} (ht : t≠0) :
    ContinuousAt (fun p : ℍ×ℝ=>AllCuspNormalizedContinuation.column χ j p.1 (criticalPoint p.2)) (z,t) := by
  apply ContinuousAt.comp (f:=fun p : ℍ×ℝ=>(p.1,criticalPoint p.2)) (x:=(z,t))
    (AllCuspColumnSpatial.continuousAt_column χ j z (critical_mem (q:=q) t ht))
  unfold criticalPoint
  fun_prop

lemma compact_bound (j : SingularCusp χ) {K : Set ℍ} (hK : IsCompact K)
    {T : Set ℝ} (hT : IsCompact T) (hT0 : ∀ t∈T,t≠0) :
    ∃ C : ℝ, 0≤C ∧ ∀ z∈K,∀ t∈T,‖AllCuspNormalizedContinuation.column χ j z (criticalPoint t)‖≤C := by
  have hc : Continuous criticalPoint := by unfold criticalPoint;fun_prop
  obtain ⟨C,hC,hbound⟩ := AllCuspColumnSpatial.compact_bound χ j hK (hT.image hc)
    (by rintro _ ⟨t,ht,rfl⟩;exact critical_mem (q:=q) t (hT0 t ht))
  exact ⟨C,hC,fun z hz t ht=>hbound z hz _ ⟨t,ht,rfl⟩⟩

end DirichletWeylBound.AllCuspCriticalColumnPair
