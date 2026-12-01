module

public import LeanEval.DirichletWeyl.WeylBoundDraft.PartialJetNorm

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.CarrierJointRescale
open scoped ContDiff
variable {P G : Type*}[NormedAddCommGroup P][NormedSpace ℝ P][NormedAddCommGroup G][NormedSpace ℝ G]

/-- Scale only the physical integration coordinate. -/
def linear (r : ℝ) : P×ℝ→L[ℝ]P×ℝ :=
  (ContinuousLinearMap.fst ℝ P ℝ).prod (r • ContinuousLinearMap.snd ℝ P ℝ)

lemma norm_linear {r : ℝ}(hr : |r|≤1) : ‖linear (P:=P) r‖≤1 := by
  apply (linear (P:=P) r).opNorm_le_bound zero_le_one
  intro p
  change ‖(p.1,r*p.2)‖≤1*‖p‖
  rw [one_mul,Prod.norm_def,max_le_iff]
  constructor
  · exact norm_fst_le p
  · rw [norm_mul,Real.norm_eq_abs]
    exact (mul_le_mul_of_nonneg_right hr (norm_nonneg _)).trans (by simpa only [one_mul] using norm_snd_le p)

lemma norm_comp {f : P×ℝ→G}(hf : ContDiff ℝ ∞ f){r : ℝ}(hr : |r|≤1)(n : ℕ)(p : P×ℝ) :
    ‖iteratedFDeriv ℝ n (fun p=>f (p.1,r*p.2)) p‖≤‖iteratedFDeriv ℝ n f (p.1,r*p.2)‖ := by
  have he := (linear (P:=P) r).iteratedFDeriv_comp_right hf p (by simp : (n:ℕ∞ω)≤∞)
  change iteratedFDeriv ℝ n (fun p=>f (p.1,r*p.2)) p=_ at he
  rw [he]
  apply (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans
  calc
    _ ≤ ‖iteratedFDeriv ℝ n f (linear r p)‖*∏_i : Fin n,(1:ℝ) := by
      gcongr
      exact norm_linear hr
    _ = _ := by simp [linear]

end DirichletWeylBound.CarrierJointRescale
