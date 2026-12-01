module

public import LeanEval.DirichletWeyl.WeylBoundDraft.BroadIntegerCutoff

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
open Real Set
open scoped ContDiff
namespace DirichletWeylBound.BroadCutoffNormalization

/-- One smooth template with bounded parameters for every normalized scalar cutoff. -/
def template (ell α t : ℝ) : ℝ :=
  DyadicPartition.window t*(Real.smoothTransition (2*ell*t-1)*DyadicPartition.cutoff (α*t))

lemma lower_cap {ell t : ℝ} (ht : 1/2≤t) :
    Real.smoothTransition (2*ell*t-1)=Real.smoothTransition (2*min ell 2*t-1) := by
  by_cases hell : ell≤2
  · rw [min_eq_left hell]
  · rw [min_eq_right (le_of_not_ge hell)]
    rw [Real.smoothTransition.one_of_one_le (by nlinarith : 1≤2*ell*t-1),
      Real.smoothTransition.one_of_one_le (by nlinarith : 1≤2*2*t-1)]

lemma upper_cap {α t : ℝ} (ht : 1/2≤t) :
    DyadicPartition.cutoff (α*t)=DyadicPartition.cutoff (min α 4*t) := by
  by_cases hα : α≤4
  · rw [min_eq_left hα]
  · rw [min_eq_right (le_of_not_ge hα)]
    rw [DyadicPartition.cutoff_zero (by nlinarith : 2≤α*t),
      DyadicPartition.cutoff_zero (by nlinarith : 2≤4*t)]

/-- The caps are exact identities after multiplying by the genuine dyadic window. -/
lemma capped (ell α t : ℝ) : template ell α t=template (min ell 2) (min α 4) t := by
  by_cases ht : DyadicPartition.window t=0
  · simp [template,ht]
  · have hts := DyadicPartition.support_window ht
    rw [template,template,lower_cap hts.1,upper_cap hts.1]

lemma normalized (N : ℕ) (L t : ℝ) :
    DyadicPartition.window t*BroadIntegerCutoff.scalar N (L*t)=
      template (min L 2) (min (L/((N:ℝ)+1)) 4) t := by
  rw [←capped]
  unfold template BroadIntegerCutoff.scalar
  rw [show 2*(L*t)-1=2*L*t-1 by ring,
    show L*t/((N:ℝ)+1)=(L/((N:ℝ)+1))*t by ring]

lemma parameter_mem {L : ℝ} (hL : 0≤L) (N : ℕ) :
    (min L 2,min (L/((N:ℝ)+1)) 4)∈Icc ((0:ℝ),0) (2,4) := by
  constructor
  · exact ⟨le_min hL (by norm_num),le_min (by positivity) (by norm_num)⟩
  · exact ⟨min_le_right _ _,min_le_right _ _⟩

/-- True normalized logarithmic family; only the two bounded parameters vary. -/
def joint (p : (ℝ×ℝ)×ℝ) : ℝ := template p.1.1 p.1.2 (Real.exp (-p.2))

lemma contDiff_joint : ContDiff ℝ ∞ joint := by
  unfold joint template DyadicPartition.cutoff
  apply ContDiff.mul
  · exact DyadicPartition.contDiff_window.comp (by fun_prop)
  · exact (Real.smoothTransition.contDiff.comp (by fun_prop)).mul
      (Real.smoothTransition.contDiff.comp (by fun_prop))

lemma log_normalized (N : ℕ) (L z : ℝ) :
    DyadicPartition.window (Real.exp (-z))*BroadIntegerCutoff.scalar N (L*Real.exp (-z))=
      joint ((min L 2,min (L/((N:ℝ)+1)) 4),z) := normalized N L _

end DirichletWeylBound.BroadCutoffNormalization
