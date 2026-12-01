module

public import LeanEval.DirichletWeyl.WeylBoundDraft.BroadCutoffNormalization
public import LeanEval.DirichletWeyl.WeylBoundDraft.CompactJetBounds
public import LeanEval.DirichletWeyl.WeylBoundDraft.PartialJetNorm
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
open Real Set
open scoped ContDiff
namespace DirichletWeylBound.BroadCutoffLogJets
open BroadCutoffNormalization

lemma log_window_support {z : ℝ} (hz : DyadicPartition.window (Real.exp (-z))≠0) :
    z∈Icc (-Real.log 2) (Real.log 2) := by
  obtain ⟨hl,hu⟩ := DyadicPartition.support_window hz
  have he : Real.exp (Real.log 2)=2 := Real.exp_log (by norm_num)
  have hen : Real.exp (-Real.log 2)=(1/2:ℝ) := by rw [Real.exp_neg,he];norm_num
  rw [←he,Real.exp_le_exp] at hu
  rw [←hen,Real.exp_le_exp] at hl
  constructor <;> linarith

lemma support_slice (p : ℝ×ℝ) :
    Function.support (fun z : ℝ => joint (p,z))⊆Icc (-Real.log 2) (Real.log 2) := by
  intro z hz
  apply log_window_support
  intro he
  exact hz (by simp [joint,template,he])

/-- A common compact parameter set controls every actual logarithmic derivative globally. -/
theorem exists_bound (N : ℕ) : ∃C : ℝ,1≤C ∧
    ∀p∈Icc ((0:ℝ),0) (2,4),∀j≤N,∀z : ℝ,
      ‖iteratedFDeriv ℝ j (fun z => joint (p,z)) z‖≤C := by
  obtain ⟨C,hC,hb⟩ := CompactJetBounds.exists_jet_bound contDiff_joint
    (isCompact_Icc.prod (isCompact_Icc (a := -Real.log 2) (b := Real.log 2))) N
  refine ⟨C,hC,?_⟩
  intro p hp
  apply CompactJetBounds.jet_bound_global isClosed_Icc (support_slice p) (by linarith) N
  intro j hj z hz
  exact (PartialJetNorm.norm_slice_snd_le contDiff_joint j p z).trans (hb j hj (p,z) ⟨hp,hz⟩)

/-- Uniform genuine scalar log jets hold for all original integer cutoffs and dyadic scales. -/
theorem exists_normalized_bound (N : ℕ) : ∃C : ℝ,1≤C ∧ ∀K : ℕ,∀L : ℝ,0≤L →
    ∀j≤N,∀z : ℝ,
      ‖iteratedFDeriv ℝ j (fun z => DyadicPartition.window (Real.exp (-z))*
        BroadIntegerCutoff.scalar K (L*Real.exp (-z))) z‖≤C := by
  obtain ⟨C,hC,hb⟩ := exists_bound N
  refine ⟨C,hC,?_⟩
  intro K L hL j hj z
  have he : (fun z => DyadicPartition.window (Real.exp (-z))*BroadIntegerCutoff.scalar K (L*Real.exp (-z)))=
      fun z => joint ((min L 2,min (L/((K:ℝ)+1)) 4),z) := funext (log_normalized K L)
  rw [he]
  exact hb _ (parameter_mem hL K) j hj z

end DirichletWeylBound.BroadCutoffLogJets
