module

public import LeanEval.DirichletWeyl.WeylBoundDraft.BroadLogCutoffFamily
public import LeanEval.DirichletWeyl.WeylBoundDraft.UniformLogProfileOperations

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
open Complex Real Set
open scoped ContDiff
namespace DirichletWeylBound.BroadUniformLogProfile
open BroadLogCutoffFamily
abbrev Index := (Fin 4 → ℕ)×PhysicalProfileDyadic.Index 4

/-- The literal normalized dyadic cutoff, indexed by all original cutoffs and all dyadic scales. -/
def family : UniformLogProfileFamily Index where
  value p z := BroadLogCutoffFamily.joint (parameters p.1 (PhysicalProfileDyadic.scales p.2),z)
  supportSet := box
  compact := ProductMellin.isCompact_box _ _
  smooth p := BroadLogCutoffFamily.contDiff_joint.comp (contDiff_const.prodMk contDiff_id)
  support p := closure_minimal (BroadLogCutoffFamily.support_slice _) (ProductMellin.isCompact_box _ _).isClosed
  jets N := by
    obtain ⟨D,hD,hb⟩ := BroadLogCutoffFamily.exists_bound N
    exact ⟨D,hD,fun p j hj z _=>hb _ (parameters_mem p.1 (fun i=>(PhysicalProfileDyadic.scales_pos p.2 i).le)) j hj z⟩

/-- This family equals the actual broad physical window after the true dyadic logarithmic map. -/
lemma value_eq (N : Fin 4 → ℕ) (k : PhysicalProfileDyadic.Index 4) (z : Space) :
    family.value (N,k) z=
      ((PhysicalProfileDyadic.weight k (point (PhysicalProfileDyadic.scales k) z)*
        BroadFourCutoff.value N (point (PhysicalProfileDyadic.scales k) z):ℝ):ℂ) :=
  (BroadLogCutoffFamily.normalized N k z).symm

lemma weighted_value_eq (ρ : Fin 4 → ℝ) (N : Fin 4 → ℕ) (k : PhysicalProfileDyadic.Index 4) :
    (UniformLogProfileOperations.mellinWeight family ρ).value (N,k)=
      AdmissibleShortTransverseDensityJets.weight (fun z=>
        ((PhysicalProfileDyadic.weight k (point (PhysicalProfileDyadic.scales k) z)*
          BroadFourCutoff.value N (point (PhysicalProfileDyadic.scales k) z):ℝ):ℂ)) ρ := by
  rw [UniformLogProfileOperations.mellinWeight_value]
  congr 1
  exact funext (value_eq N k)
end DirichletWeylBound.BroadUniformLogProfile
