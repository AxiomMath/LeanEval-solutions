module

public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.RelComm.Statement
public import TauCeti.GroupTheory.SpecificGroups.CFSG.Classification
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.RelComm.Interface
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.KeyThm.Interface
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.TwoGen
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.OutDerived
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.Facts
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.RelComm.Gens.Induct
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.RelComm.Gens.DLift
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.RelComm.Gens.Decomp

/-! # GENS (NS12 §2: fixed-point properties, lifting generators) — to be split

Route: NS12 Theorem `fppThm` (fixed-space/fixed-point properties of `Y`), Prop `prop5.1new`
((i) = `card_nongen_conj_lifts_le`; (ii) non-abelian levels, open), Prop `D-lifting`. -/

public section

namespace NikolovSegal.RelComm

universe u

theorem gensBound_of_classification (hCFSG : TauCeti.ClassificationStatement.{u})
    (hM : MaxSubgroupGrowthASWeak.{u}) :
    GensBound.{u} := by
  have hB := NikolovSegal.boundedGenSimple_of_classification.{u} hCFSG
  have hδ := KeyThm.quasisimpleCommWidth_of_classification.{u} hCFSG
  have hO := NikolovSegal.outDerivedBound_of_classification.{u} hCFSG
  intro r d
  obtain ⟨k₀, hstep⟩ := step_lift hM hB hδ hO r d
  obtain ⟨m, hm, hD⟩ := dLift hB hδ hO r d
  refine ⟨(max k₀ (max d 1)) * m, ?_⟩
  intro G _ _ s hs hg K hKn hK0 y h1 h2
  set k₁ := max k₀ (max d 1) with hk₁
  have hk₁0 : 0 < k₁ := lt_of_lt_of_le one_pos (le_trans (le_max_right _ _) (le_max_right _ _))
  have hk₀ : k₀ ≤ k₁ := le_max_left _ _
  have hdk : d ≤ k₁ := le_trans (le_max_left _ _) (le_max_right _ _)
  obtain ⟨D, E, hDn, hEn, hED, hDK, hc1, hbad, hc2⟩ := exists_decomp hO K hK0
  obtain ⟨a, ha⟩ := chain_lift_quot hstep s hs hg K hK0 D hc1 y h1 h2 k₁ hk₁0 hk₀
  obtain ⟨x', hx'⟩ := hD G s hs hg K hKn hK0 y h1 h2 D E hED hDK hbad k₁ hk₁0 hdk a ha
  obtain ⟨e, he⟩ := chain_lift hstep hc2 s hs hg K hKn hK0 (hED.trans hDK) y h1 h2 (k₁ * m)
    (hk₀.trans (Nat.le_mul_of_pos_right _ hm)) (fun i j => (x' i j : G)) hx'
  exact ⟨fun i j => ⟨x' i j * e i j, K.mul_mem (x' i j).2 ((hED.trans hDK) (e i j).2)⟩, he⟩

end NikolovSegal.RelComm
