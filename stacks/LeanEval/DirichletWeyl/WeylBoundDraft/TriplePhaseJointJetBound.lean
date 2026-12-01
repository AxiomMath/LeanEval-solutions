module

public import LeanEval.DirichletWeyl.WeylBoundDraft.TriplePhaseParameterJets

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
open Complex MeasureTheory Set
open scoped ContDiff
namespace DirichletWeylBound.TriplePhaseJointJetBound
open TriplePhaseStationaryGaussian TriplePhaseParameterJets CompactParameterJetMass
variable {d : ℕ}

/-- Genuine full joint amplitude jets control mixed Gaussian jets with exact support volume and X^(-3/2). -/
theorem exists_bound (j : ℕ) : ∃ C : ℝ, 0 < C ∧
    ∀ (s : ℝ), s^2=1 → ∀ (F : Param d × Vector → ℂ), ContDiff ℝ ∞ F →
    ∀ (K : Set (Param d)) (L : Set Vector), IsCompact K → IsCompact L →
      (∀ x : Param d × Vector, x ∉ K ×ˢ L → F x = 0) →
      ∀ (n : ℕ) (p : Param d) (B : ℝ), 0 ≤ B →
      (∀ k ≤ 2*j+4, ∀ v ∈ L, ‖iteratedFDeriv ℝ (n+k) F (p,v)‖ ≤ B) →
      ∀ X : ℝ, 1 ≤ X →
      ‖iteratedFDeriv ℝ j (fun u => iteratedFDeriv ℝ n (family s F u) p) (Real.log X)‖ ≤
        C*(volume L).toReal*B*X^(-3/2 : ℝ) := by
  obtain ⟨C,hC,hb⟩ := exists_mixed_bound (d := d) j
  refine ⟨C,hC,?_⟩
  intro s hs F hF K L hK hL hz n p B hB hmass X hX
  have hz' : ∀ p v, v ∉ L → F (p,v) = 0 := fun p v hv => hz (p,v) (fun h => hv h.2)
  have h := hb s hs F hF K L hK hL hz n p ((volume L).toReal*B) (by positivity)
    (fun k hk => mass_le hF hL hz' n k p B (hmass k hk)) X hX
  exact h.trans_eq (by ring)

end DirichletWeylBound.TriplePhaseJointJetBound
