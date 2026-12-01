module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AdmissibleShortSinhBroadPhysical
public import LeanEval.DirichletWeyl.WeylBoundDraft.AdmissibleShortSinhNearPhysical

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.AdmissibleShortSinhNearFamily
open Complex Real MeasureTheory Set ProductMellin PhysicalProfileDyadic HOctantPoisson
open AdmissibleShortSinhPhysical AdmissibleShortSinhBroadPhysical AdmissibleShortBroadPhysicalMassBound

/-- Genuine baseline mass of the original broad nearzero resonance family.
This retains the broad finite cutoff loss explicitly; it is not the Weyl-strength bound. -/
theorem exists_polynomial_bound : ∃ C : ℝ, 0<C ∧
    ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (T Δ R : ℝ) (M K : ℕ),
      2≤(q:ℝ)*T → 1≤Δ → Δ≤T →
      (∀i,4*(2*((AdmissibleShortHFullFamily.cutoffs q T M i:ℝ)+1))≤(2:ℝ)^K) →
      ‖AdmissibleShortSinhBroadPhysical.familyPiece χ T Δ R M
        (AdmissibleShortMinusResonance.middle q T K) 0‖≤
        C*Δ*((q:ℝ)*T)^loss M := by
  obtain ⟨D,hD,hd⟩ := AdmissibleShortBroadPhysicalMassBound.exists_bound
  obtain ⟨A,hA,ha⟩ := AdmissibleShortSinhNearPhysical.exists_middle_term_bound
  refine ⟨D*A,by positivity,?_⟩
  intro q iq χ T Δ R M K hQ hΔ hDT hK
  let S := AdmissibleShortMinusResonance.middle q T K
  have hS (v : DyadicTailSummation.Index) : S v⊆packets 4 K := Finset.filter_subset _ _
  have hb := hd q T M K S
    (fun v e z=>positivePiece χ T Δ ((v.1+1:ℕ):ℝ) R v.2 z.2.2
      (octant e (HActualMellin.frequency z)) 0) (A*Δ) hQ (by positivity) hS hK
    (fun v hv e z hz hm=>by
      let : NeZero z.2.2.val := ⟨z.2.2.ne_zero⟩
      exact ha χ T Δ ((v.1+1:ℕ):ℝ) R v.2
        (octant e (HActualMellin.frequency z)) hΔ hDT (by positivity)
        (middle_argument T M K v z hm).1)
  exact hb.trans_eq (by ring)
end DirichletWeylBound.AdmissibleShortSinhNearFamily
