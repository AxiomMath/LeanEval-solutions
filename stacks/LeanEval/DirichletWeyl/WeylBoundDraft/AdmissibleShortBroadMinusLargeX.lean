module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AdmissibleShortMinusLargeXTerm
public import LeanEval.DirichletWeyl.WeylBoundDraft.AdmissibleShortMinusLargeXProfile
public import LeanEval.DirichletWeyl.WeylBoundDraft.AdmissibleShortBroadPhysicalMassBound

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.AdmissibleShortBroadMinusLargeX
open Complex Real MeasureTheory Set ProductMellin PhysicalProfileDyadic HOctantPoisson
open AdmissibleShortMinusLargeXProfile

def value {q : ℕ}[NeZero q](χ : DirichletCharacter ℂ q)(T Δ : ℝ)(M K : ℕ) : ℂ :=
  ∑v∈AdmissibleShortDyadicWindow.good ((q:ℝ)*T),∑e : Signs,
    ∑k∈outer q T K v,AdmissibleShortBroadPhysicalSpectrum.series χ true T Δ M v e k

/-- Arbitrary height decay for the original MINUS large-X family, with explicit finite-cutoff cost. -/
theorem exists_polynomial_bound (δ B : ℝ)(hδ : 0<δ)(M : ℕ) : ∃C : ℝ,0<C ∧
    ∀(q : ℕ)[NeZero q](χ : DirichletCharacter ℂ q),χ.IsPrimitive →
    ∀(T Δ : ℝ)(K : ℕ),2≤T → T^δ≤Δ → Δ^2≤T →
      (∀i,4*(2*((AdmissibleShortHFullFamily.cutoffs q T M i:ℝ)+1))≤(2:ℝ)^K) →
      ‖value χ T Δ M K‖≤C*((q:ℝ)*T)^AdmissibleShortBroadPhysicalMassBound.loss M*T^(-B) := by
  obtain ⟨C,hC,hc⟩ := AdmissibleShortMinusLargeXTerm.exists_term_bound δ B hδ
  obtain ⟨D,hD,hd⟩ := AdmissibleShortBroadPhysicalMassBound.exists_bound
  refine ⟨D*C,mul_pos hD hC,?_⟩
  intro q iq χ hχ T Δ K hT hΔ hDT hK
  have hq : (1:ℝ)≤q := by exact_mod_cast (NeZero.one_le : 1≤q)
  unfold value
  rw [AdmissibleShortBroadPhysicalMassBound.original_eq χ hχ]
  have hh := hd q T M K (outer q T K) _ (C*T^(-B)) (by nlinarith) (by positivity)
    (fun v=>Finset.filter_subset ..) hK (by
      intro v _ e z _ hm
      let : NeZero z.2.2.val := ⟨z.2.2.ne_zero⟩
      have hb := hc q z.2.2.val χ T Δ ((v.1+1:ℕ):ℝ) v.2 (by linarith) hΔ hDT (by positivity)
        (outer_argument T K v z (fun he=>hm (by simp [AdmissibleShortBroadPhysicalMass.mass,he]))) (octant e (HActualMellin.frequency z))
      exact hb.trans_eq (by ring))
  exact hh.trans_eq (by ring)

end DirichletWeylBound.AdmissibleShortBroadMinusLargeX
