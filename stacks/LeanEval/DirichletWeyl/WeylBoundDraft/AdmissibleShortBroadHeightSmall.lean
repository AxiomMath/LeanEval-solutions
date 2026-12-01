module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AdmissibleShortBroadPhysicalMassBound
public import LeanEval.DirichletWeyl.WeylBoundDraft.AdmissibleShortHeightTerm

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.AdmissibleShortBroadHeightSmall
open Complex Real MeasureTheory Set ProductMellin PhysicalProfileDyadic HOctantPoisson
open AdmissibleShortBroadPhysicalMassBound

def value {q : ℕ}[NeZero q](χ : DirichletCharacter ℂ q)(b : Bool)(T Δ : ℝ)(M K : ℕ) : ℂ :=
  ∑v∈AdmissibleShortDyadicWindow.good ((q:ℝ)*T),∑e : Signs,
    ∑k∈AdmissibleShortHeightProfile.small q T K v,AdmissibleShortBroadPhysicalSpectrum.series χ b T Δ M v e k

/-- Both original short kernels are arbitrarily small on the entire centerX<T/(32π) branch. -/
theorem exists_bound (δ B : ℝ)(hδ : 0<δ)(M : ℕ) : ∃C : ℝ,0<C ∧
    ∀(q : ℕ)[NeZero q](χ : DirichletCharacter ℂ q),χ.IsPrimitive →
    ∀(b : Bool)(T Δ : ℝ)(K : ℕ),64*Real.pi≤T → T^δ≤Δ → Δ^2≤T →
      (∀i,4*(2*((AdmissibleShortHFullFamily.cutoffs q T M i:ℝ)+1))≤(2:ℝ)^K) →
      ‖value χ b T Δ M K‖≤C*((q:ℝ)*T)^loss M*T^(-B) := by
  obtain ⟨C,hC,hc⟩ := AdmissibleShortHeightTerm.exists_term_bound δ B hδ
  obtain ⟨D,hD,hd⟩ := AdmissibleShortBroadPhysicalMassBound.exists_bound
  refine ⟨D*C,by positivity,?_⟩
  intro q iq χ hχ b T Δ K hT hΔ hDT hK
  have hq : (1:ℝ)≤q := by exact_mod_cast (NeZero.one_le : 1≤q)
  have hT2 : 2≤T := by nlinarith [Real.pi_gt_three]
  have hQ : 2≤(q:ℝ)*T := by nlinarith
  rw [value,original_eq χ hχ]
  have h := hd q T M K (fun v=>AdmissibleShortHeightProfile.small q T K v)
    (fun v e z=>AdmissibleShortDyadicPoisson.positiveTerm χ T Δ ((v.1+1:ℕ):ℝ) v.2 b z.2.2
      (octant e (HActualMellin.frequency z))) (C*T^(-B)) hQ (by positivity)
    (fun v=>Finset.filter_subset ..) hK ?_
  · exact h.trans_eq (by ring)
  intro v hv e z hz hm
  let : NeZero z.2.2.val := ⟨z.2.2.ne_zero⟩
  have hb := hc q z.2.2.val χ b T Δ ((v.1+1:ℕ):ℝ) v.2 (by linarith) hΔ hDT (by positivity)
    (AdmissibleShortBroadPhysicalMass.small_argument T M K v z hm) (octant e (HActualMellin.frequency z))
  exact hb.trans_eq (by ring)

/-- Literal original finiteNEW decomposition, retaining the exact zero-frequency residual. -/
lemma finite_eq {q : ℕ}[NeZero q](χ : DirichletCharacter ℂ q)(hχ : χ.IsPrimitive)
    (b : Bool)(T : ℝ){Δ : ℝ}(hΔ : 0<Δ)(M K : ℕ)(hQ : 0≤(q:ℝ)*T)
    (hK : ∀i,4*(2*((AdmissibleShortHFullFamily.cutoffs q T M i:ℝ)+1))≤(2:ℝ)^K) :
    AdmissibleShortFiniteRestriction.finite χ b T Δ M=AdmissibleShortHFullFamily.zeroResidual χ b T Δ M+
      value χ b T Δ M K+
        (∑v∈AdmissibleShortDyadicWindow.good ((q:ℝ)*T),∑e : Signs,
          ∑k∈AdmissibleShortHeightProfile.large q T K v,AdmissibleShortBroadPhysicalSpectrum.series χ b T Δ M v e k)-
      (AdmissibleShortBroadHReplacement.frequency χ b T Δ M+AdmissibleShortBroadHReplacement.modulus χ b T Δ M) := by
  rw [AdmissibleShortBroadPhysicalSpectrum.finite_eq χ hχ b T hΔ M K hQ hK]
  have he (v : DyadicTailSummation.Index)(e : Signs) :
      (∑k∈packets 4 K,AdmissibleShortBroadPhysicalSpectrum.series χ b T Δ M v e k)=
      (∑k∈AdmissibleShortHeightProfile.small q T K v,AdmissibleShortBroadPhysicalSpectrum.series χ b T Δ M v e k)+
      ∑k∈AdmissibleShortHeightProfile.large q T K v,AdmissibleShortBroadPhysicalSpectrum.series χ b T Δ M v e k :=
    (Finset.sum_filter_add_sum_filter_not _ _ _).symm
  simp_rw [he]

  simp only [Finset.sum_add_distrib,value]
  ring

end DirichletWeylBound.AdmissibleShortBroadHeightSmall
