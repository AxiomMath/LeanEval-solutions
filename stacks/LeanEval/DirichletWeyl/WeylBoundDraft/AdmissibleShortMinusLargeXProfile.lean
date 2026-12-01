module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AdmissibleShortPhysicalMass

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.AdmissibleShortMinusLargeXProfile
open Complex Real MeasureTheory Set ProductMellin PhysicalProfileDyadic HOctantPoisson
open AdmissibleShortPhysicalBranches

def outer (q : ℕ) (T : ℝ) (K : ℕ) (v : DyadicTailSummation.Index) : Finset (Index 4) :=
  (packets 4 K).filter (fun k=>8*T<physicalX q v k)

def inner (q : ℕ) (T : ℝ) (K : ℕ) (v : DyadicTailSummation.Index) : Finset (Index 4) :=
  (packets 4 K).filter (fun k=>¬8*T<physicalX q v k)

lemma outer_argument {q : ℕ}[NeZero q](T : ℝ)(K : ℕ)(v : DyadicTailSummation.Index)(z : GlobalHSeries.Index)
    (hm : AdmissibleShortPhysicalMass.mass (outer q T K v) z≠0) :
    4*T<NormalizedMinusEstimate.argumentScale v.2 ((q*z.2.2.val:ℕ):ℝ) := by
  obtain ⟨k,hk,hweight⟩ := Finset.exists_ne_zero_of_sum_ne_zero hm
  have hx : HSeriesMellin.point z∈Function.support (packet (fun _=>1) k) := by
    simpa only [Function.mem_support,packet,mul_one,ne_eq,Complex.ofReal_eq_zero] using hweight
  have hbound := (support_physicalX (q:=q) v hx).1
  have hcenter : 8*T<physicalX q v k := (Finset.mem_filter.mp hk).2
  rw [AdmissibleShortSmallXSum.argument_eq]
  linarith

/-- The retained smooth profile has an actual upper spatial bound, with the dyadic factor two. -/
lemma inner_support {q : ℕ}[NeZero q](χ : DirichletCharacter ℂ q)(T Δ : ℝ)(M K : ℕ)
    (v : DyadicTailSummation.Index)(e : Signs){x : Space 4}
    (hx : x∈Function.support (AdmissibleShortSmallXProfile.profile χ true T Δ M v e (inner q T K v))) :
    numerator v/((q:ℝ)*x 3)≤16*T := by
  obtain ⟨k,hk,hxk⟩ := AdmissibleShortSmallXProfile.exists_packet χ true T Δ M v e _ hx
  have hcenter : physicalX q v k≤8*T := le_of_not_gt (Finset.mem_filter.mp hk).2
  have hbound := (support_physicalX (q:=q) v hxk).2
  linarith

/-- Exact partition of the original MINUS family; the boundary center8T remains inside. -/
lemma finite_eq {q : ℕ}[NeZero q](χ : DirichletCharacter ℂ q)(hχ : χ.IsPrimitive)
    (T : ℝ){Δ : ℝ}(hΔ : 0<Δ)(M K : ℕ)(hQ : 0≤(q:ℝ)*T)
    (hK : ∀i,4*((AdmissibleShortHFullFamily.cutoffs q T M i:ℝ)+1)≤(2:ℝ)^K) :
    AdmissibleShortFiniteRestriction.finite χ true T Δ M=AdmissibleShortHFullFamily.zeroResidual χ true T Δ M+
      ∑v∈AdmissibleShortDyadicWindow.good ((q:ℝ)*T),∑e : Signs,
        ((∑k∈outer q T K v,AdmissibleShortPhysicalSpectrum.series χ true T Δ M v e k)+
          ∑k∈inner q T K v,AdmissibleShortPhysicalSpectrum.series χ true T Δ M v e k) := by
  rw [AdmissibleShortPhysicalSpectrum.finite_eq χ hχ true T hΔ M K hQ hK]
  simp only [outer,inner,Finset.sum_filter_add_sum_filter_not]

end DirichletWeylBound.AdmissibleShortMinusLargeXProfile
