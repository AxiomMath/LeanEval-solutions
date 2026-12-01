module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AdmissibleShortSmallXSum

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.AdmissibleShortHeightProfile
open Complex Real MeasureTheory Set ProductMellin PhysicalProfileDyadic HOctantPoisson
open AdmissibleShortPhysicalBranches

/-- Original physical packets below a fixed fraction of the true short height. -/
def small (q : ℕ)(T : ℝ)(K : ℕ)(v : DyadicTailSummation.Index) : Finset (Index 4) :=
  (packets 4 K).filter (fun k=>physicalX q v k<T/(32*Real.pi))

/-- The boundary is retained in the large-height branch. -/
def large (q : ℕ)(T : ℝ)(K : ℕ)(v : DyadicTailSummation.Index) : Finset (Index 4) :=
  (packets 4 K).filter (fun k=>¬physicalX q v k<T/(32*Real.pi))

lemma small_support {q : ℕ}[NeZero q](χ : DirichletCharacter ℂ q)(b : Bool)(T Δ : ℝ)(M K : ℕ)
    (v : DyadicTailSummation.Index)(e : Signs){x : Space 4}
    (hx : x∈Function.support (AdmissibleShortSmallXProfile.profile χ b T Δ M v e (small q T K v))) :
    numerator v/((q:ℝ)*x 3)<T/(16*Real.pi) := by
  obtain ⟨k,hk,hxk⟩ := AdmissibleShortSmallXProfile.exists_packet χ b T Δ M v e _ hx
  have hcenter : physicalX q v k<T/(32*Real.pi) := (Finset.mem_filter.mp hk).2
  have hbound := (support_physicalX (q:=q) v hxk).2
  have he : 2*(T/(32*Real.pi))=T/(16*Real.pi) := by ring
  linarith

lemma large_support {q : ℕ}[NeZero q](χ : DirichletCharacter ℂ q)(b : Bool)(T Δ : ℝ)(M K : ℕ)
    (v : DyadicTailSummation.Index)(e : Signs){x : Space 4}
    (hx : x∈Function.support (AdmissibleShortSmallXProfile.profile χ b T Δ M v e (large q T K v))) :
    T/(64*Real.pi)≤numerator v/((q:ℝ)*x 3) := by
  obtain ⟨k,hk,hxk⟩ := AdmissibleShortSmallXProfile.exists_packet χ b T Δ M v e _ hx
  have hcenter : T/(32*Real.pi)≤physicalX q v k := le_of_not_gt (Finset.mem_filter.mp hk).2
  have hbound := (support_physicalX (q:=q) v hxk).1
  have he : T/(32*Real.pi)/2=T/(64*Real.pi) := by ring
  linarith

/-- Literal whole smooth-profile partition with no missing transition interval. -/
lemma decomposition {q : ℕ}(χ : DirichletCharacter ℂ q)(b : Bool)(T Δ : ℝ)(M K : ℕ)
    (hK : ∀i,4*((AdmissibleShortHFullFamily.cutoffs q T M i:ℝ)+1)≤(2:ℝ)^K)
    (v : DyadicTailSummation.Index)(e : Signs) :
    AdmissibleShortSmallXProfile.profile χ b T Δ M v e (small q T K v)+
      AdmissibleShortSmallXProfile.profile χ b T Δ M v e (large q T K v)=
        AdmissibleShortHFullFamily.profile χ b T Δ M v e := by
  unfold AdmissibleShortSmallXProfile.profile small large
  rw [Finset.sum_filter_add_sum_filter_not]
  exact AdmissibleShortPhysicalProfile.sum_profile χ b T Δ M K hK v e

lemma series_decomposition {q : ℕ}[NeZero q](χ : DirichletCharacter ℂ q)(b : Bool)(T Δ : ℝ)(M K : ℕ)
    (v : DyadicTailSummation.Index)(e : Signs) :
    (∑k∈packets 4 K,AdmissibleShortPhysicalSpectrum.series χ b T Δ M v e k)=
      (∑k∈small q T K v,AdmissibleShortPhysicalSpectrum.series χ b T Δ M v e k)+
        ∑k∈large q T K v,AdmissibleShortPhysicalSpectrum.series χ b T Δ M v e k := by
  exact (Finset.sum_filter_add_sum_filter_not _ _ _).symm

end DirichletWeylBound.AdmissibleShortHeightProfile
