module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AdmissibleShortPhysicalActive

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.AdmissibleShortSmallXProfile
open Complex Real MeasureTheory Set ProductMellin PhysicalProfileDyadic HOctantPoisson
open AdmissibleShortPhysicalBranches
open scoped ContDiff

def small (q K : ℕ) (v : DyadicTailSummation.Index) : Finset (Index 4) :=
  (packets 4 K).filter (fun k=>physicalX q v k<2)

def large (q K : ℕ) (v : DyadicTailSummation.Index) : Finset (Index 4) :=
  (packets 4 K).filter (fun k=>¬physicalX q v k<2)

/-- Literal smooth sum of the selected original physical profiles. -/
def profile {q : ℕ}(χ : DirichletCharacter ℂ q)(b : Bool)(T Δ : ℝ)(M : ℕ)
    (v : DyadicTailSummation.Index)(e : Signs)(S : Finset (Index 4)) : Space 4→ℂ :=
  ∑k∈S,AdmissibleShortPhysicalProfile.profile χ b T Δ M v e k

lemma smooth {q : ℕ}[NeZero q](χ : DirichletCharacter ℂ q)(b : Bool)(T : ℝ)
    {Δ : ℝ}(hΔ : 0<Δ)(M : ℕ)(v : DyadicTailSummation.Index)(e : Signs)(S : Finset (Index 4)) :
    ContDiff ℝ ∞ (profile χ b T Δ M v e S) := by
  unfold profile
  simpa only [←Finset.sum_apply] using ContDiff.sum (s:=S) (fun k _=>AdmissibleShortPhysicalProfile.smooth χ b T hΔ M v e k)

lemma exists_packet {q : ℕ}(χ : DirichletCharacter ℂ q)(b : Bool)(T Δ : ℝ)(M : ℕ)
    (v : DyadicTailSummation.Index)(e : Signs)(S : Finset (Index 4)){x : Space 4}
    (hx : x∈Function.support (profile χ b T Δ M v e S)) :
    ∃k∈S,x∈Function.support (AdmissibleShortPhysicalProfile.profile χ b T Δ M v e k) := by
  change (∑k∈S,AdmissibleShortPhysicalProfile.profile χ b T Δ M v e k) x≠0 at hx
  simp only [Finset.sum_apply] at hx
  exact Finset.exists_ne_zero_of_sum_ne_zero hx

lemma support_original {q : ℕ}(χ : DirichletCharacter ℂ q)(b : Bool)(T Δ : ℝ)(M : ℕ)
    (v : DyadicTailSummation.Index)(e : Signs)(S : Finset (Index 4)) :
    Function.support (profile χ b T Δ M v e S)⊆
      box (fun _=>1/2) (fun i=>(AdmissibleShortHFullFamily.cutoffs q T M i:ℝ)+1) := by
  intro x hx
  obtain ⟨k,hk,hxk⟩ := exists_packet χ b T Δ M v e S hx
  exact AdmissibleShortPhysicalProfile.support_original χ b T Δ M v e k hxk

lemma small_support {q : ℕ}[NeZero q](χ : DirichletCharacter ℂ q)(b : Bool)(T Δ : ℝ)(M K : ℕ)
    (v : DyadicTailSummation.Index)(e : Signs){x : Space 4}
    (hx : x∈Function.support (profile χ b T Δ M v e (small q K v))) :
    numerator v/((q:ℝ)*x 3)<4 := by
  obtain ⟨k,hk,hxk⟩ := exists_packet χ b T Δ M v e _ hx
  have hcenter : physicalX q v k<2 := (Finset.mem_filter.mp hk).2
  have hbound := (support_physicalX (q:=q) v hxk).2
  linarith

lemma large_support {q : ℕ}[NeZero q](χ : DirichletCharacter ℂ q)(b : Bool)(T Δ : ℝ)(M K : ℕ)
    (v : DyadicTailSummation.Index)(e : Signs){x : Space 4}
    (hx : x∈Function.support (profile χ b T Δ M v e (large q K v))) :
    1≤numerator v/((q:ℝ)*x 3) := by
  obtain ⟨k,hk,hxk⟩ := exists_packet χ b T Δ M v e _ hx
  have hcenter : 2≤physicalX q v k := le_of_not_gt (Finset.mem_filter.mp hk).2
  have hbound := (support_physicalX (q:=q) v hxk).1
  linarith

/-- Smooth whole-profile decomposition, retaining the boundary Xcenter=2 in the large part. -/
lemma decomposition {q : ℕ}(χ : DirichletCharacter ℂ q)(b : Bool)(T Δ : ℝ)(M K : ℕ)
    (hK : ∀i,4*((AdmissibleShortHFullFamily.cutoffs q T M i:ℝ)+1)≤(2:ℝ)^K)
    (v : DyadicTailSummation.Index)(e : Signs) :
    profile χ b T Δ M v e (small q K v)+profile χ b T Δ M v e (large q K v)=
      AdmissibleShortHFullFamily.profile χ b T Δ M v e := by
  unfold profile small large
  rw [Finset.sum_filter_add_sum_filter_not]
  exact AdmissibleShortPhysicalProfile.sum_profile χ b T Δ M K hK v e

lemma series_decomposition {q : ℕ}[NeZero q](χ : DirichletCharacter ℂ q)(b : Bool)(T Δ : ℝ)(M K : ℕ)
    (v : DyadicTailSummation.Index)(e : Signs) :
    (∑k∈packets 4 K,AdmissibleShortPhysicalSpectrum.series χ b T Δ M v e k)=
      (∑k∈small q K v,AdmissibleShortPhysicalSpectrum.series χ b T Δ M v e k)+
        ∑k∈large q K v,AdmissibleShortPhysicalSpectrum.series χ b T Δ M v e k := by
  exact (Finset.sum_filter_add_sum_filter_not _ _ _).symm

/-- The actual finiteNEW splits into the original zero residual and the two original H branches. -/
lemma finite_eq {q : ℕ}[NeZero q](χ : DirichletCharacter ℂ q)(hχ : χ.IsPrimitive)
    (b : Bool)(T : ℝ){Δ : ℝ}(hΔ : 0<Δ)(M K : ℕ)(hQ : 0≤(q:ℝ)*T)
    (hK : ∀i,4*((AdmissibleShortHFullFamily.cutoffs q T M i:ℝ)+1)≤(2:ℝ)^K) :
    AdmissibleShortFiniteRestriction.finite χ b T Δ M=AdmissibleShortHFullFamily.zeroResidual χ b T Δ M+
      ∑v∈AdmissibleShortDyadicWindow.good ((q:ℝ)*T),∑e : Signs,
        ((∑k∈small q K v,AdmissibleShortPhysicalSpectrum.series χ b T Δ M v e k)+
          ∑k∈large q K v,AdmissibleShortPhysicalSpectrum.series χ b T Δ M v e k) := by
  rw [AdmissibleShortPhysicalSpectrum.finite_eq χ hχ b T hΔ M K hQ hK]
  simp_rw [series_decomposition]

end DirichletWeylBound.AdmissibleShortSmallXProfile
