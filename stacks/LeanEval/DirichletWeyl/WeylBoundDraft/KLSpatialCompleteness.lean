module

public import LeanEval.DirichletWeyl.WeylBoundDraft.KLLaplacePolynomial

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.KLHilbertIsometry
open Complex Set MeasureTheory PositiveWeightedL2Core KLHilbertMeasures

lemma isClosed_range_embedding : IsClosed (Set.range embedding) :=
  embedding.isometry.isClosedEmbedding.isClosed_range

/-- Every actual compact spatial packet belongs to the closed synthesis range. -/
lemma toLp_mem_range_embedding (g : core) : toLp spatial g∈Set.range embedding := by
  rw [←isClosed_range_embedding.closure_eq,Metric.mem_closure_iff]
  intro ε hε
  have hpos : 0<‖KLLaplacePolynomial.basis 0‖+1 := by positivity
  obtain ⟨H,hH⟩ := KLLaplacePolynomial.approximation g (div_pos hε hpos)
  refine ⟨embedding H,⟨H,rfl⟩,?_⟩
  rw [dist_comm,dist_eq_norm]
  apply hH.trans_lt
  have he : ε/(‖KLLaplacePolynomial.basis 0‖+1)*(‖KLLaplacePolynomial.basis 0‖+1)=ε := div_mul_cancel₀ _ hpos.ne'
  nlinarith [div_pos hε hpos]

/-- Genuine spatial completeness for the original dx/x and (2/pi²)t sinh(pi t) measures. -/
theorem embedding_surjective : Function.Surjective embedding := by
  intro F
  exact dense_spatial.induction_on F isClosed_range_embedding toLp_mem_range_embedding

/-- Full spatial inversion, strengthening the previously proved S*S=1 to SS*=1. -/
theorem embedding_forward (F : Hspace) : embedding (forward F)=F := by
  obtain ⟨H,rfl⟩ := embedding_surjective F
  rw [forward_embedding]

theorem norm_forward (F : Hspace) : ‖forward F‖=‖F‖ := by
  rw [←embedding.norm_map,embedding_forward]

theorem inner_forward (F G : Hspace) : inner ℂ (forward F) (forward G)=inner ℂ F G := by
  rw [←embedding.inner_map_map,embedding_forward,embedding_forward]

/-- The actual KL transform as a surjective complex Hilbert isometry. -/
def unitary : Hspec ≃ₗᵢ[ℂ] Hspace := LinearIsometryEquiv.ofSurjective embedding embedding_surjective

end DirichletWeylBound.KLHilbertIsometry
