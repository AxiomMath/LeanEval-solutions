module

public import LeanEval.DirichletWeyl.WeylBoundDraft.OriginalCuspidalEigenspace

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.OriginalHeckeSpectralDecomposition
open OriginalCuspidalEigenspace CuspidalZeroModeClosed Submodule
variable {q : ℕ} [NeZero q]

/-- Distinct actual nonnegative Laplacian eigenspaces are orthogonal through the genuine R1 resolvent. -/
theorem orthogonal (χ : DirichletCharacter ℂ q) :
    OrthogonalFamily ℂ (fun L : NNReal => space χ L) (fun L => (space χ L).subtypeₗᵢ) := by
  have hi : Function.Injective (fun L : NNReal => ((((L:ℝ)+1)⁻¹:ℝ):ℂ)) := by
    intro L M h
    apply Subtype.ext
    exact add_right_cancel (inv_injective (Complex.ofReal_injective h))
  exact (OriginalCuspidalResolvent.symmetric χ (OriginalCuspidalInvariance.resolvent_one χ)).orthogonalFamily_eigenspaces.comp hi

/-- The actual nonnegative original Laplacian eigenspaces have dense span in the original cusp space. -/
theorem dense (χ : DirichletCharacter ℂ q) :
    (⨆ L : NNReal, space χ L).topologicalClosure = ⊤ := by
  obtain ⟨ι,e,lam,he⟩ := OriginalCuspidalEigenbasis.exists_basis χ
  apply top_unique
  apply le_trans e.dense_span.ge
  apply Submodule.topologicalClosure_mono
  apply span_le.mpr
  rintro x ⟨i,rfl⟩
  exact mem_iSup_of_mem (⟨lam i,(he i).1⟩:NNReal) ((mem_iff χ (he i).1 _).mpr (he i).2)

end DirichletWeylBound.OriginalHeckeSpectralDecomposition
