module
public import Mathlib.Analysis.InnerProductSpace.l2Space

set_option maxSynthPendingDepth 3

@[expose] public section
noncomputable section
namespace DirichletWeylBound.OrthogonalFiniteAssembly
open Submodule
variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- Combining finite orthonormal bases of a dense orthogonal family gives a genuine Hilbert basis. -/
theorem exists_basis (V : ι → Submodule ℂ E) {κ : ι → Type*} [∀ i, Fintype (κ i)]
    (b : ∀ i, OrthonormalBasis (κ i) ℂ (V i))
    (ho : OrthogonalFamily ℂ (fun i => V i) (fun i => (V i).subtypeₗᵢ))
    (hd : (iSup V).topologicalClosure = ⊤) :
    ∃ e : HilbertBasis (Σ i, κ i) ℂ E, ∀ i, e i = (b i.1 i.2 : E) := by
  classical
  let v : (Σ i, κ i) → E := fun i => b i.1 i.2
  have hv : Orthonormal ℂ v := ho.orthonormal_sigma_orthonormal (fun i => (b i).orthonormal)
  have hs : span ℂ (Set.range v) = iSup V := by
    apply le_antisymm
    · apply span_le.mpr
      rintro x ⟨i,rfl⟩
      exact mem_iSup_of_mem i.1 (b i.1 i.2).property
    · apply iSup_le
      intro i
      calc
        V i = (span ℂ (Set.range (b i))).map (V i).subtype := by
          rw [← OrthonormalBasis.coe_toBasis,(b i).toBasis.span_eq,map_subtype_top]
        _ ≤ span ℂ (Set.range v) := by
          rw [map_span]
          apply span_mono
          rintro x ⟨y,⟨j,rfl⟩,rfl⟩
          exact ⟨⟨i,j⟩,rfl⟩
  have hspan : ⊤ ≤ (span ℂ (Set.range v)).topologicalClosure := by rw [hs,hd]
  refine ⟨HilbertBasis.mk hv hspan,?_⟩
  intro i
  exact congrFun (HilbertBasis.coe_mk hv hspan) i

end DirichletWeylBound.OrthogonalFiniteAssembly
