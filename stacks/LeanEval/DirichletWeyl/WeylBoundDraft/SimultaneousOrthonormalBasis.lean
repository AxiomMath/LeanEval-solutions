module
import Mathlib.Analysis.InnerProductSpace.JointEigenspace
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib

set_option maxSynthPendingDepth 3

@[expose] public section
noncomputable section
namespace DirichletWeylBound.SimultaneousOrthonormalBasis
open Module.End
variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]

/-- An arbitrary commuting symmetric family has a common orthonormal eigenbasis with real eigenvalues. -/
theorem exists_basis (T : ι → E →ₗ[ℂ] E) (hT : ∀ i, (T i).IsSymmetric)
    (hC : ∀ i j, Commute (T i) (T j)) :
    ∃ b : OrthonormalBasis (Fin (Module.finrank ℂ E)) ℂ E,
      ∃ μ : ι → Fin (Module.finrank ℂ E) → ℝ, ∀ i j, T i (b j) = (μ i j:ℂ) • b j := by
  classical
  let V : (ι → ℂ) → Submodule ℂ E := fun α => ⨅ j, eigenspace (T j) (α j)
  have ho := LinearMap.IsSymmetric.orthogonalFamily_iInf_eigenspaces hT
  let J := {α : ι → ℂ // V α ≠ ⊥}
  let : Fintype J := ho.independent.fintypeNeBotOfFiniteDimensional
  have ho' : OrthogonalFamily ℂ (fun α : J => V α.val) (fun α => (V α.val).subtypeₗᵢ) :=
    ho.comp Subtype.val_injective
  have hd : DirectSum.IsInternal (fun α : J => V α.val) := by
    apply ho'.isInternal_iff.mpr
    rw [Submodule.orthogonal_eq_bot_iff]
    change (⨆ α : {α : ι → ℂ // V α ≠ ⊥}, V α.val) = ⊤
    rw [iSup_ne_bot_subtype]
    exact LinearMap.IsSymmetric.iSup_iInf_eq_top_of_commute hT (fun i j _ => hC i j)
  let b := hd.subordinateOrthonormalBasis rfl ho'
  let γ := fun j => hd.subordinateOrthonormalBasisIndex rfl j ho'
  refine ⟨b,fun i j => ((γ j).val i).re,?_⟩
  intro i j
  have hm : b j ∈ eigenspace (T i) ((γ j).val i) :=
    (Submodule.mem_iInf _).mp (hd.subordinateOrthonormalBasis_subordinate rfl j ho') i
  have he : HasEigenvector (T i) ((γ j).val i) (b j) := ⟨hm,b.toBasis.ne_zero j⟩
  have hr : (((γ j).val i).re:ℂ) = (γ j).val i := by
    rw [← Complex.conj_eq_iff_re]
    exact (hT i).conj_eigenvalue_eq_self (hasEigenvalue_of_hasEigenvector he)
  rw [hr]
  exact mem_eigenspace_iff.mp hm

end DirichletWeylBound.SimultaneousOrthonormalBasis
