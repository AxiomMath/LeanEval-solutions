module
import Mathlib.Analysis.InnerProductSpace.Spectrum
public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.Analysis.InnerProductSpace.l2Space

set_option maxSynthPendingDepth 3

@[expose] public section
noncomputable section
namespace DirichletWeylBound.CompactInjectiveEigenbasis
open Module.End
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (T : H →L[ℂ] H) (hcomp : IsCompactOperator T) (hinj : Function.Injective T)

include hcomp hinj

/-- Injectivity removes the possibly infinite-dimensional zero eigenspace. -/
theorem finite_eigenspace (μ : ℂ) : FiniteDimensional ℂ (eigenspace T.toLinearMap μ) := by
  by_cases hμ : μ = 0
  · subst μ
    rw [eigenspace_zero, T.ker_eq_bot.mpr hinj]
    infer_instance
  · exact T.finite_dimensional_eigenspace hcomp μ hμ

/-- Assemble finite eigenspace bases using compact spectral completeness. -/
theorem exists_basis (hsym : T.IsSymmetric) :
    ∃ (ι : Type) (b : HilbertBasis ι ℂ H) (μ : ι → ℂ),
      ∀ i, T (b i) = μ i • b i := by
  let (μ : ℂ) : FiniteDimensional ℂ (eigenspace T.toLinearMap μ) :=
    finite_eigenspace T hcomp hinj μ
  let B := fun μ : ℂ => stdOrthonormalBasis ℂ (eigenspace T.toLinearMap μ)
  let ι := Σ μ : ℂ, Fin (Module.finrank ℂ (eigenspace T.toLinearMap μ))
  let v : ι → H := fun i => (B i.1 i.2).val
  have hv : Orthonormal ℂ v :=
    hsym.orthogonalFamily_eigenspaces.orthonormal_sigma_orthonormal (fun μ => (B μ).orthonormal)
  have hspan : (⨆ μ : ℂ, eigenspace T.toLinearMap μ) ≤ Submodule.span ℂ (Set.range v) := by
    apply iSup_le
    intro μ x hx
    let y : eigenspace T.toLinearMap μ := ⟨x, hx⟩
    have hy := congrArg Subtype.val ((B μ).toBasis.sum_repr y)
    simp only [Submodule.coe_sum, Submodule.coe_smul, OrthonormalBasis.coe_toBasis] at hy
    change (∑ i, (B μ).toBasis.repr y i • (B μ i).val) = x at hy
    rw [← hy]
    apply Submodule.sum_mem
    intro i _
    apply Submodule.smul_mem
    exact Submodule.subset_span ⟨⟨μ,i⟩, rfl⟩
  have horth : (Submodule.span ℂ (Set.range v))ᗮ = ⊥ := by
    apply le_antisymm _ bot_le
    exact (Submodule.orthogonal_le hspan).trans
      (T.orthogonalComplement_iSup_eigenspaces_eq_bot hcomp hsym).le
  refine ⟨ι, HilbertBasis.mkOfOrthogonalEqBot hv horth, fun i => i.1, ?_⟩
  intro i
  simp only [HilbertBasis.coe_mkOfOrthogonalEqBot]
  exact mem_eigenspace_iff.mp (B i.1 i.2).property

end DirichletWeylBound.CompactInjectiveEigenbasis
