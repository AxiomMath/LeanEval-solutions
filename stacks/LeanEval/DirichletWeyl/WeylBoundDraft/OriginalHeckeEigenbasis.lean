module

public import LeanEval.DirichletWeyl.WeylBoundDraft.OriginalNormalizedHeckeResolvent
public import LeanEval.DirichletWeyl.WeylBoundDraft.OriginalHeckeSpectralDecomposition
public import LeanEval.DirichletWeyl.WeylBoundDraft.OrthogonalFiniteAssembly

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.OriginalHeckeEigenbasis
open OriginalNormalizedHecke OriginalCuspidalEigenspace OriginalFiniteHeckeBasis
open CuspidalZeroModeClosed EffectiveNebentypus AutomorphicLaplacian
variable {q : ℕ} [NeZero q]

/-- The genuine original cusp Hilbert space has a simultaneous original Laplacian/normalized prime-Hecke
orthonormal eigenbasis, with real Hecke eigenvalues and finite original spectral multiplicities. -/
theorem exists_basis (χ : DirichletCharacter ℂ q) :
    ∃ (ι : Type) (e : HilbertBasis ι ℂ (closedSubmodule χ)) (lam : ι → ℝ)
      (μ : OriginalNormalizedHecke.Prime q → ι → ℝ),
      (∀ i, 0 ≤ lam i ∧ ∃ hd : (e i).val ∈ Domain (character χ) (norm_character χ),
        laplacian (character χ) (norm_character χ) ⟨(e i).val,hd⟩ = (lam i:ℂ) • (e i).val) ∧
      (∀ p i, χ (p.val : ZMod q) • PrimeHeckeL2.operator p.val p.property.2 χ (e i).val =
        (μ p i:ℂ) • (e i).val) ∧
      ∀ L : ℝ, 0 ≤ L → Finite {i : ι // lam i = L} := by
  classical
  let hR := OriginalNormalizedHeckeResolvent.commutes χ
  choose b μ hμ using (fun L : NNReal => OriginalFiniteHeckeBasis.exists_basis χ hR L)
  obtain ⟨e,he⟩ := OrthogonalFiniteAssembly.exists_basis (fun L : NNReal => space χ L) b
    (OriginalHeckeSpectralDecomposition.orthogonal χ) (OriginalHeckeSpectralDecomposition.dense χ)
  let lam : (Σ L : NNReal, Fin (Module.finrank ℂ (space χ L))) → ℝ := fun i => i.1
  have hL : ∀ i, 0 ≤ lam i ∧ ∃ hd : (e i).val ∈ Domain (character χ) (norm_character χ),
      laplacian (character χ) (norm_character χ) ⟨(e i).val,hd⟩ = (lam i:ℂ) • (e i).val := by
    intro i
    refine ⟨i.1.property,(mem_iff χ i.1.property (e i)).mp ?_⟩
    rw [he]
    exact (b i.1 i.2).property
  refine ⟨_,e,lam,fun p i => μ i.1 p i.2,hL,?_,?_⟩
  · intro p i
    have hh := congrArg (fun x : closedSubmodule χ => x.val) (hμ i.1 p i.2)
    simpa only [he,OriginalNormalizedHecke.operator_val,OriginalPrimeHecke.twisted,
      smul_apply,SetLike.val_smul] using hh
  · intro L hLpos
    let L0 : NNReal := ⟨L,hLpos⟩
    let ef : {i : (Σ L : NNReal, Fin (Module.finrank ℂ (space χ L))) // lam i = L} ≃
        Fin (Module.finrank ℂ (space χ L0)) :=
      (Equiv.subtypeEquivRight (fun i => (Subtype.ext_iff).symm)).trans (Equiv.sigmaSubtype L0)
    exact Finite.of_equiv _ ef.symm

end DirichletWeylBound.OriginalHeckeEigenbasis
