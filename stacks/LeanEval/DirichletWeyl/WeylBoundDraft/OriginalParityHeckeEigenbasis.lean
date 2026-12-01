module

public import LeanEval.DirichletWeyl.WeylBoundDraft.OriginalFiniteParityHeckeBasis
public import LeanEval.DirichletWeyl.WeylBoundDraft.OriginalPrimeHeckeReflection
public import LeanEval.DirichletWeyl.WeylBoundDraft.OriginalHeckeSpectralDecomposition
public import LeanEval.DirichletWeyl.WeylBoundDraft.OrthogonalFiniteAssembly

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.OriginalParityHeckeEigenbasis
open OriginalNormalizedHecke OriginalCuspidalEigenspace OriginalFiniteHeckeBasis
open CuspidalZeroModeClosed EffectiveNebentypus AutomorphicLaplacian
variable {q : ℕ} [NeZero q]

/-- The checked original reflection/Hecke producer discharges the exact finite-family prerequisite. -/
lemma reflection_commutes (χ : DirichletCharacter ℂ q) : OriginalFiniteParityHeckeBasis.ReflectionCommutes χ := by
  intro p
  apply ContinuousLinearMap.ext
  intro f
  apply Subtype.ext
  change OriginalReflection.operator χ (χ (p.val:ZMod q) • PrimeHeckeL2.operator p.val p.property.2 χ f.val) =
    χ (p.val:ZMod q) • PrimeHeckeL2.operator p.val p.property.2 χ (OriginalReflection.operator χ f.val)
  rw [map_smul,OriginalPrimeHeckeReflection.operator_apply_commute]

/-- The genuine original cusp Hilbert space has a simultaneous original Laplacian/normalized prime-Hecke
orthonormal eigenbasis with real Hecke eigenvalues, actual reflection parity ±1 and finite original spectral multiplicities. -/
theorem exists_basis (χ : DirichletCharacter ℂ q) :
    ∃ (ι : Type) (e : HilbertBasis ι ℂ (closedSubmodule χ)) (lam : ι → ℝ)
      (μ : OriginalNormalizedHecke.Prime q → ι → ℝ) (parity : ι → ℝ),
      (∀ i, 0 ≤ lam i ∧ ∃ hd : (e i).val ∈ Domain (character χ) (norm_character χ),
        laplacian (character χ) (norm_character χ) ⟨(e i).val,hd⟩ = (lam i:ℂ) • (e i).val) ∧
      (∀ p i, χ (p.val : ZMod q) • PrimeHeckeL2.operator p.val p.property.2 χ (e i).val =
        (μ p i:ℂ) • (e i).val) ∧
      (∀ i, parity i = 1 ∨ parity i = -1) ∧
      (∀ i, OriginalReflection.operator χ (e i).val = (parity i:ℂ) • (e i).val) ∧
      ∀ L : ℝ, 0 ≤ L → Finite {i : ι // lam i = L} := by
  classical
  choose b μ parity hμ hpar hsign using (fun L : NNReal =>
    OriginalFiniteParityHeckeBasis.exists_basis χ (reflection_commutes χ) L)
  obtain ⟨e,he⟩ := OrthogonalFiniteAssembly.exists_basis (fun L : NNReal => space χ L) b
    (OriginalHeckeSpectralDecomposition.orthogonal χ) (OriginalHeckeSpectralDecomposition.dense χ)
  let lam : (Σ L : NNReal, Fin (Module.finrank ℂ (space χ L))) → ℝ := fun i => i.1
  have hL : ∀ i, 0 ≤ lam i ∧ ∃ hd : (e i).val ∈ Domain (character χ) (norm_character χ),
      laplacian (character χ) (norm_character χ) ⟨(e i).val,hd⟩ = (lam i:ℂ) • (e i).val := by
    intro i
    refine ⟨i.1.property,(mem_iff χ i.1.property (e i)).mp ?_⟩
    rw [he]
    exact (b i.1 i.2).property
  refine ⟨_,e,lam,fun p i => μ i.1 p i.2,fun i => parity i.1 i.2,hL,?_,?_,?_,?_⟩
  · intro p i
    have hh := congrArg (fun x : closedSubmodule χ => x.val) (hμ i.1 p i.2)
    simpa only [he,OriginalNormalizedHecke.operator_val,OriginalPrimeHecke.twisted,
      smul_apply,SetLike.val_smul] using hh
  · intro i
    exact hsign i.1 i.2
  · intro i
    have hh := congrArg (fun x : closedSubmodule χ => x.val) (hpar i.1 i.2)
    simpa only [he,ReflectionEigenspace.restricted_value,SetLike.val_smul] using hh
  · intro L hLpos
    let L0 : NNReal := ⟨L,hLpos⟩
    let ef : {i : (Σ L : NNReal, Fin (Module.finrank ℂ (space χ L))) // lam i = L} ≃
        Fin (Module.finrank ℂ (space χ L0)) :=
      (Equiv.subtypeEquivRight (fun i => (Subtype.ext_iff).symm)).trans (Equiv.sigmaSubtype L0)
    exact Finite.of_equiv _ ef.symm

end DirichletWeylBound.OriginalParityHeckeEigenbasis
