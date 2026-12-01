module

public import LeanEval.DirichletWeyl.WeylBoundDraft.OriginalCuspidalEigenbasis
public import Mathlib.Analysis.InnerProductSpace.Spectrum

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.OriginalCuspidalEigenspace
open Complex CompactQuotientL2 EffectiveNebentypus AutomorphicLaplacian
open Module.End
variable {q : ℕ} [NeZero q]

/-- Canonical literal original R1 restriction, using proved invariance. -/
def resolvent (χ : DirichletCharacter ℂ q) : CuspidalZeroModeClosed.closedSubmodule χ →L[ℂ]
    CuspidalZeroModeClosed.closedSubmodule χ :=
  OriginalCuspidalResolvent.restriction χ (OriginalCuspidalInvariance.resolvent_one χ)

/-- Original cusp Laplacian spectral subspace, expressed through its injective resolvent. -/
def space (χ : DirichletCharacter ℂ q) (lam : ℝ) :
    Submodule ℂ (CuspidalZeroModeClosed.closedSubmodule χ) :=
  eigenspace (resolvent χ).toLinearMap (((lam+1)⁻¹:ℝ):ℂ)

lemma compact (χ : DirichletCharacter ℂ q) : IsCompactOperator (resolvent χ) :=
  OriginalCuspidalResolvent.compact χ (OriginalCuspidalInvariance.resolvent_one χ)

/-- Finite multiplicity of every original nonnegative cusp Laplacian eigenvalue. -/
theorem finiteDimensional (χ : DirichletCharacter ℂ q) {lam : ℝ} (hlam : 0≤lam) :
    FiniteDimensional ℂ (space χ lam) := by
  apply ContinuousLinearMap.finite_dimensional_eigenspace (compact χ)
  exact Complex.ofReal_ne_zero.mpr (inv_ne_zero (by linarith))

lemma mem_iff_resolvent (χ : DirichletCharacter ℂ q) (lam : ℝ)
    (f : CuspidalZeroModeClosed.closedSubmodule χ) :
    f∈space χ lam ↔ baseResolvent (character χ) (norm_character χ) f.val=
      (((lam+1)⁻¹:ℝ):ℂ) • f.val := by
  rw [space,mem_eigenspace_iff]
  change (resolvent χ f=(((lam+1)⁻¹:ℝ):ℂ) • f) ↔ _
  exact Subtype.ext_iff

/-- Exact equivalence with the unchanged original unbounded Laplacian domain and equation. -/
theorem mem_iff (χ : DirichletCharacter ℂ q) {lam : ℝ} (hlam : 0≤lam)
    (f : CuspidalZeroModeClosed.closedSubmodule χ) :
    f∈space χ lam ↔ ∃hd : f.val∈Domain (character χ) (norm_character χ),
      laplacian (character χ) (norm_character χ) ⟨f.val,hd⟩=(lam:ℂ) • f.val := by
  rw [mem_iff_resolvent]
  have hp : lam+1≠0 := by linarith
  have hpC : (lam:ℂ)+1≠0 := by exact_mod_cast hp
  constructor
  · intro hf
    obtain ⟨hd,he⟩ := OriginalLaplacianEigenvector.transfer (character χ) (norm_character χ)
      f.val ((lam+1)⁻¹) (inv_ne_zero hp) hf
    refine ⟨hd,?_⟩
    simpa only [inv_inv,add_sub_cancel_right] using he
  · rintro ⟨hd,he⟩
    have h := AutomorphicLaplacianResolvent.resolvent_left_inverse (character χ)
      (norm_character χ) 1 zero_lt_one ⟨f.val,hd⟩
    rw [he,Complex.ofReal_one,← add_smul,map_smul] at h
    change ((lam:ℂ)+1) • baseResolvent (character χ) (norm_character χ) f.val=f.val at h
    apply_fun (fun z => (((lam:ℂ)+1)⁻¹) • z) at h
    simpa only [smul_smul,inv_mul_cancel₀ hpC,one_smul,Complex.ofReal_inv,
      Complex.ofReal_add,Complex.ofReal_one] using h

/-- Any actual bounded map commuting with the original restricted resolvent preserves these spaces. -/
theorem map_mem_of_commute (χ : DirichletCharacter ℂ q) (lam : ℝ)
    (B : CuspidalZeroModeClosed.closedSubmodule χ →L[ℂ] CuspidalZeroModeClosed.closedSubmodule χ)
    (hB : (resolvent χ).comp B=B.comp (resolvent χ))
    (f : CuspidalZeroModeClosed.closedSubmodule χ) (hf : f∈space χ lam) : B f∈space χ lam := by
  rw [space,mem_eigenspace_iff] at hf ⊢
  change resolvent χ (B f)=(((lam+1)⁻¹:ℝ):ℂ) • B f
  change resolvent χ f=(((lam+1)⁻¹:ℝ):ℂ) • f at hf
  have h := congrArg (fun C : _ →L[ℂ] _ => C f) hB
  simpa only [ContinuousLinearMap.comp_apply,hf,map_smul] using h

end DirichletWeylBound.OriginalCuspidalEigenspace
