module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.HartshorneProofs.Embed.Topology
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.HartshorneProofs.Embed.VeryAmple
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.HartshorneProofs.Embed.Extend
import StacksFrontier.AlgebraicGeometry.FormalGeometry.SectionRingCone.DegreeOneCover
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.Defs
public import StacksFrontier.AlgebraicGeometry.Ample.Defs

set_option maxSynthPendingDepth 3

/-!
# The geometric core of the embedding: ample + proper gives a closed immersion into `ℙⁿ`

Let `Y` be proper over a field `K`, `L` ample invertible, `s ∈ Γ(Y, L)`.  There are `n` and a
closed immersion `φ : Y ⟶ Proj K[X₀, …, Xₙ]` such that `Z(s) = φ⁻¹(V₊(Xₙ))`.

*Proof (not yet formalized).*  Some power `L^e` is very ample (Stacks 01VS, 0B5N;
`Stacks.AmpleProjectiveImmersion.HasImmersionTwistOver`), i.e. there are generating sections
`t₀, …, t_m` of `L^e` defining an immersion `Y → ℙ^m_K`, closed as `Y` is proper.  The sections
`(t₀, …, t_m, s^e)` of `L^e` generate it and define `φ : Y → ℙ^{m+1}_K` (Stacks 01NE) whose
composite with the linear projection `ℙ^{m+1} ⇢ ℙ^m` (defined on the image of `φ`, as the `tᵢ`
generate) is the immersion; hence `φ` is an immersion (Stacks 07RK), closed by properness.
`φ^*(x_{m+1}) = s^e`, so `φ⁻¹(V₊(x_{m+1})) = Z(s^e) = Z(s)` (`support_zeroScheme_sectionPowTensorPow`).
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Stacks.Chow Stacks.Ample

universe u

namespace KLOS.Bertini.Hartshorne.Embed

attribute [local instance] MvPolynomial.gradedAlgebra

open PN

section Monoidal

attribute [local instance] Stacks.SheafOfModules.monoidalCategoryPresheafOfModules
  Stacks.SheafOfModules.symmetricCategoryPresheafOfModules
  Stacks.SheafInternalHom.isMonoidal_localIso
  Stacks.SheafInternalHom.isLocalization_sheafify Stacks.SheafInternalHom.monoidalCategory
  Stacks.SheafInternalHom.sheafifyMonoidal Stacks.SheafInternalHom.braidedCategory
  Stacks.SheafInternalHom.schemeMonoidalCategory
  Stacks.SectionRingGeometric.schemeBraidedCategory
  Stacks.SectionRingGeometric.schemePreadditive
  Stacks.SectionRingGeometric.schemeTensorRightAdditive

/-- **Geometric core.** A proper `K`-scheme with an ample invertible sheaf `L` and a global section
`s` of `L` admits a closed immersion into some `ℙⁿ_K = Proj K[X₀..Xₙ]` under which `Z(s)` is the
preimage of the hyperplane `V₊(Xₙ)`. -/
theorem exists_closedImmersion_hyperplane {K : Type u} [Field K] {Y : Scheme.{u}}
    (g : Y ⟶ Spec (.of K)) [IsProper g] {L : Y.Modules} [IsInvertibleModule Y L]
    (hL : Scheme.Modules.IsAmple Y L) (s : Γ(L, ⊤)) :
    ∃ (n : ℕ) (φ : Y ⟶ Proj (Stacks.AlgebraicGeometry.ProjPolyChart.polyGrading K n)),
      IsClosedImmersion φ ∧
      ∀ y : Y, y ∈ (zeroSchemeOfSection Y L s).support ↔
        φ.base y ∈ projZeroLocus K (n + 1) (Ideal.span {MvPolynomial.X (Fin.last n)}) := by
  obtain ⟨e, n, i, he, hi, hover, ⟨ψ⟩⟩ := exists_closedImmersion_projectiveSpace_pow g hL
  have hLs : Stacks.Ample.IsAmple Y L := (Stacks.PowerFamilyBridge.modulesIsAmple_iff_isAmple Y L).mp hL
  have := hi
  obtain ⟨m, φ, hφ, hZ⟩ := exists_closedImmersion_hyperplane_of_veryAmple g i hover ψ
    (Stacks.Algebraization.SectionRingCone.sectionPowTensorPow L s e)
  refine ⟨m, φ, hφ, fun y => ?_⟩
  rw [← hZ y]
  have := Stacks.Algebraization.SectionRingCone.support_zeroScheme_sectionPowTensorPow L s he
  have h2 : ((zeroSchemeOfSection Y (tensorPowModule Y L (e : ℤ))
      (Stacks.Algebraization.SectionRingCone.sectionPowTensorPow L s e)).support : Set Y) =
      ((zeroSchemeOfSection Y L s).support : Set Y) := congrArg _ this
  exact (Set.ext_iff.1 h2 y).symm

end Monoidal

end KLOS.Bertini.Hartshorne.Embed

end
