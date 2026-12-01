module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.LinearSystems.SheafODLocPrinc
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.LinearSystems.SheafODModel
public import StacksFrontier.AlgebraicGeometry.AmpleFibreNeighbourhood.FibreImmersion
public import StacksFrontier.AlgebraicGeometry.Variety.Bertini.AmbientImmersion
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.LinearSystems.SheafODTensor
public import StacksFrontier.AlgebraicGeometry.RelativeVeryAmple.TensorPower

set_option maxSynthPendingDepth 3

/-!
# Auxiliary lemmas for `KLOS.exists_veryAmpleModel`

* `exists_sheafModel_tensorPow` : the `SheafModel`s of `m • D` are the tensor powers of that of `D`
  (to be supplied by W-ample-fd; stated here as the exact input needed).
* `immersion_of_span` : adding sections to a generating family giving an immersion.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry KLOS.LeanEvalDefs
  Stacks.Ample Stacks.ProjectiveFromSections

universe u

namespace KLOS.VeryAmpleAux

variable {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X] {κ : Type u} [Field κ]
  [Algebra κ X.functionField]

/-- A `SheafModel` of an ample divisor has a locally principal divisor (as `M ≅ 𝒪(D)` is
invertible). -/
theorem isLocPrincipal_of_sheafModel (hnorm : IsNormalScheme X) {S : KStr X κ} {D : Div X}
    (Mo : SheafModel S D) :
    haveI := isNormal_of_isNormalScheme hnorm
    D.IsLocPrincipal := by
  haveI := isNormal_of_isNormalScheme hnorm
  exact Mo.isLocPrincipal

/-- Tensor-power compatibility of the models `𝒪(m D) ≅ 𝒪(D)^{⊗ m}`, via the canonical sheaf
`KLOS.OD`. -/
theorem exists_sheafModel_tensorPow (S : KStr X κ) (hnorm : IsNormalScheme X)
    (hc : IsConstantField X κ) {D : Div X} (hD : IsBasisAmple X D) (Mo : SheafModel S D)
    (m : ℕ) (hm : 1 ≤ m) :
    ∃ Mm : SheafModel S (m • D), Nonempty (tensorPowModule X Mo.M (m : ℤ) ≅ Mm.M) := by
  haveI := isNormal_of_isNormalScheme hnorm
  obtain ⟨Mm⟩ := exists_sheafModel S hnorm hc (hD.smul hm)
  have hLP := hD.isLocPrincipal
  haveI := OD_isInvertibleModule hLP
  obtain ⟨γ⟩ := OD_tensorPow hLP m
  exact ⟨Mm, ⟨(Stacks.RelativeVeryAmple.tensorPowModuleIsoOfIso X Mo.M (OD D) Mo.isoOD m) ≪≫ γ ≪≫ Mm.isoOD.symm⟩⟩

/-- Stacks 0FD5 at the unit ideal: for an ample invertible module on a nonempty proper `κ`-scheme,
for all large `n` the complete linear system `Γ(X, M^{⊗n})` has a basis which generates and gives
an immersion. -/
theorem exists_complete_system_immersion {Y : Scheme.{u}} (g : Y ⟶ Spec (.of κ)) [IsProper g]
    [Nonempty Y] (M : Y.Modules) [IsInvertibleModule Y M] (hM : Stacks.Ample.IsAmple Y M) :
    ∃ n₀ : ℤ, ∀ n : ℤ, n₀ ≤ n → ∃ (p : ℕ)
      (b : Module.Basis (Fin (p + 1)) κ (Stacks.Bertini.globalSections κ g (tensorPowModule Y M n)))
      (hb : GeneratesStalks (fun i => (b i : Γ(tensorPowModule Y M n, ⊤)))),
      IsImmersion (toProjectiveSpaceOver (fun i => (b i : Γ(tensorPowModule Y M n, ⊤))) hb g) := by
  obtain ⟨n₀, h⟩ := Stacks.SectionsVanishingOnSubscheme.exists_bound_isImmersive_ambientFamilyDivisors
    κ g hM
  refine ⟨n₀, fun n hn => ?_⟩
  obtain ⟨p, b, hb, him⟩ := h n hn
  have key := (Stacks.Bertini.FamilyDivisors.isImmersive_iff_isImmersion_toProjectiveSpaceOver
    (Stacks.SectionsVanishingOnSubscheme.ambientFamilyDivisors κ g (L := M) n) b hb).1 him
  exact ⟨p, b, hb, key⟩

end KLOS.VeryAmpleAux

end
