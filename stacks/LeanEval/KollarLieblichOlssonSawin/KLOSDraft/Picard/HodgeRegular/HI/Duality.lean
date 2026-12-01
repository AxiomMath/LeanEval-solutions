module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.HodgeRegular.HI.Basic
public import StacksFrontier.AlgebraicGeometry.Duality.GorensteinSchemes.Regular
public import StacksFrontier.AlgebraicGeometry.Curves.InseparableGenusChangeCurveDimension

set_option maxSynthPendingDepth 3

/-!
# Serre duality in usable form on a regular proper surface (leaf (2) of cluster `HI`)

`h²(D^{⊗n}) = h⁰(ω ⊗ D^{⊗ -n})`, from `Stacks.Duality.serrePairing_isPerfPair` (Tag 0FW0) with
`E = D^{⊗ n}`, `i = 0`, `j = 2`.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Classical

universe u

attribute [local instance 100000] HasDerivedCategory.standard

namespace KLOS.HI

variable {k : Type u} [Field k] {Y : Scheme.{u}} {g : Y ⟶ Spec (.of k)}

/-- `tw D n` is finite locally free. -/
theorem isFiniteLocallyFree_tw [IsLocallyNoetherian Y] (D : Y.Modules)
    [SheafOfModules.IsInvertible Y.presheaf Y.ringCatSheaf.2 D] (n : ℤ) :
    SheafOfModules.IsFiniteLocallyFree.{u, u, u} (tw D n) :=
  haveI := Stacks.SheafRankOne.isFiniteLocallyFreeOfRank_one_of_isInvertible_scheme Y (tw D n)
  SheafOfModules.IsFiniteLocallyFreeOfRank.isFiniteLocallyFree (tw D n) 1

/-- Comparison `Hⁱ(Y, F)` (derived-category model) with `cohomologyOverField`. -/
theorem nonempty_linearEquiv_cohomology (g : Y ⟶ Spec (.of k)) (F : Y.Modules) (m : ℕ) :
    Nonempty (cohomologyOverField k g F m ≃ₗ[k] Stacks.Duality.sheafCohomology g F m) := by
  open Stacks.Duality in
  let e₁ := ((cohomologyBridge g m).app (singleModule F)).toLinearEquiv
  let e₂ := ((@DerivedCategory.homologyFunctor (ModuleCat.{u} k) _ _ ModuleCat.hasDerivedCategory
    (m : ℤ)).mapIso ((@derivedGlobalSectionsOver k _ Y g (Scheme.Modules.hasDerivedCategory Y)
      ModuleCat.hasDerivedCategory).mapIso
      ((Scheme.Modules.derivedModelEquivCompQIso Y).app
        ((CochainComplex.singleFunctor Y.Modules 0).obj F)))).toLinearEquiv
  let e₃ := (cohomologyOverFieldLinearEquivDerivedCohomologyOverField k g F m).symm
  exact ⟨(e₁.trans (e₂.trans e₃)).symm⟩

theorem equidimensional_of_integral [IsIntegral Y] : TopologicalSpace.Equidimensional Y :=
  TopologicalSpace.Equidimensional.of_preirreducibleSpace Y

theorem isCoherent_tw [IsLocallyNoetherian Y] (D : Y.Modules)
    [SheafOfModules.IsInvertible Y.presheaf Y.ringCatSheaf.2 D] (n : ℤ) :
    (tw D n).IsCoherent :=
  Stacks.AlgebraicGeometry.CoherentKernel.isCoherent_of_isInvertible Y (tw D n)

theorem h2_eq_h0_dualizing' [IsProper g] [IsIntegral Y] [IsNoetherian Y]
    (hreg : IsRegular Y) (hdim : topologicalKrullDim Y = 2)
    (ω : Y.Modules) [SheafOfModules.IsInvertible Y.presheaf Y.ringCatSheaf.2 ω]
    (hω : ω = Stacks.Duality.dualizingModule g)
    (D : Y.Modules) [SheafOfModules.IsInvertible Y.presheaf Y.ringCatSheaf.2 D] (n : ℤ) :
    hh g (tw D n) 2 = hh g (Stacks.Duality.tensorModule ω (Stacks.Duality.dualModule (tw D n))) 0 := by
  have hCM := AlgebraicGeometry.isCohenMacaulay_of_isRegular hreg
  have hE := isFiniteLocallyFree_tw D n
  have hperf := Stacks.Duality.serrePairing_isPerfPair g hCM equidimensional_of_integral 2
    (by rw [hdim]; rfl) (tw D n) hE 0 2 (by norm_num)
  have := isCoherent_tw D n
  have hfd := Stacks.Duality.finiteDimensional_sheafCohomology g (tw D n) 2
  have hb := hperf.bijective_left
  have e1 := LinearEquiv.ofBijective _ hb
  have h1 : Module.finrank k (Stacks.Duality.sheafCohomology g
      (Stacks.Duality.tensorModule (Stacks.Duality.dualizingModule g)
        (Stacks.Duality.dualModule (tw D n))) 0) =
      Module.finrank k (Stacks.Duality.sheafCohomology g (tw D n) 2) := by
    rw [e1.finrank_eq]
    exact Subspace.dual_finrank_eq
  obtain ⟨a⟩ := nonempty_linearEquiv_cohomology g (tw D n) 2
  obtain ⟨c⟩ := nonempty_linearEquiv_cohomology g
    (Stacks.Duality.tensorModule ω (Stacks.Duality.dualModule (tw D n))) 0
  simp only [Nat.cast_ofNat, Nat.cast_zero] at a c
  unfold hh
  rw [a.finrank_eq, ← h1, c.finrank_eq, hω]
  rfl

end KLOS.HI

end
