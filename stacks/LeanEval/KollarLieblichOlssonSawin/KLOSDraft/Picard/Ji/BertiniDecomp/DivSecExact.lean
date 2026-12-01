module

public import StacksFrontier.AlgebraicGeometry.Divisors.ZeroSchemeExactSequenceTwist
public import StacksFrontier.AlgebraicGeometry.Divisors.RegularSectionIntegral
public import StacksFrontier.AlgebraicGeometry.ModuleGlobalSections
public import StacksFrontier.AlgebraicGeometry.ChartBaseChange.Basic

set_option maxSynthPendingDepth 3

/-!
# Exactness of sections along a regular zero scheme

Part of the Bertini decomposition. Uses the twisted exact sequence of a regular section
`s` of an invertible sheaf `N`: a global section `t` of `M ⊗ N` whose pullback to the zero scheme of
`s` vanishes is `u ⊗ s` for a global section `u` of `M`.

## Main results
* `KLOS.Ji.unit_app_eq_zero_of_pullbackGlobalSections_eq_zero` : vanishing pullback implies vanishing under the
  pullback–pushforward unit.
* `KLOS.Ji.exists_app_eq_of_pullbackGlobalSections_eq_zero` : the factorisation `t = u ⊗ s` above.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite CategoryTheory.Limits MonoidalCategory

universe u

namespace KLOS.Ji

open Stacks.SheafOfModules (sheafTensorMonoidal) in
local instance schemeModulesMonoidal' (X : Scheme.{u}) : MonoidalCategory X.Modules :=
  sheafTensorMonoidal X.sheaf.obj X.ringCatSheaf.property

/-- If the pullback of a global section vanishes, so does its image under the adjunction unit. -/
theorem unit_app_eq_zero_of_pullbackGlobalSections_eq_zero {C X : Scheme.{u}} (j : C ⟶ X)
    (E : X.Modules) (t : Γ(E, ⊤)) (h : pullbackGlobalSections j E t = 0) :
    ((Scheme.Modules.pullbackPushforwardAdjunction j).unit.app E).app ⊤ t = 0 := by
  unfold pullbackGlobalSections at h
  set B := ((Scheme.Modules.pullback j).obj E).presheaf.map
      (eqToHom (by simp : (⊤ : C.Opens) = j ⁻¹ᵁ ⊤)).op with hB
  have : IsIso B := by
    change IsIso (((Scheme.Modules.pullback j).obj E).presheaf.map (𝟙 (op ⊤)))
    rw [CategoryTheory.Functor.map_id]
    infer_instance
  have hb := ConcreteCategory.bijective_of_isIso B
  exact hb.1 (h.trans (ConcreteCategory.hom B).map_zero.symm)

/-- **Exactness of `Γ` at the middle of the twisted sequence of a regular section**: a section `t`
of `M ⊗ N` restricting to zero on the zero scheme of `s` is `u · s` for a section `u` of `M`. -/
theorem exists_app_eq_of_pullbackGlobalSections_eq_zero {X : Scheme.{u}} (N M : X.Modules)
    [SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property N]
    [SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property M]
    (s : SheafOfModules.sections N)
    (hs : IsRegularSection X.sheaf.obj X.ringCatSheaf.property s)
    (t : Γ(M ⊗ N, ⊤))
    (ht : pullbackGlobalSections (zeroScheme X N (s.eval (op ⊤))).subschemeι (M ⊗ N) t = 0) :
    ∃ u : Γ(M, ⊤), ((ρ_ M).inv ≫ M ◁ N.unitHomEquiv.symm s).app ⊤ u = t := by
  obtain ⟨h, hSE⟩ := shortExact_zeroScheme_twist_of_isRegularSection X N s hs M
  have := hSE.mono_f
  have hex := (hSE.exact.map_of_mono_of_preservesKernel (moduleGlobalSections X)
    inferInstance inferInstance)
  rw [ShortComplex.moduleCat_exact_iff] at hex
  have hg : ((Scheme.Modules.pullbackPushforwardAdjunction
      (zeroScheme X N (s.eval (op ⊤))).subschemeι).unit.app (M ⊗ N)).app ⊤ t = 0 := by
    exact unit_app_eq_zero_of_pullbackGlobalSections_eq_zero _ _ _ ht
  obtain ⟨u, hu⟩ := hex t hg
  exact ⟨u, hu⟩

end KLOS.Ji
