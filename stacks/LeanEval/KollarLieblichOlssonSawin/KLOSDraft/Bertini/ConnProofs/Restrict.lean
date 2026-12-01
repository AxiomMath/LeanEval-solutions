module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.ConnProofs.Topo
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.Defs
public import StacksFrontier.AlgebraicGeometry.Chow.ZeroSchemePullback.CartesianSquare
public import StacksFrontier.AlgebraicGeometry.AmplePullback.Basic
public import StacksFrontier.AlgebraicGeometry.AmpleLimit.Basic

set_option maxSynthPendingDepth 3

/-!
# Restricting sections and zero loci along morphisms
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Limits Stacks.Chow Stacks.Ample

universe u

namespace KLOS.Bertini.Conn

theorem isInvertibleModule_pullback' {X X' : Scheme.{u}} (f : X' ⟶ X) (L : X.Modules)
    [Stacks.Ample.IsInvertibleModule X L] :
    Stacks.Ample.IsInvertibleModule X' ((Scheme.Modules.pullback f).obj L) := by
  have : AlgebraicGeometry.SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property L :=
    ‹Stacks.Ample.IsInvertibleModule X L›
  haveI hinv' : AlgebraicGeometry.SheafOfModules.IsInvertible X'.sheaf.obj
      X'.ringCatSheaf.property ((Scheme.Modules.pullback f).obj L) :=
    Stacks.AlgebraicGeometry.AmpleLimit.algebraicGeometryIsInvertible_pullback f L
  exact hinv'

variable {X X' : Scheme.{u}} (f : X' ⟶ X) (L : X.Modules) [Stacks.Ample.IsInvertibleModule X L]
  (s : Γ(L, ⊤))

instance isInvertibleModule_pullback : Stacks.Ample.IsInvertibleModule X' ((Scheme.Modules.pullback f).obj L) :=
  @isInvertibleModule_pullback' _ _ f L ‹_›

/-- The support of the zero scheme of a pulled-back section is the preimage. -/
theorem support_zeroSchemeOfSection_pullback :
    (zeroSchemeOfSection X' ((Scheme.Modules.pullback f).obj L)
      (AlgebraicGeometry.pullbackGlobalSections f L s)).support =
      f ⁻¹' (zeroSchemeOfSection X L s).support := by
  have : AlgebraicGeometry.SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property L :=
    ‹Stacks.Ample.IsInvertibleModule X L›
  have h := Stacks.Divisors.zeroScheme_pullback f L s
  have h1 := Stacks.Chow.zeroSchemeOfSection_eq_zeroScheme X' ((Scheme.Modules.pullback f).obj L)
    (AlgebraicGeometry.pullbackGlobalSections f L s)
  have h2 := Stacks.Chow.zeroSchemeOfSection_eq_zeroScheme X L s
  rw [h1, h2, h, Scheme.IdealSheafData.support_comap]
  rfl

/-- Ampleness is preserved under pullback along affine morphisms. -/
theorem isAmple_pullback_of_isAffineHom [IsAffineHom f] (hL : Scheme.Modules.IsAmple X L) :
    Scheme.Modules.IsAmple X' ((Scheme.Modules.pullback f).obj L) := by
  have h1 : Stacks.Ample.IsAmple X L := (Stacks.PowerFamilyBridge.modulesIsAmple_iff_isAmple X L).1 hL
  have h2 := Stacks.AmplePullback.isAmple_modulePullback_of_isAffineHom f L h1
  exact (Stacks.PowerFamilyBridge.modulesIsAmple_iff_isAmple _ _).2 h2

/-- Two closed immersions with the same range have homeomorphic sources. -/
def homeoOfRangeEq {A B Y : Scheme.{u}} (a : A ⟶ Y) (b : B ⟶ Y) [IsClosedImmersion a]
    [IsClosedImmersion b] (h : Set.range a = Set.range b) : A ≃ₜ B :=
  (IsClosedImmersion.isClosedEmbedding a).isEmbedding.toHomeomorph.trans
    ((Homeomorph.setCongr h).trans
      (IsClosedImmersion.isClosedEmbedding b).isEmbedding.toHomeomorph.symm)

/-- The zero scheme of the restriction of a section to a closed subscheme `Z` is homeomorphic
to `Z ∩ Z(s)`. -/
theorem nonempty_homeo_zeroScheme_restrict (Z : Scheme.IdealSheafData X) :
    Nonempty ((zeroSchemeOfSection Z.subscheme ((Scheme.Modules.pullback Z.subschemeι).obj L)
      (AlgebraicGeometry.pullbackGlobalSections Z.subschemeι L s)).subscheme ≃ₜ
      (Z ⊔ zeroSchemeOfSection X L s).subscheme) := by
  refine ⟨homeoOfRangeEq ((zeroSchemeOfSection Z.subscheme
    ((Scheme.Modules.pullback Z.subschemeι).obj L)
    (AlgebraicGeometry.pullbackGlobalSections Z.subschemeι L s)).subschemeι ≫ Z.subschemeι)
    (Z ⊔ zeroSchemeOfSection X L s).subschemeι ?_⟩
  have hc : ∀ {A B C : Scheme.{u}} (a : A ⟶ B) (b : B ⟶ C),
      Set.range ⇑(a ≫ b) = ⇑b '' Set.range ⇑a := by
    intro A B C a b
    rw [← Set.range_comp]
    rfl
  rw [hc, Scheme.IdealSheafData.range_subschemeι, Scheme.IdealSheafData.range_subschemeι,
    support_zeroSchemeOfSection_pullback, Scheme.IdealSheafData.support_sup,
    Set.image_preimage_eq_inter_range, Scheme.IdealSheafData.range_subschemeι]
  simp [Set.inter_comm]

end KLOS.Bertini.Conn
