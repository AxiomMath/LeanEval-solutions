module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Reconstruction.Package.Koszul.ConnBaseChange
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Reconstruction.Package.Koszul.Defs
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Reconstruction.Package.Koszul.Geometry
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Reconstruction.Package.Koszul.Base
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Reconstruction.Package.Koszul.General
public import StacksFrontier.AlgebraicGeometry.AmpleSectionConnected.GeometricallyConnected
public import StacksFrontier.AlgebraicGeometry.Variety.Geometrically.ProperGlobalSections
public import StacksFrontier.AlgebraicGeometry.Divisors.EffectiveCartier.SerreCondition
public import StacksFrontier.AlgebraicGeometry.Divisors.ZeroSchemeRegular
public import StacksFrontier.AlgebraicGeometry.Chow.ZeroSchemePullback.Basic
public import StacksFrontier.AlgebraicGeometry.Chow.ZeroSchemeRegularSection
public import StacksFrontier.AlgebraicGeometry.Divisors.InvertibleSheafPullback

set_option maxSynthPendingDepth 3

/-!
# The zero scheme `Z(g)` of a member of a good pair (KLOS 3.3.12 (1), (2))

For a good pair `(f, g)` on a normal projective geometrically integral `κ`-scheme of dimension
`≥ 2` (char `0`):

* `Z(g)` is reduced, hence geometrically reduced; it is connected after every field extension, so
  `H⁰(Z(g), 𝒪) = κ` (`zero_surjective_algebraMap` in `Koszul.lean`);
* `f` is a nonzerodivisor on `𝒪_{Z(g)}`: `Z(f) ∩ Z(g) ⊂ Z(g)` is an effective Cartier divisor;
* sections vanishing on `|B|` vanish on the scheme `B = Z(f) ∩ Z(g)` (it is reduced).
-/

@[expose] public noncomputable section

open CategoryTheory Limits AlgebraicGeometry KLOS.LeanEvalDefs

universe u

namespace KLOS

open KoszulBase

variable {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X]
variable {κ : Type u} [Field κ] [Algebra κ X.functionField] {S : KStr X κ} {E : Div X}

/-- The zero scheme of a nonzero section of `𝒪(E)` is an effective Cartier divisor. -/
theorem SheafModel.isEffectiveCartierDivisor_zeroScheme (Mo : SheafModel S E) {f : L κ E}
    (hf : f ≠ 0) : Stacks.Divisors.IsEffectiveCartierDivisor (zeroScheme X Mo.M (Mo.e f)) := by
  have h := Stacks.Divisors.isEffectiveCartierDivisor_zeroScheme_of_eval_top_ne_zero X Mo.M
    (Stacks.Divisors.sectionsOfTop Mo.M (Mo.e f))
    (by rw [Stacks.Divisors.sectionsOfTop_eval_top]; exact fun h0 => hf (Mo.e.injective
      (h0.trans (map_zero Mo.e).symm)))
  rwa [Stacks.Divisors.sectionsOfTop_eval_top] at h

/-- `H⁰(X, 𝒪_X) = κ`: `X` is proper and geometrically integral over `κ`. -/
theorem KStr.surjective_alg (S : KStr X κ) : Function.Surjective (S.alg κ) := by
  haveI : IsProper S.g := isProper_of_isProjectiveHom S.isProjective
  haveI := S.geometricallyReduced
  haveI := S.geometricallyIrreducible
  haveI : GeometricallyIntegral S.g :=
    GeometricallyIntegral.of_geometricallyReduced_of_geometricallyIrreducible S.g
  haveI := isIso_globalSections_of_geometricallyIntegral κ S.g
  exact (ConcreteCategory.bijective_of_isIso ((Scheme.ΓSpecIso (.of κ)).inv ≫ S.g.appTop)).2

variable [CharZero κ]

/-- `Z(g)` is proper over `κ`. -/
instance SheafModel.isProper_zeroToSpec (Mo : SheafModel S E) (g : L κ E) :
    IsProper (Mo.zeroToSpec g) := by
  haveI : IsProper S.g := isProper_of_isProjectiveHom S.isProjective
  haveI : IsProper (zeroScheme X Mo.M (Mo.e g)).subschemeι := by
    constructor <;> infer_instance
  exact MorphismProperty.comp_mem @IsProper (zeroScheme X Mo.M (Mo.e g)).subschemeι S.g ‹_› ‹_›

/-- A good pair is symmetric (the base scheme `Z(f) ×_X Z(g) ≅ Z(g) ×_X Z(f)`). -/
theorem SheafModel.IsGoodPair.symm {Mo : SheafModel S E} {f g : L κ E}
    (hfg : Mo.IsGoodPair f g) : Mo.IsGoodPair g f := by
  obtain ⟨hli, hgr, hdim⟩ := hfg
  let e := pullbackSymmetry (zeroScheme X Mo.M (Mo.e g)).subschemeι
    (zeroScheme X Mo.M (Mo.e f)).subschemeι
  have he' : e.hom ≫ pullback.fst _ _ ≫ (zeroScheme X Mo.M (Mo.e f)).subschemeι ≫ S.g =
      pullback.fst _ _ ≫ (zeroScheme X Mo.M (Mo.e g)).subschemeι ≫ S.g := by
    rw [pullbackSymmetry_hom_comp_fst_assoc, ← pullback.condition_assoc]
  have he : Mo.baseToSpec g f = e.hom ≫ Mo.baseToSpec f g := he'.symm
  refine ⟨LinearIndependent.pair_symm_iff.1 hli, ?_, fun Z hZ => ?_⟩
  · rw [he]
    haveI : MorphismProperty.RespectsIso @GeometricallyReduced :=
      MorphismProperty.IsStableUnderBaseChange.respectsIso
    exact (MorphismProperty.cancel_left_of_respectsIso @GeometricallyReduced e.hom _).2 hgr
  · have h := hdim _ (image_mem_irreducibleComponents_of_homeomorph (Scheme.homeoOfIso e) hZ)
    exact (congrArg (· + 2)
      (topologicalKrullDim_image_of_isEmbedding (Scheme.homeoOfIso e).isEmbedding Z)).symm.trans h

/-- Bridge: the scheme `B = Z(f) ∩ Z(g)` of a good pair is the (reduced) closed subscheme of the ideal
sheaf `I(Z(f)) ⊔ I(Z(g))`. -/
theorem SheafModel.isReduced_sup (Mo : SheafModel S E) {f g : L κ E} (hfg : Mo.IsGoodPair f g) :
    IsReduced ((zeroScheme X Mo.M (Mo.e f) ⊔ zeroScheme X Mo.M (Mo.e g)).subscheme) := by
  haveI : IsReduced (pullback (zeroScheme X Mo.M (Mo.e f)).subschemeι
      (zeroScheme X Mo.M (Mo.e g)).subschemeι) := Mo.isReduced_base hfg
  exact isReduced_of_isOpenImmersion
    ((subschemeSupIso _ _).hom ≫ (pullbackSymmetry _ _).hom)

/-- Bridge: the irreducible components of `|B| = |Z(f)| ∩ |Z(g)|` have dimension `dim X - 2`. -/
theorem SheafModel.dim_component_base (Mo : SheafModel S E) {f g : L κ E}
    (hfg : Mo.IsGoodPair f g) (W : Set X)
    (hW : IsComponentIn (((zeroScheme X Mo.M (Mo.e f)).support : Set X) ∩
      (zeroScheme X Mo.M (Mo.e g)).support) W) :
    topologicalKrullDim W + 2 = topologicalKrullDim X := by
  have hrange : Set.range (Mo.baseι f g) = ((zeroScheme X Mo.M (Mo.e f)).support : Set X) ∩
      (zeroScheme X Mo.M (Mo.e g)).support := Mo.range_baseι f g
  rw [← hrange] at hW
  have hemb := (Mo.baseι f g).isClosedEmbedding.isEmbedding
  obtain ⟨Z, hZ, rfl⟩ := exists_mem_irreducibleComponents_of_isComponentIn hemb hW
  exact (congrArg (· + 2) (topologicalKrullDim_image_of_isEmbedding hemb Z)).trans
    (hfg.2.2 Z hZ)

/-- `X` is `S₂`, proper and of finite type over `κ`, etc.: the inputs of `Geometry.lean`. -/
theorem SheafModel.reduced_and_cartier (hnorm : IsNormalScheme X)
    (hdim : 2 ≤ topologicalKrullDim X) (Mo : SheafModel S E) {f g : L κ E}
    (hfg : Mo.IsGoodPair f g) :
    IsReduced (Mo.zero g) ∧ Stacks.Divisors.IsEffectiveCartierDivisor
      ((zeroScheme X Mo.M (Mo.e f)).comap (Mo.zeroι g)) := by
  have hf0 : f ≠ 0 := hfg.1.ne_zero 0
  have hg0 : g ≠ 0 := hfg.1.ne_zero 1
  haveI : IsProper S.g := isProper_of_isProjectiveHom S.isProjective
  haveI : IsNormal X := isNormal_of_isNormalScheme hnorm
  have hS2 : HasPropertySk X 2 := hasPropertySk_two_of_isNormal X
  refine reduced_of_geometry hS2 _ _ (Mo.isEffectiveCartierDivisor_zeroScheme hf0)
    (Mo.isEffectiveCartierDivisor_zeroScheme hg0) (Mo.isReduced_sup hfg) ?_
  intro C hC
  exact exists_maximal_point_of_component S.g Mo.M Mo.isAmple _ _
    (Mo.isEffectiveCartierDivisor_zeroScheme hf0) (Mo.isEffectiveCartierDivisor_zeroScheme hg0)
    hdim (fun W hW => Mo.dim_component_base hfg W hW) C hC

/-- KLOS 3.3.12 (1), first half: `Z(g)` is reduced (Serre's criterion `R₀ + S₁`). -/
theorem SheafModel.isReduced_zero (hnorm : IsNormalScheme X)
    (hdim : 2 ≤ topologicalKrullDim X) (Mo : SheafModel S E) {f g : L κ E}
    (hfg : Mo.IsGoodPair f g) : IsReduced (Mo.zero g) :=
  (Mo.reduced_and_cartier hnorm hdim hfg).1

/-- `Z(g)` is geometrically reduced (char `0`: reduced = geometrically reduced). -/
theorem SheafModel.geometricallyReduced_zeroToSpec (hnorm : IsNormalScheme X)
    (hdim : 2 ≤ topologicalKrullDim X) (Mo : SheafModel S E) {f g : L κ E}
    (hfg : Mo.IsGoodPair f g) : GeometricallyReduced (Mo.zeroToSpec g) :=
  haveI := Mo.isReduced_zero hnorm hdim hfg
  geometricallyReduced_of_isReduced (Mo.zeroToSpec g)

/-- KLOS 3.3.12 (1), second half: `Z(g)` is geometrically connected (Stacks 0FD9 on `X_κ̄`). -/
theorem SheafModel.geometricallyConnected_zeroToSpec (hnorm : IsNormalScheme X)
    (hdim : 2 ≤ topologicalKrullDim X) (Mo : SheafModel S E) {f g : L κ E}
    (hfg : Mo.IsGoodPair f g) : GeometricallyConnected (Mo.zeroToSpec g) := by
  have hg0 : Mo.e g ≠ 0 := (map_ne_zero_iff Mo.e Mo.e.injective).2 (hfg.1.ne_zero 1)
  haveI : IsProper S.g := isProper_of_isProjectiveHom S.isProjective
  haveI : IsNormal X := isNormal_of_isNormalScheme hnorm
  haveI := S.geometricallyReduced
  haveI := S.geometricallyIrreducible
  exact geometricallyConnected_zeroScheme_of_isAmple S.g hdim Mo.M Mo.isAmple (Mo.e g) hg0

/-- KLOS 3.3.12 (2): `f` is a nonzerodivisor on `𝒪_{Z(g)}`, i.e. `Z(f) ∩ Z(g)` is an effective
Cartier divisor on `Z(g)`. -/
theorem SheafModel.isEffectiveCartierDivisor_comap (hnorm : IsNormalScheme X)
    (hdim : 2 ≤ topologicalKrullDim X) (Mo : SheafModel S E) {f g : L κ E}
    (hfg : Mo.IsGoodPair f g) :
    Stacks.Divisors.IsEffectiveCartierDivisor
      ((zeroScheme X Mo.M (Mo.e f)).comap (Mo.zeroι g)) :=
  (Mo.reduced_and_cartier hnorm hdim hfg).2

/-- A section vanishing on `|B|` vanishes on the (reduced) scheme `B = Z(f) ∩ Z(g)`, as ideal
sheaves on `Z(g)`. -/
theorem SheafModel.comap_zeroScheme_le (Mo : SheafModel S E) {f g : L κ E}
    (hfg : Mo.IsGoodPair f g) (h : L κ E) (hh : Mo.baseSupport f g ⊆ (zeroScheme X Mo.M (Mo.e h)).support) :
    (zeroScheme X Mo.M (Mo.e h)).comap (Mo.zeroι g) ≤
      (zeroScheme X Mo.M (Mo.e f)).comap (Mo.zeroι g) := by
  refine le_of_support_subset_of_isReduced _ _ (Mo.isReduced_comap hfg) ?_
  intro z hz
  simp only [Scheme.IdealSheafData.support_comap, TopologicalSpace.Closeds.coe_preimage,
    Set.mem_preimage, SetLike.mem_coe] at hz ⊢
  refine hh ⟨hz, ?_⟩
  have : Mo.zeroι g z ∈ Set.range (zeroScheme X Mo.M (Mo.e g)).subschemeι := ⟨z, rfl⟩
  rwa [Scheme.IdealSheafData.range_subschemeι] at this

/-- KLOS 3.3.12 (1) for the first member: a good pair `(f, g)` has `Z(f)` geometrically reduced
(this is `isReducedMember_fst_of_isGoodPair` of `GoodPairs.lean`). -/
theorem SheafModel.isReducedMember_of_isGoodPair (hnorm : IsNormalScheme X)
    (hdim : 2 ≤ topologicalKrullDim X) (Mo : SheafModel S E) {f g : L κ E}
    (hfg : Mo.IsGoodPair f g) : Mo.IsReducedMember f :=
  ⟨hfg.1.ne_zero 0, Mo.geometricallyReduced_zeroToSpec hnorm hdim hfg.symm⟩

end KLOS

end