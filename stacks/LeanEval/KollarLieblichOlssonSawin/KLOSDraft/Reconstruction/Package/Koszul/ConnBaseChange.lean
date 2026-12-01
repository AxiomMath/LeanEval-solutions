module

public import StacksFrontier.AlgebraicGeometry.AmpleSectionConnected.Connected
public import StacksFrontier.AlgebraicGeometry.AmpleBridge.Basic
public import StacksFrontier.AlgebraicGeometry.AmplePullback.Basic
public import StacksFrontier.AlgebraicGeometry.Chow.ChernCap42.DivisorOfSectionCycle
public import StacksFrontier.AlgebraicGeometry.Chow.ZeroSchemePullback.Basic
public import StacksFrontier.AlgebraicGeometry.Curves.GenusCurve.BaseChange
public import StacksFrontier.AlgebraicGeometry.Divisors.RegularSectionIntegral
public import StacksFrontier.AlgebraicGeometry.Divisors.ZeroSchemeFactorization
public import StacksFrontier.AlgebraicGeometry.Properties.NormalDepthTwo
public import StacksFrontier.AlgebraicGeometry.QuasiAffineNonvanishing.Basic
public import StacksFrontier.AlgebraicGeometry.Variety.Defs.Dimension.ClosedPoint
public import StacksFrontier.AlgebraicGeometry.Variety.Defs.Dimension.NonemptyOpen
public import StacksFrontier.AlgebraicGeometry.Variety.Geometrically.ConnectedSeparableClosure
public import StacksFrontier.AlgebraicGeometry.Variety.Geometrically.NormalizationPurelyInseparable
public import StacksFrontier.AlgebraicGeometry.Variety.Geometrically.NormalTFAE

set_option maxSynthPendingDepth 3

/-!
# Geometric connectedness of the zero scheme of an ample section (Stacks 0FD9 over `κ̄`)

Let `X` be a normal, proper, geometrically integral scheme of dimension `≥ 2` over a field `κ` of
characteristic `0`, and `s` a nonzero section of an ample invertible module `M`. Then `Z(s)` is
geometrically connected over `κ`: over `K = κ̄` the base change `X_K` is integral, normal (`κ` is
perfect), of dimension `≥ 2` at every closed point, `M_K` is ample, `s_K` is regular, and
`Z(s)_K = Z(s_K)`, so Stacks 0FD9 applies on `X_K`.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite Order

universe u

namespace KLOS

/-- The zero scheme of a nonzero section of an ample invertible module on a normal, proper,
geometrically integral `κ`-scheme of dimension `≥ 2` (char `0`) is geometrically connected. -/
theorem geometricallyConnected_zeroScheme_of_isAmple {κ : Type u} [Field κ] [CharZero κ]
    {X : Scheme.{u}} [IsIntegral X] [IsNormal X] (g : X ⟶ Spec (.of κ)) [IsProper g]
    [GeometricallyReduced g] [GeometricallyIrreducible g]
    (hdim : 2 ≤ topologicalKrullDim X) (M : X.Modules)
    [AlgebraicGeometry.SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property M]
    [Stacks.Ample.IsInvertibleModule X M]
    (hM : Scheme.Modules.IsAmple X M) (s : Γ(M, ⊤)) (hs : s ≠ 0) :
    GeometricallyConnected ((Stacks.Divisors.zeroScheme X M s).subschemeι ≫ g) := by
  let K := AlgebraicClosure κ
  let φ : Spec (.of K) ⟶ Spec (.of κ) := Spec.map (CommRingCat.ofHom (algebraMap κ K))
  rw [geometricallyConnected_iff_connectedSpace_baseChange κ K]
  let Z := Stacks.Divisors.zeroScheme X M s
  let Y := pullback g φ
  let p : Y ⟶ X := pullback.fst g φ
  let q : Y ⟶ Spec (.of K) := pullback.snd g φ
  -- the base change `Y = X_K`
  haveI : IsReduced Y :=
    GeometricallyReduced.geometrically_isReduced φ p q (IsPullback.of_hasPullback _ _)
  haveI : IrreducibleSpace Y :=
    GeometricallyIrreducible.geometrically_irreducibleSpace φ p q (IsPullback.of_hasPullback _ _)
  haveI : IsIntegral Y := isIntegral_of_irreducibleSpace_of_isReduced Y
  haveI : IsProper q := by dsimp [q]; infer_instance
  haveI : LocallyOfFiniteType q := inferInstance
  haveI : LocallyOfFiniteType g := inferInstance
  haveI : IsLocallyNoetherian Y := LocallyOfFiniteType.isLocallyNoetherian q
  haveI : IsNormal Y := by
    have hN := ((geometricallyNormal_tfae κ X g).out 1 2).mp
      (isGeometricallyNormal_of_isNormal_of_perfectField κ g)
    exact hN K
  haveI : ConnectedSpace Y := inferInstance
  -- the pulled back module and section
  let s' := pullbackGlobalSections p M s
  have hs' : s' ≠ 0 := by
    intro h0
    obtain ⟨j, hj⟩ :=
      (Stacks.Divisors.pullbackSection_eq_zero_iff_factorsThrough_zeroScheme X M s p).mp h0
    obtain ⟨y, hy⟩ := p.surjective (genericPoint X)
    refine Stacks.ChernCap42.genericPoint_notMem_range_subschemeι_zeroScheme M s hs ⟨j y, ?_⟩
    rw [← hy, ← hj]
    rfl
  haveI : IsAffineHom p := isAffineHom_isStableUnderBaseChange.of_isPullback
    (IsPullback.of_hasPullback g φ).flip (inferInstance : IsAffineHom φ)
  haveI : Stacks.Ample.IsInvertibleModule Y ((Scheme.Modules.pullback p).obj M) :=
    Stacks.SheafOfModules.IsInvertible.ofAlgebraicGeometry _ _ _ inferInstance
  have hL : Scheme.Modules.IsAmple Y ((Scheme.Modules.pullback p).obj M) :=
    (Stacks.AmpleBridge.isAmple_iff_isAmple _ _).mp
      (Stacks.AmplePullback.isAmple_modulePullback_of_isAffineHom p M
        ((Stacks.AmpleBridge.isAmple_iff_isAmple _ _).mpr hM))
  have heq : (Stacks.SheafOfModules.sectionsOfTop ((Scheme.Modules.pullback p).obj M) s').eval
      (op ⊤) = s' :=
    Stacks.SheafOfModules.sectionsOfTop_eval_top _ s'
  have hreg : Mono (((Scheme.Modules.pullback p).obj M).unitHomEquiv.symm
      (Stacks.SheafOfModules.sectionsOfTop ((Scheme.Modules.pullback p).obj M) s')) :=
    AlgebraicGeometry.isRegularSection_of_eval_top_ne_zero _ _ fun hz => hs' (heq ▸ hz)
  have hdimY : topologicalKrullDim Y = topologicalKrullDim X :=
    topologicalKrullDim_baseChange κ K p q g (IsPullback.of_hasPullback _ _)
  have hdepth : ∀ y : Y, IsClosed ({y} : Set Y) → (2 : ℕ∞) ≤ Module.depth (Y.presheaf.stalk y)
      (IsLocalRing.maximalIdeal (Y.presheaf.stalk y)) (Y.presheaf.stalk y) := by
    intro y hy
    refine AlgebraicGeometry.two_le_depth_stalk_of_two_le_coheight y ?_
    have h2 := hdim
    rw [← hdimY, topologicalKrullDim_eq_topologicalKrullDimAt_of_irreducible K Y q y,
      topologicalKrullDimAt_eq_krullDimOfRing_stalk K Y q y hy,
      ringKrullDim_stalk_eq_coheight] at h2
    exact WithBot.coe_le_coe.mp h2
  have hcon := Stacks.AmpleSectionConnected.connectedSpace_zeroScheme_of_isAmple K q
    ((Scheme.Modules.pullback p).obj M) hL _ hreg hdepth
  rw [heq] at hcon
  have hZ : Stacks.Divisors.zeroScheme Y ((Scheme.Modules.pullback p).obj M) s' = Z.comap p :=
    Stacks.Divisors.zeroScheme_pullback p M s
  have hcon' : ConnectedSpace (Z.comap p).subscheme := by rw [← hZ]; exact hcon
  -- `Z(s_K) = p⁻¹ Z(s) ≅ Y ×_X Z ≅ Z ×_κ K`
  exact (Scheme.homeoOfIso ((Z.comapIso p) ≪≫ pullbackSymmetry p Z.subschemeι ≪≫
    pullbackRightPullbackFstIso g φ Z.subschemeι)).connectedSpace_iff.mp hcon'

end KLOS

end
