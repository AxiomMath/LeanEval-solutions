module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.HodgeRegular.Resolution.Intersect
public import StacksFrontier.AlgebraicGeometry.AmplePullbackDatum.Composition
public import StacksFrontier.AlgebraicGeometry.Blowup.ReesAlgebra.BlowupTwist
public import StacksFrontier.AlgebraicGeometry.Blowup.TwistOneExceptionalIdeal
public import StacksFrontier.AlgebraicGeometry.Blowup.NormalizedBlowUp
public import StacksFrontier.AlgebraicGeometry.Blowup.TwoStepTower
public import StacksFrontier.AlgebraicGeometry.Divisors.ZeroSchemeIdealSheaf
public import StacksFrontier.AlgebraicGeometry.ResolutionOfSurfaces.Resolution.LipmanEquivalence
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.HodgeRegular.Resolution.Divisor
public import StacksFrontier.AlgebraicGeometry.Blowup.Transform.Birational
public import StacksFrontier.AlgebraicGeometry.ResolutionOfSurfaces.Resolution.NormalizedBlowUps

set_option maxSynthPendingDepth 3

/-!
# Node H1, step R2: exceptional relatively-ample sheaves

`Exc f hd π G` : `G` is an invertible sheaf on `Y`, ample relative to `π : Y ⟶ X`, with
`(π^*L · G) = 0` for every invertible `L` on `X`.  The class of such `(π, G)` contains finite
morphisms (`G = 𝒪`), blow-ups of closed points (`G = 𝒪(-E)`), and is closed under composition
for birational `π`.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Classical
  KLOS.LeanEvalDefs

universe u

namespace KLOS.HodgeRes

/-- `G` is `π`-ample and numerically orthogonal to all pull-backs from the target. -/
structure Exc {k : Type u} [Field k] {Y X : Scheme.{u}} (f : Y ⟶ Spec (.of k)) [IsProper f]
    (hd : topologicalKrullDim Y ≤ 2) (π : Y ⟶ X) (G : Y.Modules)
    [SheafOfModules.IsInvertible Y.presheaf Y.ringCatSheaf.2 G] : Prop where
  ample : Stacks.RelativeAmple.IsRelativelyAmple π G
  vanish : ∀ (L : X.Modules) [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 L],
    intersect2 f hd ((Scheme.Modules.pullback π).obj L) G = 0

variable {k : Type u} [Field k]

theorem Exc.congr_f {Y X : Scheme.{u}} {f f' : Y ⟶ Spec (.of k)} [IsProper f] [IsProper f']
    {hd : topologicalKrullDim Y ≤ 2} {π : Y ⟶ X} {G : Y.Modules}
    [SheafOfModules.IsInvertible Y.presheaf Y.ringCatSheaf.2 G] (h : f = f')
    (e : Exc f hd π G) : Exc f' hd π G := by
  subst h; exact e

/-- The vanishing ideal of a closed point of a two-dimensional scheme is nonzero. -/
theorem vanishingIdeal_ne_bot {Z : Scheme.{u}} (hdZ : topologicalKrullDim Z = 2) (x : Z)
    (hx : IsClosed ({x} : Set Z)) :
    Scheme.IdealSheafData.vanishingIdeal (⟨{x}, hx⟩ : TopologicalSpace.Closeds Z) ≠ ⊥ := by
  intro h
  obtain ⟨z, hz⟩ := AlgebraicGeometry.exists_ne_of_topologicalKrullDim_eq_two hdZ x
  have hsupp : ((Scheme.IdealSheafData.vanishingIdeal
      (⟨{x}, hx⟩ : TopologicalSpace.Closeds Z)).support : Set Z) = {x} :=
    Scheme.IdealSheafData.coe_support_vanishingIdeal _
  have : z ∈ ((Scheme.IdealSheafData.vanishingIdeal
      (⟨{x}, hx⟩ : TopologicalSpace.Closeds Z)).support : Set Z) := by
    rw [h, Scheme.IdealSheafData.support_bot]; exact trivial
  rw [hsupp] at this
  exact hz this

/-- **E1.** An affine quasi-compact morphism carries `𝒪_Y` as an exceptional ample sheaf. -/
theorem exc_unit_of_isAffineHom {Y X : Scheme.{u}} (f : Y ⟶ Spec (.of k)) [IsProper f]
    (hd : topologicalKrullDim Y ≤ 2) (π : Y ⟶ X) [IsAffineHom π] [QuasiCompact π] :
    Exc f hd π (Stacks.Ample.unitModule Y) := by
  refine ⟨⟨inferInstance, fun V hV => ?_⟩, fun L _ => intersect2_unit_right f hd _⟩
  haveI : IsAffine (π ⁻¹ᵁ V).toScheme := hV.preimage π
  exact (Stacks.RelativeVeryAmple.isAmple_congr _ _
    (RingedSpaceModuleAdjunction.modulePullbackObjUnitIso
      (π ⁻¹ᵁ V).ι.toLRSHom.toShHom)).mpr (Stacks.Ample.isAmple_unitModule_of_isAffine _)

/-- **E2.** `Exc` for the blow-up of a closed point of an integral proper surface, with
`G = 𝒪(-E)` the ideal sheaf of the exceptional divisor. -/
theorem exc_blowUp {Z : Scheme.{u}} [IsIntegral Z] [IsNoetherian Z] (fZ : Z ⟶ Spec (.of k))
    [IsProper fZ] (hdZ : topologicalKrullDim Z = 2) (x : Z) (hx : IsClosed ({x} : Set Z)) :
    let I := Scheme.IdealSheafData.vanishingIdeal (⟨{x}, hx⟩ : TopologicalSpace.Closeds Z)
    haveI : IsProper (blowUpToBase I ≫ fZ) := inferInstance
    ∃ hd : topologicalKrullDim (blowUp I) ≤ 2,
      Exc (blowUpToBase I ≫ fZ) hd (blowUpToBase I)
        (idealSheafModule (exceptionalIdeal I)) := by
  intro I
  haveI : IsProper (blowUpToBase I ≫ fZ) := inferInstance
  have hsuppI : (I.support : Set Z) = {x} :=
    Scheme.IdealSheafData.coe_support_vanishingIdeal _
  have hI0 : I ≠ ⊥ := vanishingIdeal_ne_bot hdZ x hx
  haveI : IsIntegral (blowUp I) := isIntegral_blowUp I hI0
  have hbir : IsBirational (blowUpToBase I) := isBirational_blowUpToBase I hI0
  have hdim : topologicalKrullDim (blowUp I) ≤ 2 :=
    (hbir.topologicalKrullDim_eq_of_isClosedMap (blowUpToBase I).isClosedMap).trans_le hdZ.le
  refine ⟨hdim, ⟨?_, ?_⟩⟩
  · have hI : I.IsFiniteType := TwoStepTower.isFiniteType_of_isLocallyNoetherian I
    exact (Stacks.RelativeVeryAmple.isRelativelyAmple_congr _ _ _
      (twistOneIsoExceptionalIdealModule I)).mp (isRelativelyAmple_blowUpTwist I hI)
  · intro L _
    have hrange : Set.range ((exceptionalIdeal I).subschemeι ≫ blowUpToBase I) ⊆ {x} := by
      rintro _ ⟨z, rfl⟩
      have h1 : (exceptionalIdeal I).subschemeι z ∈ ((exceptionalIdeal I).support : Set _) := by
        rw [← Scheme.IdealSheafData.range_subschemeι]; exact ⟨z, rfl⟩
      have h2 := Scheme.IdealSheafData.support_comap I (blowUpToBase I)
      have h3 : (exceptionalIdeal I).support = (I.comap (blowUpToBase I)).support := rfl
      rw [h3, h2] at h1
      simpa [hsuppI] using h1
    have key := intersect2_invertibleSheaf_pullback_eq_zero fZ (blowUpToBase I) hdim
      (exceptionalIdeal I) {x} (Set.finite_singleton x) (by simpa using hx) hrange L
    replace key := (intersect2_comm _ _ _ _).trans key
    let OE : (blowUp I).Modules := Stacks.Divisors.invertibleSheaf (exceptionalIdeal I)
    have h1 : pc (idealSheafModule (exceptionalIdeal I)) = - pc OE :=
      Stacks.Divisors.negativeTwistPicardClass_eq_neg _
    have key' : intersect2 (blowUpToBase I ≫ fZ) hdim
        ((Scheme.Modules.pullback (blowUpToBase I)).obj L) OE = 0 := key
    rw [intersect2_eq_slot2, h1, map_neg, ← intersect2_eq_slot2 _ _ _ OE, key', neg_zero]

/-- **E3 (composition).** -/
theorem exc_comp {Y Z S : Scheme.{u}} (fY : Y ⟶ Spec (.of k)) (fZ : Z ⟶ Spec (.of k))
    (fS : S ⟶ Spec (.of k)) [IsProper fY] [IsProper fZ] [IsProper fS]
    [IsIntegral Y] [IsIntegral Z] [IsIntegral S]
    (hY : topologicalKrullDim Y ≤ 2) (hZ : topologicalKrullDim Z ≤ 2)
    (φ : Y ⟶ Z) (ψ : Z ⟶ S) (hφ : φ ≫ fZ = fY) [IsProper φ] (hbir : IsBirational φ)
    [CompactSpace S] (GY : Y.Modules) (GZ : Z.Modules)
    [SheafOfModules.IsInvertible Y.presheaf Y.ringCatSheaf.2 GY]
    [SheafOfModules.IsInvertible Z.presheaf Z.ringCatSheaf.2 GZ]
    (h1 : Exc fY hY φ GY) (h2 : Exc fZ hZ ψ GZ) :
    ∃ (G : Y.Modules) (_ : SheafOfModules.IsInvertible Y.presheaf Y.ringCatSheaf.2 G),
      Exc fY hY (φ ≫ ψ) G := by
  obtain ⟨n, hn⟩ := Stacks.AmplePullbackDatum.exists_threshold_isRelativelyAmple_comp φ ψ GY GZ
    h1.ample h2.ample
  haveI hinv : SheafOfModules.IsInvertible Y.presheaf Y.ringCatSheaf.2
      (Stacks.AmplePullbackPart1.tensorPullbackPowModule φ GY GZ n) := inferInstance
  refine ⟨_, hinv, hn n le_rfl, fun L _ => ?_⟩
  have e1 : intersect2 fY hY ((Scheme.Modules.pullback (φ ≫ ψ)).obj L) GY = 0 := by
    rw [intersect2_congr_pc fY hY (pc_pullback_comp φ ψ L) rfl]
    exact h1.vanish _
  have e2 : intersect2 fY hY ((Scheme.Modules.pullback (φ ≫ ψ)).obj L)
      ((Scheme.Modules.pullback φ).obj GZ) = 0 := by
    rw [intersect2_congr_pc fY hY (pc_pullback_comp φ ψ L) rfl,
      intersect2_pullback hZ hY φ hφ hbir ((Scheme.Modules.pullback ψ).obj L) GZ]
    exact h2.vanish L
  rw [intersect2_tensorPullbackPow fY hY (φ) GY GZ n, e1, e2]
  simp

end KLOS.HodgeRes

end
