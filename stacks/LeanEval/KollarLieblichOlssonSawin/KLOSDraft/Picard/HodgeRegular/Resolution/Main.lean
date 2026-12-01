module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.HodgeRegular.Resolution.Chain
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.HodgeRegular.Resolution.Intersect
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.HodgeRegular.Resolution.Exc
public import StacksFrontier.AlgebraicGeometry.AmplePullbackDatum.Composition
public import StacksFrontier.AlgebraicGeometry.AmpleBridge.Basic
public import StacksFrontier.AlgebraicGeometry.Variety.Curve.ModificationCurve
public import StacksFrontier.AlgebraicGeometry.ResolutionOfSurfaces.Resolution.LipmanEquivalence

set_option maxSynthPendingDepth 3

/-!
# Node H1: assembly of `exists_surfaceResolutionData`
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Classical
  KLOS.LeanEvalDefs

universe u

namespace KLOS.HodgeRes

theorem isNoetherian_of_isModification {X Xt : Scheme.{u}} [IsIntegral X] [IsNoetherian X]
    {π : Xt ⟶ X} (hmod : IsModification π) : IsNoetherian Xt := by
  haveI : IsProper π := hmod.2.1
  haveI : IsIntegral Xt := hmod.2.2
  haveI : IsLocallyNoetherian X := inferInstance
  haveI : IsLocallyNoetherian Xt := LocallyOfFiniteType.isLocallyNoetherian π
  haveI : CompactSpace Xt := QuasiCompact.compactSpace_of_compactSpace π
  exact {}

theorem topologicalKrullDim_of_isModification {X Xt : Scheme.{u}} [IsIntegral X]
    [IsNoetherian X] {π : Xt ⟶ X} (hmod : IsModification π)
    (hdim : topologicalKrullDim X = 2) : topologicalKrullDim Xt = 2 := by
  haveI : IsProper π := hmod.2.1
  haveI : IsIntegral Xt := hmod.2.2
  haveI : IsLocallyNoetherian X := inferInstance
  exact (hmod.1.topologicalKrullDim_eq_of_isClosedMap π.isClosedMap).trans hdim

/-- Induction over a chain of normalized blow-ups. -/
theorem exc_chain_aux {k : Type u} [Field k] {X : Scheme.{u}} {f : X ⟶ Spec (.of k)}
    [IsIntegral X] [IsNoetherian X] [IsProper f] [IsNormal X]
    (hdim : topologicalKrullDim X = 2)
    {hY : ∀ U : X.Opens, IsCompact (U : Set X) → (irreducibleComponents U).Finite}
    {Xt : Scheme.{u}} {π : Xt ⟶ X} (hchain : NormalizedBlowUpChain X hY Xt π) :
    ∃ (hmod : IsModification π) (_ : IsProper (π ≫ f))
      (hd : topologicalKrullDim Xt ≤ 2) (G : Xt.Modules)
      (_ : SheafOfModules.IsInvertible Xt.presheaf Xt.ringCatSheaf.2 G),
      Exc (π ≫ f) hd π G := by
  induction hchain with
  | normalization hproper =>
    have hmod := isModification_of_normalizedBlowUpChain hdim
      (NormalizedBlowUpChain.normalization hproper)
    haveI : IsProper (Scheme.normalization X hY) := hmod.2.1
    haveI : IsIso (Scheme.normalization X hY) :=
      (Scheme.isIso_normalization_iff_isNormal X hY).2 inferInstance
    haveI : IsIntegral (Scheme.normalizationScheme X hY) := hmod.2.2
    refine ⟨hmod, inferInstance, (topologicalKrullDim_of_isModification hmod hdim).le, _,
      inferInstance, exc_unit_of_isAffineHom _ _ _⟩
  | @blowUp W g prev hXi x hx hproper ih =>
    obtain ⟨hmodW, hpW, hdW, GW, hGW, hexcW⟩ := ih
    have hmodN := isModification_of_normalizedBlowUpChain hdim
      (NormalizedBlowUpChain.blowUp prev hXi x hx hproper)
    haveI : IsProper g := hmodW.2.1
    haveI : IsIntegral W := hmodW.2.2
    haveI : IsNoetherian W := isNoetherian_of_isModification hmodW
    have hdimW : topologicalKrullDim W = 2 := topologicalKrullDim_of_isModification hmodW hdim
    haveI : IsProper (g ≫ f) := hpW
    haveI : CompactSpace W := inferInstance
    obtain ⟨hdBl, hexcBl⟩ := exc_blowUp (g ≫ f) hdimW x hx
    set I := Scheme.IdealSheafData.vanishingIdeal (⟨{x}, hx⟩ : TopologicalSpace.Closeds W)
      with hI
    have hI0 : I ≠ ⊥ := vanishingIdeal_ne_bot hdimW x hx
    haveI : IsIntegral (blowUp I) := isIntegral_blowUp I hI0
    haveI : IsProper (blowUpToBase I) := inferInstance
    set ν := Scheme.normalization (blowUp I) (Stacks.Blowup.finite_irreducibleComponents_blowUp I hXi)
      with hν
    set p := blowUpToBase I with hp
    haveI : IsProper (ν ≫ p ≫ g) := by
      have := hmodN.2.1
      simpa using this
    haveI : IsProper (ν ≫ p) := IsProper.of_comp (ν ≫ p) g
    haveI : IsProper ν := IsProper.of_comp ν p
    haveI : IsProper (ν ≫ p ≫ g ≫ f) := by
      have : IsProper ((ν ≫ p ≫ g) ≫ f) := inferInstance
      simpa using this
    haveI : IsIntegral (Stacks.Blowup.normalizedBlowUpScheme W hXi x hx) := hmodN.2.2
    have hdimN : topologicalKrullDim (Stacks.Blowup.normalizedBlowUpScheme W hXi x hx) = 2 :=
      topologicalKrullDim_of_isModification hmodN hdim
    have hE1 := exc_unit_of_isAffineHom (ν ≫ p ≫ g ≫ f) hdimN.le ν
    obtain ⟨G1, hG1, hE3⟩ := exc_comp (ν ≫ p ≫ g ≫ f) (p ≫ g ≫ f) (g ≫ f) hdimN.le hdBl ν p rfl
      (Scheme.isBirational_normalization _ _) _ _ hE1 hexcBl
    have hE3' : Exc ((ν ≫ p) ≫ g ≫ f) hdimN.le (ν ≫ p) G1 :=
      Exc.congr_f (by simp) hE3
    haveI : IsProper (ν ≫ p) := inferInstance
    obtain ⟨G2, hG2, hE4⟩ := exc_comp ((ν ≫ p) ≫ g ≫ f) (g ≫ f) f hdimN.le hdW (ν ≫ p) g rfl
      (Scheme.isBirational_normalization _ _ |>.comp (isBirational_blowUpToBase I hI0)) _ _
      hE3' hexcW
    haveI : IsProper (((ν ≫ p) ≫ g) ≫ f) := inferInstance
    refine ⟨hmodN, inferInstance, hdimN.le, G2, hG2, Exc.congr_f (by simp <;> rfl) hE4⟩

/-- **Leaf R2.** For a chain of normalized blow-ups `π : X̃ → X` of a normal projective surface
there is an invertible `G` on `X̃`, `π`-ample, with `(π^*L · G) = 0` for all invertible `L`
(`G = 𝒪(-E)` for an exceptional effective Cartier divisor `E`). -/
theorem exc_of_chain {k : Type u} [Field k] {X : Scheme.{u}} {f : X ⟶ Spec (.of k)}
    (hX : NPVar X k f) [IsIntegral X] [IsNoetherian X] [IsProper f]
    (hdim : topologicalKrullDim X = 2)
    {hY : ∀ U : X.Opens, IsCompact (U : Set X) → (irreducibleComponents U).Finite}
    {Xt : Scheme.{u}} {π : Xt ⟶ X} (hchain : NormalizedBlowUpChain X hY Xt π)
    [IsProper π] [IsIntegral Xt] (hdt : topologicalKrullDim Xt ≤ 2) :
    ∃ (G : Xt.Modules) (_ : SheafOfModules.IsInvertible Xt.presheaf Xt.ringCatSheaf.2 G),
      Stacks.RelativeAmple.IsRelativelyAmple π G ∧
      ∀ (L : X.Modules) [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 L],
        intersect2 (π ≫ f) hdt ((Scheme.Modules.pullback π).obj L) G = 0 := by
  haveI : IsNormal X := isNormal_of_isNormalScheme hX.normal
  obtain ⟨hmod, hp, hd, G, hG, hexc⟩ := exc_chain_aux (f := f) hdim hchain
  exact ⟨G, hG, hexc.ample, fun L _ => hexc.vanish L⟩

/-- **Node H1** (statement of `KLOS.exists_surfaceResolutionData`; re-exported there). -/
theorem exists_surfaceResolutionData_proof {k : Type u} [Field k] [CharZero k] {X : Scheme.{u}}
    {f : X ⟶ Spec (.of k)}
    (hX : NPVar X k f) [IsIntegral X] [IsNoetherian X] [IsProper f]
    (hdim : topologicalKrullDim X = 2) (H : X.Modules)
    [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 H] (hH : Scheme.Modules.IsAmple X H) :
    ∃ (Xt : Scheme.{u}) (ft : Xt ⟶ Spec (.of k)) (π : Xt ⟶ X) (_ : IsProper ft)
      (_ : IsIntegral Xt) (_ : IsNoetherian Xt) (_ : IsProper π),
      IsResolution π ∧ π ≫ f = ft ∧ ∃ (hdt : topologicalKrullDim Xt = 2) (Ht : Xt.Modules)
        (_ : SheafOfModules.IsInvertible Xt.presheaf Xt.ringCatSheaf.2 Ht),
        Scheme.Modules.IsAmple Xt Ht ∧ ∃ m : ℕ, 0 < m ∧ ∀ (L : X.Modules)
          [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 L],
          intersect2 ft hdt.le ((Scheme.Modules.pullback π).obj L) Ht =
            m * intersect2 f hdim.le L H := by
  obtain ⟨hY, Xt, π, hchain, hreg⟩ := hasResolutionByNormalizedBlowUps_of_npVar hX hdim
  have hmod : IsModification π := isModification_of_normalizedBlowUpChain hdim hchain
  haveI : IsProper π := hmod.2.1
  haveI : IsIntegral Xt := hmod.2.2
  haveI : IsLocallyNoetherian X := inferInstance
  haveI : IsLocallyNoetherian Xt := LocallyOfFiniteType.isLocallyNoetherian π
  haveI : CompactSpace Xt := QuasiCompact.compactSpace_of_compactSpace π
  haveI : IsNoetherian Xt := {}
  have hdt : topologicalKrullDim Xt = 2 :=
    (hmod.1.topologicalKrullDim_eq_of_isClosedMap π.isClosedMap).trans hdim
  haveI : IsProper (π ≫ f) := inferInstance
  obtain ⟨G, hGinv, hGamp, hGvan⟩ := exc_of_chain hX hdim hchain hdt.le
  have hHamp : Stacks.Ample.IsAmple X H := (Stacks.AmpleBridge.isAmple_iff_isAmple X H).mpr hH
  obtain ⟨n, hn⟩ := Stacks.AmplePullbackDatum.exists_threshold_isAmple π G H hGamp hHamp
  have hnm := hn (max n 1) (le_max_left _ _)
  haveI hinv : SheafOfModules.IsInvertible Xt.presheaf Xt.ringCatSheaf.2
      (Stacks.AmplePullbackPart1.tensorPullbackPowModule π G H (max n 1)) := inferInstance
  refine ⟨Xt, π ≫ f, π, inferInstance, inferInstance, inferInstance, inferInstance,
    ⟨hmod, hreg⟩, rfl, hdt, Stacks.AmplePullbackPart1.tensorPullbackPowModule π G H (max n 1),
    hinv, (Stacks.AmpleBridge.isAmple_iff_isAmple Xt _).mp hnm, max n 1,
    lt_of_lt_of_le one_pos (le_max_right _ _), fun L _ => ?_⟩
  rw [intersect2_tensorPullbackPow _ _ π G H (max n 1), hGvan L,
    KLOS.intersect2_pullback hdim.le hdt.le π rfl hmod.1 L H]
  simp

end KLOS.HodgeRes

end
