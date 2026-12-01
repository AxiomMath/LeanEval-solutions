module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.MordellWeil.Weak.Spreading.E2c.Limit
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.MordellWeil.Weak.Spreading.Defs

set_option maxSynthPendingDepth 3

/-!
# Properness of the generic fibre spreads (EGA IV₃ 8.10.5 (xii), Stacks 081F), scheme version

If `f : X ⟶ Spec R₁` is of finite presentation, `R₁ = R[1/s]` for a Noetherian domain `R` with
fraction field `K'`, and the base change `X_{K'}` is proper over `K'`, then `f` is proper over
`Spec R[1/t]` for all `t` divisible by a suitable `t₀`.  Separatedness is first obtained
(Stacks 01ZQ), then properness (Stacks 081F over a Noetherian stage) for the system
`R[1/t] → K'`.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

namespace KLOS.MordellWeil.Weak.Spreading.E2c

variable {R : Type u} [CommRing R] [IsDomain R] [IsNoetherianRing R]
  {K' : Type u} [Field K'] [Algebra R K'] [IsFractionRing R K']
  {s : R} {R₁ : Type u} [CommRing R₁] [Algebra R R₁] [IsLocalization.Away s R₁]

theorem isUnit_of_dvd_algebraMap {S : Type*} [CommRing S] [Algebra R S] {a b : R} (h : a ∣ b)
    (hb : IsUnit (algebraMap R S b)) : IsUnit (algebraMap R S a) :=
  isUnit_of_dvd_unit (map_dvd _ h) hb

/-- The ring map `R₁ = R[1/s] → R[1/t]` for `s ∣ t`. -/
def toStage (s : R) (R₁ : Type u) [CommRing R₁] [Algebra R R₁] [IsLocalization.Away s R₁]
    {t : R} (h : s ∣ t) : R₁ →+* Localization.Away t :=
  IsLocalization.Away.lift s (g := algebraMap R (Localization.Away t))
    (isUnit_of_dvd_algebraMap h (IsLocalization.Away.algebraMap_isUnit t))

theorem toStage_algebraMap {t : R} (h : s ∣ t) (x : R) :
    toStage s R₁ h (algebraMap R R₁ x) = algebraMap R (Localization.Away t) x :=
  IsLocalization.Away.lift_eq _ _ _


theorem transition_comp_toStage {a b : R} (ha : s ∣ a) (hab : a ∣ b) :
    (transition hab).comp (toStage s R₁ ha) = toStage s R₁ (ha.trans hab) := by
  apply IsLocalization.ringHom_ext (Submonoid.powers s)
  ext x
  simp [toStage_algebraMap, transition_algebraMap]

theorem toFrac_comp_toStage [Algebra R₁ K'] [IsScalarTower R R₁ K'] {t : R} (ht : t ≠ 0)
    (h : s ∣ t) : (toFrac K' ht).comp (toStage s R₁ h) = algebraMap R₁ K' := by
  apply IsLocalization.ringHom_ext (Submonoid.powers s)
  ext x
  simp [toStage_algebraMap, toFrac_algebraMap, ← IsScalarTower.algebraMap_apply]

/-- The ring map `R[1/t₀] → R₃` for `t₀ ∣ t`, `R₃ = R[1/t]`. -/
def stageTo {t₀ t : R} (h : t₀ ∣ t) (R₃ : Type u) [CommRing R₃] [Algebra R R₃]
    [IsLocalization.Away t R₃] : Localization.Away t₀ →+* R₃ :=
  IsLocalization.Away.lift t₀ (g := algebraMap R R₃)
    (isUnit_of_dvd_algebraMap h (IsLocalization.Away.algebraMap_isUnit t))

theorem stageTo_algebraMap {t₀ t : R} (h : t₀ ∣ t) (R₃ : Type u) [CommRing R₃] [Algebra R R₃]
    [IsLocalization.Away t R₃] (x : R) :
    stageTo h R₃ (algebraMap R (Localization.Away t₀) x) = algebraMap R R₃ x :=
  IsLocalization.Away.lift_eq _ _ _

theorem stageTo_comp_toStage {t₀ t : R} (h₀ : s ∣ t₀) (h : t₀ ∣ t) (R₃ : Type u) [CommRing R₃]
    [Algebra R R₃] [IsLocalization.Away t R₃] [Algebra R₁ R₃] [IsScalarTower R R₁ R₃] :
    (stageTo h R₃).comp (toStage s R₁ h₀) = algebraMap R₁ R₃ := by
  apply IsLocalization.ringHom_ext (Submonoid.powers s)
  ext x
  simp [toStage_algebraMap, stageTo_algebraMap, ← IsScalarTower.algebraMap_apply]


/-- **Properness spreads (scheme version).** -/
theorem exists_isProper_stage (hs : s ≠ 0) [Algebra R₁ K'] [IsScalarTower R R₁ K']
    {X : Scheme.{u}} (f : X ⟶ Spec (.of R₁)) [LocallyOfFinitePresentation f] [QuasiCompact f]
    [QuasiSeparated f] (hgen : IsProper (pullback.snd f (specAlg R₁ K'))) :
    ∃ t₀ : R, t₀ ≠ 0 ∧ ∀ t : R, t₀ ∣ t → ∀ (R₃ : Type u) [CommRing R₃] [Algebra R R₃]
      [IsLocalization.Away t R₃] [Algebra R₁ R₃] [IsScalarTower R R₁ R₃],
      IsProper (pullback.snd f (specAlg R₁ R₃)) := by
  haveI : Nonempty (Idx s) := Idx.nonempty hs
  let D := locDiagram s
  let c := locCone (K' := K') s
  have hc := locConeIsLimit (K' := K') s hs
  let φ : ∀ t : Idx s, D.obj (Opposite.op t) ⟶ Spec (.of R₁) := fun t =>
    Spec.map (CommRingCat.ofHom (toStage s R₁ t.2.2))
  have hφ : ∀ {a b : Idx s} (h : a ≤ b), D.map (homOfLE h).op ≫ φ a = φ b := by
    intro a b h
    show Spec.map (CommRingCat.ofHom (transition h)) ≫
      Spec.map (CommRingCat.ofHom (toStage s R₁ a.2.2)) = _
    rw [← Spec.map_comp]
    exact congrArg Spec.map (CommRingCat.hom_ext (transition_comp_toStage a.2.2 h))
  have hπ : ∀ a : Idx s, c.π.app (Opposite.op a) ≫ φ a = specAlg R₁ K' := by
    intro a
    show Spec.map (CommRingCat.ofHom (toFrac K' a.2.1)) ≫
      Spec.map (CommRingCat.ofHom (toStage s R₁ a.2.2)) = _
    rw [← Spec.map_comp]
    exact congrArg Spec.map (CommRingCat.hom_ext (toFrac_comp_toStage a.2.1 a.2.2))
  let s₀ : Idx s := ⟨s, hs, dvd_rfl⟩
  let i₀ : (Idx s)ᵒᵖ := Opposite.op s₀
  let Z : Over (D.obj i₀) := Over.mk (pullback.snd f (φ s₀))
  have hsepgen : IsSeparated (pullback.snd f (specAlg R₁ K')) := inferInstance
  have hZsep : IsSeparated ((Over.pullback (c.π.app i₀)).obj Z).hom := by
    have h : IsSeparated (pullback.snd f (c.π.app i₀ ≫ φ s₀)) := by
      rw [hπ s₀]; exact hsepgen
    exact (snd_snd_iff (P := @IsSeparated) f (φ s₀) (c.π.app i₀)).mpr h
  haveI : CompactSpace (D.obj i₀) := inferInstanceAs (CompactSpace (Spec _))
  haveI : QuasiSeparatedSpace (D.obj i₀) := inferInstanceAs (QuasiSeparatedSpace (Spec _))
  haveI : QuasiCompact Z.hom := inferInstanceAs (QuasiCompact (pullback.snd f (φ s₀)))
  haveI : QuasiSeparated Z.hom := inferInstanceAs (QuasiSeparated (pullback.snd f (φ s₀)))
  haveI : LocallyOfFinitePresentation Z.hom :=
    inferInstanceAs (LocallyOfFinitePresentation (pullback.snd f (φ s₀)))
  haveI : CompactSpace Z.left := QuasiCompact.compactSpace_of_compactSpace Z.hom
  haveI : QuasiSeparatedSpace Z.left := quasiSeparatedSpace_of_quasiSeparated Z.hom
  obtain ⟨i₁, g₁, hsep⟩ := exists_isSeparated_overPullback_of_isLimit D c hc i₀ Z
  let Xi : Over (D.obj i₁) := (Over.pullback (D.map g₁)).obj Z
  have hZfp : FinitePresentation Z.hom := ⟨inferInstance, inferInstance, inferInstance⟩
  have hXifp : FinitePresentation Xi.hom := finitePresentation_overPullbackObj _ Z hZfp
  haveI : IsSeparated Xi.hom := hsep
  haveI : QuasiSeparatedSpace (D.obj i₁) := inferInstanceAs (QuasiSeparatedSpace (Spec _))
  haveI : IsNoetherian (D.obj i₁) :=
    isNoetherian_Spec.mpr (show IsNoetherianRing (Localization.Away i₁.unop.1) from inferInstance)
  have hXiprop : IsProper ((Over.pullback (c.π.app i₁)).obj Xi).hom := by
    have h1 : IsProper (pullback.snd f (c.π.app i₁ ≫ D.map g₁ ≫ φ s₀)) := by
      rw [← Category.assoc, c.w g₁, hπ s₀]; exact hgen
    exact (snd_snd_iff (P := @IsProper) _ _ _).mpr ((snd_snd_iff (P := @IsProper) _ _ _).mpr h1)
  obtain ⟨i₂, g₂, hprop⟩ :=
    exists_isProper_overPullbackObj_of_isLimit_of_isNoetherian D c hc i₁ Xi hXifp
  let t₀ : Idx s := i₂.unop
  have hle : s₀ ≤ t₀ := leOfHom (g₂ ≫ g₁).unop
  have hcomp : (D.map g₂ ≫ D.map g₁) ≫ φ s₀ = φ t₀ := by
    rw [← D.map_comp]
    have : g₂ ≫ g₁ = (homOfLE hle).op := Subsingleton.elim _ _
    rw [this, hφ hle]
  have hprop' : IsProper (pullback.snd f (φ t₀)) := by
    rw [← hcomp]
    exact (snd_snd_iff (P := @IsProper) f (φ s₀) (D.map g₂ ≫ D.map g₁)).mp
      ((snd_snd_iff (P := @IsProper) Z.hom (D.map g₁) (D.map g₂)).mp hprop)
  refine ⟨t₀.1, t₀.2.1, fun t ht R₃ _ _ _ _ _ => ?_⟩
  have hψ := snd_comp_of (P := @IsProper) f (φ t₀)
    (Spec.map (CommRingCat.ofHom (stageTo ht R₃))) hprop'
  have heq : specAlg R₁ R₃ = Spec.map (CommRingCat.ofHom (stageTo ht R₃)) ≫ φ t₀ := by
    show _ = Spec.map (CommRingCat.ofHom (stageTo ht R₃)) ≫
      Spec.map (CommRingCat.ofHom (toStage s R₁ t₀.2.2))
    rw [← Spec.map_comp]
    exact congrArg Spec.map (CommRingCat.hom_ext (stageTo_comp_toStage t₀.2.2 ht R₃).symm)
  rw [heq]
  exact hψ

end KLOS.MordellWeil.Weak.Spreading.E2c

end
