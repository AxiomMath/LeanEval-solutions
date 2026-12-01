module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.MordellWeil.Weak.Spreading.E2c.Scheme
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.MordellWeil.Weak.Spreading.E1.Schemes

set_option maxSynthPendingDepth 3

/-!
# Equality of morphisms spreads out (EGA IV₃ 8.8.2.5)

Two morphisms `f, g : X ⟶ Y` over `Spec R₁` (`X`, `Y` of finite presentation) that agree over
`Spec K' = lim Spec R[1/t]` agree over `Spec R[1/t]` for all `t` divisible by some `t₀ ≠ 0`.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

namespace KLOS.MordellWeil.Weak.Spreading.E2a

open KLOS.MordellWeil.Weak.Spreading.E2c

/-- Pullback along a composite: equality of the two-step pullbacks is equivalent to equality of the
one-step pullbacks. -/
theorem pullback_map_eq_iff_comp {A B C : Scheme.{u}} (a : A ⟶ B) (b : B ⟶ C) {X Y : Over C}
    (f g : X ⟶ Y) :
    (Over.pullback a).map ((Over.pullback b).map f) =
      (Over.pullback a).map ((Over.pullback b).map g) ↔
    (Over.pullback (a ≫ b)).map f = (Over.pullback (a ≫ b)).map g := by
  have n1 := (Over.pullbackComp a b).hom.naturality f
  have n2 := (Over.pullbackComp a b).hom.naturality g
  simp only [Functor.comp_map] at n1 n2
  constructor
  · intro h
    rw [← cancel_mono ((Over.pullbackComp a b).hom.app Y), n1, n2, h]
  · intro h
    rw [← cancel_epi ((Over.pullbackComp a b).hom.app X), ← n1, ← n2, h]

/-- **Equality of morphisms spreads out** (EGA IV₃ 8.8.2.5). -/
theorem exists_eq_stage {R : Type u} [CommRing R] [IsDomain R] [IsNoetherianRing R]
    {K' : Type u} [Field K'] [Algebra R K'] [IsFractionRing R K']
    {s : R} (hs : s ≠ 0) {R₁ : Type u} [CommRing R₁] [Algebra R R₁] [IsLocalization.Away s R₁]
    [Algebra R₁ K'] [IsScalarTower R R₁ K']
    (X Y : Over (Spec (.of R₁))) [LocallyOfFinitePresentation X.hom] [QuasiCompact X.hom]
    [QuasiSeparated X.hom] [LocallyOfFinitePresentation Y.hom] [QuasiCompact Y.hom]
    [QuasiSeparated Y.hom] (f g : X ⟶ Y)
    (h : (Over.pullback (specAlg R₁ K')).map f = (Over.pullback (specAlg R₁ K')).map g) :
    ∃ t₀ : R, t₀ ≠ 0 ∧ ∀ t : R, t₀ ∣ t → ∀ (R₃ : Type u) [CommRing R₃] [Algebra R R₃]
      [IsLocalization.Away t R₃] [Algebra R₁ R₃] [IsScalarTower R R₁ R₃],
      (Over.pullback (specAlg R₁ R₃)).map f = (Over.pullback (specAlg R₁ R₃)).map g := by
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
  have hXfp : FinitePresentation X.hom := ⟨inferInstance, inferInstance, inferInstance⟩
  have hYfp : FinitePresentation Y.hom := ⟨inferInstance, inferInstance, inferInstance⟩
  let Xi : Over (D.obj i₀) := (Over.pullback (φ s₀)).obj X
  let Yi : Over (D.obj i₀) := (Over.pullback (φ s₀)).obj Y
  have hXi : FinitePresentation Xi.hom := KLOS.E1.fp_pullback _ hXfp
  have hYi : FinitePresentation Yi.hom := KLOS.E1.fp_pullback _ hYfp
  haveI : CompactSpace (D.obj i₀) := inferInstanceAs (CompactSpace (Spec _))
  haveI : QuasiSeparatedSpace (D.obj i₀) := inferInstanceAs (QuasiSeparatedSpace (Spec _))
  haveI : ∀ i : (Idx s)ᵒᵖ, CompactSpace (D.obj i) := fun i => inferInstanceAs (CompactSpace (Spec _))
  haveI : ∀ i : (Idx s)ᵒᵖ, QuasiSeparatedSpace (D.obj i) :=
    fun i => inferInstanceAs (QuasiSeparatedSpace (Spec _))
  haveI : ∀ {a b : (Idx s)ᵒᵖ} (t : a ⟶ b), IsAffineHom (D.map t) := fun t => inferInstance
  obtain ⟨j, hij, hj⟩ := AlgebraicGeometry.LimitDescent.eventually_eq_of_baseChange_eq_of_small D c hc
    s₀ Xi Yi (KLOS.E1.compactSpace_of_fp D hXi) (KLOS.E1.quasiSeparatedSpace_of_fp D hXi)
    (KLOS.E1.compactSpace_of_fp D hYi) (KLOS.E1.quasiSeparatedSpace_of_fp D hYi) hXi.1 hYi.1
    ((Over.pullback (φ s₀)).map f) ((Over.pullback (φ s₀)).map g)
    (by
      rw [pullback_map_eq_iff_comp, hπ]
      exact h)
  let t₀ : Idx s := j
  refine ⟨t₀.1, t₀.2.1, fun t ht R₃ _ _ _ _ _ => ?_⟩
  have hcomp : D.map (homOfLE hij).op ≫ φ s₀ = φ t₀ := hφ hij
  have heq : specAlg R₁ R₃ = Spec.map (CommRingCat.ofHom (stageTo ht R₃)) ≫ φ t₀ := by
    show _ = Spec.map (CommRingCat.ofHom (stageTo ht R₃)) ≫
      Spec.map (CommRingCat.ofHom (toStage s R₁ t₀.2.2))
    rw [← Spec.map_comp]
    exact congrArg Spec.map (CommRingCat.hom_ext (stageTo_comp_toStage t₀.2.2 ht R₃).symm)
  rw [heq, ← hcomp]
  exact (pullback_map_eq_iff_comp _ _ f g).1
    (congrArg (Over.pullback _).map ((pullback_map_eq_iff_comp _ _ f g).1 hj))

end KLOS.MordellWeil.Weak.Spreading.E2a

end
