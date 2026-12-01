module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Specialization.Jacobian.Constancy
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Specialization.Jacobian.DegreeConstancy
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Specialization.Jacobian.PiecesDefs

set_option maxSynthPendingDepth 3

/-!
# G2.3: degree of a family of line bundles over a connected base

Route.  For `s : X ⟶ Spec M` smooth projective of relative dimension 1, `h : S ⟶ Spec M` with `S`
preconnected and `N` a line bundle class on `F = X ×_M S`:
1. `q = snd : F ⟶ S` is proper, flat, of finite presentation; write `N = [𝓛]`.
2. `D σ = χ(𝓛_σ) - χ(𝒪_σ)` is locally constant on `S` (`isLocallyConstant_fibreχ_sub`).
3. For every field point `x : Spec L ⟶ S`, the degree of `N` restricted to `X ×_M Spec L` is
   `D (x y)` (`pullbackLeftPullbackSndIso`, `ofSchemeDegree_pullback_eq`).
4. A section `b : Spec M ⟶ S` of `h` gives an iso `X ≅ X ×_M Spec M`, so if `N` has degree `0` on
   `b`, then `D (b y) = 0`.
5. `S` preconnected, so `D ≡ 0`, i.e. `N` has degree `0` at every field point.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Polynomial Stacks.SheafOfModules
  ProperFlatFibreEulerCharacteristic

universe u

namespace KLOS.Neron.Spec.R2.G23

variable {M : Type u} [Field M] {X S : Scheme.{u}} (s : X ⟶ Spec (CommRingCat.of M))
  (h : S ⟶ Spec (CommRingCat.of M))

/-- Restriction of the family `X ×_M S` along `x : Y ⟶ S` (same as `famPull`). -/
def pull {Y : Scheme.{u}} (x : Y ⟶ S) : pullback s (x ≫ h) ⟶ pullback s h :=
  pullback.map s (x ≫ h) s h (𝟙 X) x (𝟙 _) (by simp) (by simp)

theorem pull_fst {Y : Scheme.{u}} (x : Y ⟶ S) :
    pull s h x ≫ pullback.fst s h = pullback.fst s (x ≫ h) := by simp [pull]

theorem pull_snd {Y : Scheme.{u}} (x : Y ⟶ S) :
    pull s h x ≫ pullback.snd s h = pullback.snd s (x ≫ h) ≫ x := by simp [pull]

theorem exists_locallyConstant [SmoothOfRelativeDimension 1 s] [IsProper s]
    (N : (pullback s h : Scheme.{u}).picardGroup) :
    ∃ D : S → ℤ, IsLocallyConstant D ∧
      ∀ (L : Type u) [Field L] (x : Spec (CommRingCat.of L) ⟶ S)
        (hd : topologicalKrullDim (pullback s (x ≫ h) : Scheme.{u}) ≤ 1)
        (y : Spec (CommRingCat.of L)),
        Stacks.Picard.ofSchemeDegree L (pullback.snd s (x ≫ h)) hd (pullbackPicardHom (pull s h x) N)
          = D (x y) := by
  haveI : Smooth s := SmoothOfRelativeDimension.smooth 1 s
  haveI := DegConst.smoothOfRelativeDimension_snd s h
  haveI : Smooth (pullback.snd s h) := SmoothOfRelativeDimension.smooth 1 _
  haveI : Flat (pullback.snd s h) := inferInstance
  haveI : IsProper (pullback.snd s h) := inferInstance
  haveI : LocallyOfFinitePresentation (pullback.snd s h) := inferInstance
  obtain ⟨L, hL, hxL⟩ : ∃ (L : (pullback s h : Scheme.{u}).Modules)
      (hL : Stacks.SheafOfModules.IsInvertible (pullback s h : Scheme.{u}).presheaf
        (Stacks.RingedSpace.structureIsSheaf (pullback s h : Scheme.{u}).toRingedSpace) L),
      Stacks.SheafOfModules.picardClass (pullback s h : Scheme.{u}).presheaf
        (Stacks.RingedSpace.structureIsSheaf (pullback s h : Scheme.{u}).toRingedSpace) L hL = N :=
    ⟨_, _, Stacks.Picard.classOf_picardRepresentative (pullback s h : Scheme.{u}).toRingedSpace _⟩
  have hLinv := Stacks.Picard.isInvertible_ringCatSheaf_of_isInvertible L hL
  haveI : L.IsFinitePresentation :=
    Stacks.ModuleDescent.isFinitePresentation_of_isInvertible _ L hLinv
  have hlc := isLocallyConstant_fibreχ_sub (pullback.snd s h) L hLinv
  refine ⟨_, hlc, ?_⟩
  intro L' _ x hd y
  haveI := DegConst.smoothOfRelativeDimension_snd (pullback.snd s h) x
  let e := pullbackLeftPullbackSndIso s h x
  let e' : pullback (pullback.snd s h) x ⟶ pullback s (x ≫ h) := e.hom
  haveI : IsIso e' := inferInstanceAs (IsIso (pullbackLeftPullbackSndIso s h x).hom)
  have hd' : topologicalKrullDim (pullback (pullback.snd s h) x : Scheme.{u}) ≤ 1 :=
    DegConst.topologicalKrullDim_le_one_of_smooth (pullback.snd _ x)
  have hes : e' ≫ pullback.snd s (x ≫ h) = pullback.snd (pullback.snd s h) x :=
    pullbackLeftPullbackSndIso_hom_snd s h x
  haveI : IsProper (e' ≫ pullback.snd s (x ≫ h)) := by rw [hes]; infer_instance
  have h1 := Stacks.Picard.ofSchemeDegree_schemePullbackClass_of_isIso L'
    (pullback.snd s (x ≫ h)) e' hd hd' (pullbackPicardHom (pull s h x) N)
  have h2 := Stacks.Picard.ofSchemeDegree_congr_structureMap L' hes hd'
    (Stacks.Picard.schemePullbackClass e' (pullbackPicardHom (pull s h x) N))
  have h3 := ofSchemeDegree_pullback_eq (pullback.snd s h) x hd' L hL y
  have hef : e' ≫ pull s h x = pullback.fst (pullback.snd s h) x := by
    apply pullback.hom_ext
    · rw [Category.assoc, pull_fst]
      exact pullbackLeftPullbackSndIso_hom_fst s h x
    · rw [Category.assoc, pull_snd, ← Category.assoc, hes]
      exact pullback.condition.symm
  have h4 : Stacks.Picard.schemePullbackClass e' (pullbackPicardHom (pull s h x) N) =
      Stacks.Picard.schemePullbackClass (pullback.fst (pullback.snd s h) x)
        (Stacks.SheafOfModules.picardClass (pullback s h : Scheme.{u}).presheaf
          (Stacks.RingedSpace.structureIsSheaf (pullback s h : Scheme.{u}).toRingedSpace) L hL) := by
    rw [hxL, ← DegConst.pullbackPicardHom_eq_schemePullbackClass,
      ← DegConst.pullbackPicardHom_eq_schemePullbackClass,
      ← pullbackPicardHom_comp_apply, hef]
  rw [← h1]
  erw [h2]
  rw [h4, h3]

/-- The section `X ⟶ X ×_M S` induced by a section `b` of `h`. -/
def secPull (b : Spec (CommRingCat.of M) ⟶ S) (hb : b ≫ h = 𝟙 _) : X ⟶ pullback s h :=
  pullback.lift (𝟙 X) (s ≫ b) (by rw [Category.assoc, hb]; simp)

/-- **Degree zero on all field points of a preconnected base**, given degree zero along one
section. -/
theorem degree_zero_of_section [SmoothOfRelativeDimension 1 s] [IsProper s] [PreconnectedSpace S]
    (N : (pullback s h : Scheme.{u}).picardGroup) (b : Spec (CommRingCat.of M) ⟶ S)
    (hb : b ≫ h = 𝟙 _) (hdeg : pullbackPicardHom (secPull s h b hb) N ∈ picDegZero s)
    (L : Type u) [Field L] (x : Spec (CommRingCat.of L) ⟶ S) :
    pullbackPicardHom (pull s h x) N ∈ picDegZero (pullback.snd s (x ≫ h)) := by
  obtain ⟨D, hD, key⟩ := exists_locallyConstant s h N
  have hX : topologicalKrullDim X ≤ 1 := DegConst.topologicalKrullDim_le_one_of_smooth s
  haveI := DegConst.smoothOfRelativeDimension_snd s (x ≫ h)
  have hY : topologicalKrullDim (pullback s (x ≫ h) : Scheme.{u}) ≤ 1 :=
    DegConst.topologicalKrullDim_le_one_of_smooth (pullback.snd s (x ≫ h))
  -- degree along `b`
  haveI := DegConst.smoothOfRelativeDimension_snd s (b ≫ h)
  have hYb : topologicalKrullDim (pullback s (b ≫ h) : Scheme.{u}) ≤ 1 :=
    DegConst.topologicalKrullDim_le_one_of_smooth (pullback.snd s (b ≫ h))
  have hbiso : IsIso (b ≫ h) := by rw [hb]; infer_instance
  let e : X ⟶ pullback s (b ≫ h) := pullback.lift (𝟙 X) s (by rw [hb]; simp)
  haveI : IsIso (pullback.fst s (b ≫ h)) := (IsPullback.of_hasPullback s (b ≫ h)).isIso_fst_of_isIso
  haveI : IsIso (e ≫ pullback.fst s (b ≫ h)) := by
    have : e ≫ pullback.fst s (b ≫ h) = 𝟙 X := pullback.lift_fst _ _ _
    rw [this]; infer_instance
  haveI : IsIso e := IsIso.of_isIso_comp_right e (pullback.fst s (b ≫ h))
  have hes : e ≫ pullback.snd s (b ≫ h) = s := pullback.lift_snd _ _ _
  haveI : IsProper (e ≫ pullback.snd s (b ≫ h)) := by rw [hes]; infer_instance
  have hef : e ≫ pull s h b = secPull s h b hb := by
    apply pullback.hom_ext
    · rw [Category.assoc, pull_fst]
      exact (pullback.lift_fst _ _ _).trans (pullback.lift_fst _ _ _).symm
    · rw [Category.assoc, pull_snd, ← Category.assoc, hes]
      exact (pullback.lift_snd _ _ _).symm
  obtain ⟨y0⟩ : Nonempty (Spec (CommRingCat.of M)) := inferInstance
  have hb0 : D (b y0) = 0 := by
    rw [← key M b hYb y0]
    have hz := hdeg
    rw [picDegZero, AddSubgroup.mem_iInf] at hz
    have hz := hz inferInstance
    rw [AddSubgroup.mem_iInf] at hz
    have hz := hz hX
    rw [AddMonoidHom.mem_ker, ← hef, pullbackPicardHom_comp_apply,
      DegConst.pullbackPicardHom_eq_schemePullbackClass] at hz
    have h1 := Stacks.Picard.ofSchemeDegree_schemePullbackClass_of_isIso M
      (pullback.snd s (b ≫ h)) e hYb hX (pullbackPicardHom (pull s h b) N)
    have h2 := Stacks.Picard.ofSchemeDegree_congr_structureMap M hes hX
      (Stacks.Picard.schemePullbackClass e (pullbackPicardHom (pull s h b) N))
    exact h1.symm.trans (h2.trans hz)
  rw [picDegZero, AddSubgroup.mem_iInf]
  intro hp
  rw [AddSubgroup.mem_iInf]
  intro hd
  haveI := hp
  rw [AddMonoidHom.mem_ker, key L x hd (IsLocalRing.closedPoint L), ← hb0]
  exact hD.apply_eq_of_preconnectedSpace _ _

end KLOS.Neron.Spec.R2.G23

end
