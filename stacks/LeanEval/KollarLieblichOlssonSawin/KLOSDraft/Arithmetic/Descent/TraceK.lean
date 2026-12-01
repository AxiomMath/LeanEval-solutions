module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.TraceMaxGeneric
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.TraceEval
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.TraceDivisible
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.AbelianVariety.CurveConnect
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.AbelianVariety.FibreRigidity

set_option maxSynthPendingDepth 3

/-!
# K (`pointwise_trace`), split into named sub-lemmas

* `curve_hom` (C2 + C3'): one curve step. A curve datum joining `w₀, w` and `ψ(w₀) = 1` give, over a
  basic open `U_f`, an abelian variety `Alb` (the Jacobian), a homomorphism `λ : Alb × U_f ⟶ 𝒥_f` and
  `x ∈ Alb(k)` with `ψ(w)|_{U_f} = λ(x)`.  Proof: extend `ψ ∘ (g × id)` over `C̃_F` (AV-D curve
  extension), `jacobian_albanese` over `F = Frac A`, spread the hom from `F` to `U_f`
  (`TraceSpread*`, `exists_π_app_comp_eq_of_locallyOfFinitePresentation`).
* `lam_factor` (N7 replaced by `exists_constant_factor`): maximality of the trace turns `λ` into
  `λ^N = τ ∘ h` on `U_f`.
* `eq_of_map_eq`: separatedness.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry
  CartesianMonoidalCategory KLOS.Neron.Spec KLOS.AV

universe u

namespace KLOS.Descent

variable {k : Type u} [Field k] {A : Type u} [CommRing A] [Algebra k A]

/-- the projection `𝒥|_{U_f} ⟶ 𝒥`. -/
def fstLoc (f : A) (J : Over (Spec (CommRingCat.of A))) : (Jloc f J).left ⟶ J.left :=
  pullback.fst J.hom (locMap f)

theorem fstLoc_comp (f : A) (J : Over (Spec (CommRingCat.of A))) :
    fstLoc f J ≫ J.hom = (Jloc f J).hom ≫ locMap f := pullback.condition

/-- A point of `𝒥|_{U_f}` over `A_f` (as a section) gives a point of `𝒥` over `A_f`. -/
def locPt (f : A) (J : Over (Spec (CommRingCat.of A))) [GrpObj J]
    (p : PtsAt (Jloc f J) (RingHom.id (Localization.Away f))) :
    PtsAt J (algebraMap A (Localization.Away f)) :=
  Over.homMk (p.left ≫ fstLoc f J) (by
    have h1 : p.left ≫ (Jloc f J).hom = 𝟙 (Spec (CommRingCat.of (Localization.Away f))) := by
      have := Over.w p
      simpa [← Spec.map_id] using this
    rw [Category.assoc, fstLoc_comp, ← Category.assoc, h1]
    exact Category.id_comp _)

/-- restriction of a section over `A` to `A_f`. -/
def restrictPt (f : A) (J : Over (Spec (CommRingCat.of A))) [GrpObj J] :
    PtsAt J (algebraMap A A) →* PtsAt J (algebraMap A (Localization.Away f)) :=
  PtsAt.map J (algebraMap A (Localization.Away f))
    (show (algebraMap A (Localization.Away f)).comp (algebraMap A A) = _ by ext; simp)

theorem isDominant_loc [IsDomain A] (f : A) (hf : f ≠ 0) :
    IsDominant (Spec.map (CommRingCat.ofHom (algebraMap A (Localization.Away f)))) := by
  have hu : IsUnit (algebraMap A (FractionRing A) f) :=
    isUnit_iff_ne_zero.mpr (by simpa using hf)
  let g : Localization.Away f →+* FractionRing A := IsLocalization.Away.lift f hu
  have hg : g.comp (algebraMap A (Localization.Away f)) = algebraMap A (FractionRing A) := by
    ext x; simp [g, IsLocalization.Away.lift]
  have : Spec.map (CommRingCat.ofHom (algebraMap A (FractionRing A))) =
      Spec.map (CommRingCat.ofHom g) ≫ Spec.map (CommRingCat.ofHom (algebraMap A (Localization.Away f))) := by
    rw [← Spec.map_comp]; congr 1; ext x; exact (congrArg (fun t => t x) hg).symm
  haveI : IsDominant (Spec.map (CommRingCat.ofHom g) ≫ Spec.map (CommRingCat.ofHom (algebraMap A (Localization.Away f)))) := by
    rw [← this]; exact Scheme.Modules.specMap_fraction_isDominant A (FractionRing A)
  exact IsDominant.of_comp (Spec.map (CommRingCat.ofHom g)) _

/-- Separatedness: two points of `𝒥` over `A` with the same restriction to `A_f` coincide. -/
theorem eq_of_map_eq [IsDomain A] (f : A) (hf : f ≠ 0)
    (J : Over (Spec (CommRingCat.of A))) [GrpObj J] [IsSeparated J.hom]
    (s t : PtsAt J (algebraMap A A))
    (h : restrictPt f J s = restrictPt f J t) :
    s = t := by
  haveI := isDominant_loc f hf
  haveI : IsReduced (Over.mk (Spec.map (CommRingCat.ofHom (algebraMap A A)))).left :=
    (inferInstance : IsReduced (Spec (CommRingCat.of A)))
  refine Over.OverMorphism.ext ?_
  refine ext_of_isDominant_of_isSeparated J.hom ((Over.w s).trans (Over.w t).symm)
    (Spec.map (CommRingCat.ofHom (algebraMap A (Localization.Away f)))) ?_
  have := congrArg Over.Hom.left h
  simpa [restrictPt, PtsAt.map, ptsHom] using this

theorem constPtsMap_id_eq_ptOfAlgHom {R : Type u} [CommRing R] [Algebra k R] (φ : R →ₐ[k] k) :
    constPtsMap φ (𝟙 (Over.mk (specStruct k R))) = KLOS.AV.ptOfAlgHom φ := by
  apply Over.OverMorphism.ext
  simp [constPtsMap, KLOS.AV.ptOfAlgHom]

theorem exists_alg_of_pt {R : Type u} [CommRing R] [Algebra k R]
    (w : constPts (Over.mk (specStruct k R)) k) :
    ∃ φ : R →ₐ[k] k, w = KLOS.AV.ptOfAlgHom φ := by
  obtain ⟨g, hg⟩ := Spec.map_surjective w.left
  have hw : w.left ≫ specStruct k R = specStruct k k := by simpa using Over.w w
  rw [← hg] at hw
  unfold specStruct at hw
  rw [← Spec.map_comp] at hw
  have hc := Spec.map_injective hw
  refine ⟨{ g.hom with commutes' := fun x => ?_ }, ?_⟩
  · exact congrArg (fun t => t.hom x) hc
  · apply Over.OverMorphism.ext
    simp [KLOS.AV.ptOfAlgHom, ← hg]

theorem mul_fstLoc (f : A) (J : Over (Spec (CommRingCat.of A))) [GrpObj J] :
    (MonObj.mul (X := Jloc f J)).left ≫ fstLoc f J =
      pullback.lift (pullback.fst (Jloc f J).hom (Jloc f J).hom ≫ fstLoc f J)
        (pullback.snd (Jloc f J).hom (Jloc f J).hom ≫ fstLoc f J) (by
          rw [Category.assoc, Category.assoc, fstLoc_comp, ←Category.assoc,
            ← Category.assoc, pullback.condition]) ≫ (MonObj.mul (X := J)).left := by
  have h : (MonObj.mul (X := Jloc f J)) =
      Functor.LaxMonoidal.μ (Over.pullback (locMap f)) J J ≫ (Over.pullback (locMap f)).map (MonObj.mul (X := J)) :=
    rfl
  rw [h, Over.comp_left]
  change ((Functor.LaxMonoidal.μ (Over.pullback (locMap f)) J J).left ≫
    ((Over.pullback (locMap f)).map (MonObj.mul (X := J))).left) ≫ pullback.fst J.hom (locMap f) = _
  rw [Category.assoc, pullbackMap_left_fst, ← Category.assoc]
  congr 1
  apply pullback.hom_ext
  · erw [pullback.lift_fst]
    simp only [Category.assoc]
    exact Over.μ_pullback_left_fst_fst (f := locMap f) J J
  · erw [pullback.lift_snd]
    simp only [Category.assoc]
    exact Over.μ_pullback_left_fst_snd (f := locMap f) J J

/-- `locPt` is multiplicative. -/
theorem locPt_mul (f : A) (J : Over (Spec (CommRingCat.of A))) [GrpObj J]
    (p q : PtsAt (Jloc f J) (RingHom.id (Localization.Away f))) :
    locPt f J (p * q) = locPt f J p * locPt f J q := by
  apply Over.OverMorphism.ext
  simp only [locPt, Hom.mul_def, Over.comp_left, Over.homMk_left]
  rw [Category.assoc, mul_fstLoc, ← Category.assoc]
  congr 1
  apply pullback.hom_ext
  · simp only [Over.lift_left, Category.assoc]
    erw [pullback.lift_fst, pullback.lift_fst]
    erw [pullback.lift_fst_assoc]
    rfl
  · simp only [Over.lift_left, Category.assoc]
    erw [pullback.lift_snd, pullback.lift_snd]
    erw [pullback.lift_snd_assoc]
    rfl

theorem locPt_one (f : A) (J : Over (Spec (CommRingCat.of A))) [GrpObj J] :
    locPt f J (1 : PtsAt (Jloc f J) (RingHom.id (Localization.Away f))) = 1 := by
  apply Over.OverMorphism.ext
  have h := KLOS.AV.unit_pullback_left_fst (locMap f) J
  simp only [locPt, fstLoc, Hom.one_def, Over.comp_left, Over.homMk_left, Category.assoc]
  erw [Category.assoc, h]
  change Spec.map _ ≫ _ ≫ _ = Spec.map _ ≫ _
  simp [locMap]

theorem locPt_pow (f : A) (J : Over (Spec (CommRingCat.of A))) [GrpObj J]
    (p : PtsAt (Jloc f J) (RingHom.id (Localization.Away f))) (n : ℕ) :
    locPt f J (p ^ n) = locPt f J p ^ n := by
  induction n with
  | zero => simpa using locPt_one f J
  | succ n ih => rw [pow_succ, locPt_mul, ih, pow_succ]

theorem constPtsMap_pow {X : Over (Spec (CommRingCat.of k))} [GrpObj X] {A₁ A₂ : Type u}
    [CommRing A₁] [Algebra k A₁] [CommRing A₂] [Algebra k A₂] (g : A₁ →ₐ[k] A₂)
    (a : constPts X A₁) (n : ℕ) : constPtsMap g (a ^ n) = constPtsMap g a ^ n := by
  unfold constPtsMap
  exact (MonObj.comp_pow _ _ _)

end KLOS.Descent

end
