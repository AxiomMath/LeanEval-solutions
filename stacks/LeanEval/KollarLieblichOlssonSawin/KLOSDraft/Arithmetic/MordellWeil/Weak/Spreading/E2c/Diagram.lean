module

public import Mathlib.RingTheory.Localization.Away.Basic
public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.AlgebraicGeometry.Scheme
public import Mathlib.Algebra.Category.Ring.Colimits

set_option maxSynthPendingDepth 3

/-!
# The directed system `R[1/t]` (`s ∣ t`, `t ≠ 0`) with colimit `Frac R`

For a domain `R`, `s : R` and `K' = Frac R`, the rings `R[1/t]` for `t ≠ 0` with `s ∣ t` form a
directed system whose colimit is `K'`; hence `Spec K' = lim Spec R[1/t]` (used to apply the
limit theorems of EGA IV₃ §8).
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

namespace KLOS.MordellWeil.Weak.Spreading.E2c

variable {R : Type u} [CommRing R] [IsDomain R]

/-- Indices of the system: nonzero multiples of `s`. -/
def Idx (s : R) : Type u := {t : R // t ≠ 0 ∧ s ∣ t}

instance (s : R) : Preorder (Idx s) where
  le a b := a.1 ∣ b.1
  le_refl a := dvd_rfl
  le_trans _ _ _ := dvd_trans

theorem Idx.le_iff {s : R} {a b : Idx s} : a ≤ b ↔ a.1 ∣ b.1 := Iff.rfl

instance (s : R) : IsDirectedOrder (Idx s) where
  directed a b := ⟨⟨a.1 * b.1, mul_ne_zero a.2.1 b.2.1, a.2.2.mul_right _⟩,
    Dvd.intro _ rfl, Dvd.intro_left _ rfl⟩

theorem Idx.nonempty {s : R} (hs : s ≠ 0) : Nonempty (Idx s) := ⟨⟨s, hs, dvd_rfl⟩⟩

/-- The transition map `R[1/a] → R[1/b]` for `a ∣ b`. -/
def transition {a b : R} (h : a ∣ b) : Localization.Away a →+* Localization.Away b :=
  IsLocalization.Away.lift a (g := algebraMap R (Localization.Away b))
    (isUnit_of_dvd_unit (map_dvd _ h) (IsLocalization.Away.algebraMap_isUnit b))

theorem transition_algebraMap {a b : R} (h : a ∣ b) (x : R) :
    transition h (algebraMap R _ x) = algebraMap R (Localization.Away b) x :=
  IsLocalization.Away.lift_eq _ _ _

theorem transition_comp {a b : R} (h : a ∣ b) :
    (transition h).comp (algebraMap R (Localization.Away a)) = algebraMap R _ :=
  RingHom.ext (transition_algebraMap h)


/-- The diagram `t ↦ R[1/t]`. -/
def locFunctor (s : R) : Idx s ⥤ CommRingCat.{u} where
  obj t := CommRingCat.of (Localization.Away t.1)
  map {a b} h := CommRingCat.ofHom (transition (leOfHom h))
  map_id a := by
    ext : 1
    apply IsLocalization.ringHom_ext (Submonoid.powers a.1)
    ext x
    simp [transition_algebraMap]
  map_comp {a b c} f g := by
    ext : 1
    apply IsLocalization.ringHom_ext (Submonoid.powers a.1)
    ext x
    simp [transition_algebraMap]

variable {K' : Type u} [Field K'] [Algebra R K'] [IsFractionRing R K']

theorem isUnit_algebraMap_of_ne_zero {t : R} (ht : t ≠ 0) : IsUnit (algebraMap R K' t) :=
  (isUnit_iff_ne_zero.mpr ((map_ne_zero_iff _ (IsFractionRing.injective R K')).mpr ht))

/-- The map `R[1/t] → K'`. -/
def toFrac (K' : Type u) [Field K'] [Algebra R K'] [IsFractionRing R K'] {t : R} (ht : t ≠ 0) :
    Localization.Away t →+* K' :=
  IsLocalization.Away.lift t (g := algebraMap R K') (isUnit_algebraMap_of_ne_zero ht)

theorem toFrac_algebraMap {t : R} (ht : t ≠ 0) (x : R) :
    toFrac K' ht (algebraMap R _ x) = algebraMap R K' x :=
  IsLocalization.Away.lift_eq _ _ _

theorem toFrac_comp_transition {a b : R} (ha : a ≠ 0) (hb : b ≠ 0) (h : a ∣ b) :
    (toFrac K' hb).comp (transition h) = toFrac K' ha := by
  apply IsLocalization.ringHom_ext (Submonoid.powers a)
  ext x
  simp [transition_algebraMap, toFrac_algebraMap]

/-- `K'` is the colimit of the `R[1/t]`. -/
def locCocone (s : R) : Cocone (locFunctor s) where
  pt := CommRingCat.of K'
  ι :=
    { app := fun t => CommRingCat.ofHom (toFrac K' t.2.1)
      naturality := fun {a b} h => by
        apply CommRingCat.hom_ext
        exact toFrac_comp_transition (K' := K') a.2.1 b.2.1 (leOfHom h) }

/-- The ring map `R → c.pt` induced by a cocone, independent of the stage. -/
def coconeBase {s : R} (c : Cocone (locFunctor s)) (t : Idx s) : R →+* c.pt :=
  (c.ι.app t).hom.comp (algebraMap R (Localization.Away t.1))

theorem coconeBase_eq {s : R} (c : Cocone (locFunctor s)) (a b : Idx s) :
    coconeBase c a = coconeBase c b := by
  have key : ∀ a b : Idx s, a ≤ b → coconeBase c a = coconeBase c b := by
    intro a b h
    have h1 : c.ι.app a = (locFunctor s).map (homOfLE h) ≫ c.ι.app b := (c.w (homOfLE h)).symm
    ext x
    have h2 := congrArg (fun f => f.hom (algebraMap R (Localization.Away a.1) x)) h1
    refine h2.trans ?_
    show (c.ι.app b).hom (transition h (algebraMap R (Localization.Away a.1) x)) = _
    rw [transition_algebraMap]
    rfl
  obtain ⟨u, hau, hbu⟩ := exists_ge_ge a b
  exact (key a u hau).trans (key b u hbu).symm

theorem isUnit_coconeBase {s : R} (hs : s ≠ 0) (c : Cocone (locFunctor s)) (t : Idx s)
    {x : R} (hx : x ≠ 0) : IsUnit (coconeBase c t x) := by
  let u : Idx s := ⟨x * s, mul_ne_zero hx hs, Dvd.intro_left _ rfl⟩
  have h1 : IsUnit (coconeBase c u (x * s)) :=
    (IsLocalization.Away.algebraMap_isUnit (S := Localization.Away (x * s)) (x * s)).map
      (c.ι.app u).hom
  rw [← coconeBase_eq c t u, map_mul] at h1
  exact isUnit_of_mul_isUnit_left h1

/-- The descended ring map `K' → c.pt`. -/
def descFrac {s : R} (hs : s ≠ 0) (c : Cocone (locFunctor s)) : K' →+* c.pt :=
  IsLocalization.lift (M := nonZeroDivisors R) (g := coconeBase c ⟨s, hs, dvd_rfl⟩)
    (fun y => isUnit_coconeBase hs c _ (nonZeroDivisors.coe_ne_zero y))

theorem descFrac_algebraMap {s : R} (hs : s ≠ 0) (c : Cocone (locFunctor s)) (x : R) :
    descFrac (K' := K') hs c (algebraMap R K' x) = coconeBase c ⟨s, hs, dvd_rfl⟩ x :=
  IsLocalization.lift_eq _ _

/-- `K' = colim R[1/t]`. -/
def locCoconeIsColimit (s : R) (hs : s ≠ 0) : IsColimit (locCocone (K' := K') s) where
  desc c := CommRingCat.ofHom (descFrac hs c)
  fac c t := by
    refine CommRingCat.hom_ext ?_
    have : ((descFrac hs c).comp (toFrac K' t.2.1) : Localization.Away t.1 →+* c.pt) =
        (c.ι.app t).hom := by
      apply IsLocalization.ringHom_ext (Submonoid.powers t.1)
      ext x
      show descFrac hs c (toFrac K' t.2.1 (algebraMap R (Localization.Away t.1) x)) = _
      rw [toFrac_algebraMap, descFrac_algebraMap, coconeBase_eq c ⟨s, hs, dvd_rfl⟩ t]
      rfl
    exact this
  uniq c m hm := by
    refine CommRingCat.hom_ext ?_
    let m' : K' →+* c.pt := m.hom
    have : m' = descFrac hs c := by
      apply IsLocalization.ringHom_ext (nonZeroDivisors R)
      ext x
      have h1 := congrArg (fun f => f.hom (algebraMap R (Localization.Away s) x))
        (hm ⟨s, hs, dvd_rfl⟩)
      have h3 : m.hom (algebraMap R K' x) = (c.ι.app ⟨s, hs, dvd_rfl⟩).hom
          (algebraMap R (Localization.Away s) x) := by
        refine Eq.trans ?_ h1
        show m.hom (algebraMap R K' x) = m.hom (toFrac K' hs (algebraMap R _ x))
        rw [toFrac_algebraMap]
      show m.hom (algebraMap R K' x) = descFrac hs c (algebraMap R K' x)
      rw [h3, descFrac_algebraMap]
      rfl
    exact this

end KLOS.MordellWeil.Weak.Spreading.E2c

end
