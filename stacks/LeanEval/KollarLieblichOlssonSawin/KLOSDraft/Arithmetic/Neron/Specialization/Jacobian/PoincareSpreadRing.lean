module

public import Mathlib.Algebra.Category.Ring.Basic
public import Mathlib.CategoryTheory.Filtered.Basic
public import Mathlib.RingTheory.Localization.Away.Basic

set_option maxSynthPendingDepth 3

/-!
# `S⁻¹B` as the filtered colimit of the localizations `B[1/s]`, `s ∈ S`

The index is the divisibility preorder on `S`.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u

namespace KLOS.Neron.Spec.R2.PS

variable {B : Type u} [CommRing B] (S : Submonoid B)

/-- The index preorder: `a ≤ b` iff `a ∣ b`. -/
abbrev Idx : Type u := {s : B // s ∈ S}

instance : Preorder (Idx S) where
  le a b := a.1 ∣ b.1
  le_refl a := dvd_refl a.1
  le_trans _ _ _ h h' := dvd_trans h h'

theorem Idx.le_def {a b : Idx S} : a ≤ b ↔ a.1 ∣ b.1 := Iff.rfl

instance : Nonempty (Idx S) := ⟨⟨1, S.one_mem⟩⟩

instance : IsDirectedOrder (Idx S) where
  directed a b := ⟨⟨a.1 * b.1, S.mul_mem a.2 b.2⟩, dvd_mul_right _ _, dvd_mul_left _ _⟩

instance : IsFiltered (Idx S) := isFiltered_of_directed_le_nonempty _

theorem isUnit_of_dvd {a b : B} (h : a ∣ b) {R : Type u} [CommRing R] [Algebra B R]
    (hb : IsUnit (algebraMap B R b)) : IsUnit (algebraMap B R a) := by
  obtain ⟨c, rfl⟩ := h
  rw [map_mul] at hb
  exact isUnit_of_mul_isUnit_left hb

/-- The transition ring map `B[1/a] → B[1/b]` for `a ∣ b`. -/
def tr {a b : B} (h : a ∣ b) : Localization.Away a →+* Localization.Away b :=
  IsLocalization.Away.lift (S := Localization.Away a) (g := algebraMap B (Localization.Away b)) a
    (isUnit_of_dvd h (IsLocalization.Away.algebraMap_isUnit (S := Localization.Away b) b))

theorem tr_comp {a b : B} (h : a ∣ b) :
    (tr h).comp (algebraMap B (Localization.Away a)) = algebraMap B (Localization.Away b) :=
  IsLocalization.Away.lift_comp _ _

/-- The ring diagram `a ↦ B[1/a]`. -/
def ringDiagram : Idx S ⥤ CommRingCat.{u} where
  obj a := CommRingCat.of (Localization.Away a.1)
  map {a b} h := CommRingCat.ofHom (tr (Idx.le_def S |>.1 h.le))
  map_id a := by
    refine CommRingCat.hom_ext (IsLocalization.ringHom_ext (Submonoid.powers a.1) ?_)
    ext x
    simp [tr]
  map_comp {a b c} f g := by
    refine CommRingCat.hom_ext (IsLocalization.ringHom_ext (Submonoid.powers a.1) ?_)
    ext x
    simp [tr]

section Colim

variable {S} (BS : Type u) [CommRing BS] [Algebra B BS] [IsLocalization S BS]

/-- The structure map `B[1/a] → S⁻¹B`. -/
def toBS (a : Idx S) : Localization.Away a.1 →+* BS :=
  IsLocalization.Away.lift (S := Localization.Away a.1) (g := algebraMap B BS) a.1
    (IsLocalization.map_units BS (⟨a.1, a.2⟩ : S))

theorem toBS_comp (a : Idx S) :
    (toBS BS a).comp (algebraMap B (Localization.Away a.1)) = algebraMap B BS :=
  IsLocalization.Away.lift_comp _ _

theorem toBS_tr {a b : Idx S} (h : a ≤ b) : (toBS BS b).comp (tr (Idx.le_def S |>.1 h)) = toBS BS a := by
  refine IsLocalization.ringHom_ext (Submonoid.powers a.1) ?_
  rw [RingHom.comp_assoc, tr_comp, toBS_comp, toBS_comp]

/-- The cocone with vertex `S⁻¹B`. -/
def cocone : Cocone (ringDiagram S) where
  pt := CommRingCat.of BS
  ι :=
    { app := fun a => CommRingCat.ofHom (toBS BS a)
      naturality := fun a b f => by
        refine CommRingCat.hom_ext (RingHom.ext fun x => ?_)
        exact RingHom.congr_fun (toBS_tr BS f.le) x }

/-- `S⁻¹B` is the colimit of the `B[1/a]`. -/
def isColimitCocone : IsColimit (cocone (S := S) BS) :=
  IsColimit.ofExistsUnique fun t => by
    let a1 : Idx S := ⟨1, S.one_mem⟩
    let g : B →+* t.pt := (t.ι.app a1).hom.comp (algebraMap B (Localization.Away (1 : B)))
    have hleg : ∀ a : Idx S, (t.ι.app a).hom.comp (algebraMap B (Localization.Away a.1)) = g := by
      intro a
      have h1 : a1 ≤ a := (Idx.le_def S).2 (one_dvd _)
      have hn := t.w (homOfLE h1)
      have e1 : (t.ι.app a1).hom = (t.ι.app a).hom.comp (tr (one_dvd a.1)) := by
        have := congrArg (fun m => m.hom) hn
        exact this.symm
      have e2 := tr_comp (one_dvd a.1)
      calc (t.ι.app a).hom.comp (algebraMap B (Localization.Away a.1))
          = (t.ι.app a).hom.comp ((tr (one_dvd a.1)).comp (algebraMap B (Localization.Away (1 : B)))) := by
            rw [e2]
        _ = ((t.ι.app a).hom.comp (tr (one_dvd a.1))).comp (algebraMap B (Localization.Away (1 : B))) :=
            (RingHom.comp_assoc _ _ _).symm
        _ = g := by rw [← e1]; rfl
    have hg : ∀ y : S, IsUnit (g y) := by
      rintro ⟨y, hy⟩
      rw [← RingHom.congr_fun (hleg ⟨y, hy⟩) y]
      show IsUnit ((t.ι.app ⟨y, hy⟩).hom (algebraMap B (Localization.Away y) y))
      exact (IsLocalization.Away.algebraMap_isUnit (S := Localization.Away y) y).map _
    refine ⟨CommRingCat.ofHom (IsLocalization.lift hg), ?_, ?_⟩
    · intro a
      refine CommRingCat.hom_ext ?_
      show (IsLocalization.lift hg).comp (toBS BS a) = (t.ι.app a).hom
      refine IsLocalization.ringHom_ext (Submonoid.powers a.1) ?_
      rw [RingHom.comp_assoc, toBS_comp, IsLocalization.lift_comp]
      exact (hleg a).symm
    · intro m hm
      refine CommRingCat.hom_ext ?_
      have hext : ∀ f f' : BS →+* t.pt, f.comp (algebraMap B BS) = f'.comp (algebraMap B BS) →
          f = f' := fun f f' h => IsLocalization.ringHom_ext S h
      refine hext (m.hom : BS →+* t.pt) (IsLocalization.lift hg) ?_
      rw [IsLocalization.lift_comp]
      have h2 : m.hom.comp (toBS BS a1) = (t.ι.app a1).hom := congrArg (fun m => m.hom) (hm a1)
      calc m.hom.comp (algebraMap B BS)
          = m.hom.comp ((toBS BS a1).comp (algebraMap B (Localization.Away a1.1))) := by
            rw [toBS_comp]
        _ = (m.hom.comp (toBS BS a1)).comp (algebraMap B (Localization.Away a1.1)) :=
            (RingHom.comp_assoc _ _ _).symm
        _ = g := by rw [h2]; rfl

end Colim

end KLOS.Neron.Spec.R2.PS

end
