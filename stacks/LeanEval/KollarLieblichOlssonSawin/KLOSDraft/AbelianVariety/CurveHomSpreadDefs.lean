module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.TraceK

set_option maxSynthPendingDepth 3

/-!
# Definitions for the generic fibre of an `A`-scheme (node C2, `CurveHomSteps`)

`Jgen J` is the generic fibre `𝒥_F` of a scheme `𝒥` over `Spec A` (`F = Frac A`), with the
projection `genFst`, the induced map `genPt` on points, and the restriction `genRestrict` of a
section over `A` to `F`.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry
  CartesianMonoidalCategory KLOS.Neron.Spec KLOS.Descent

universe u

namespace KLOS.Descent

variable {k : Type u} [Field k] {A : Type u} [CommRing A] [Algebra k A] [IsDomain A]

/-- `Spec F ⟶ Spec A`, `F = Frac A`. -/
def genMap (A : Type u) [CommRing A] [IsDomain A] :
    Spec (CommRingCat.of (FractionRing A)) ⟶ Spec (CommRingCat.of A) :=
  Spec.map (CommRingCat.ofHom (algebraMap A (FractionRing A)))

/-- the generic fibre `𝒥_F` of a scheme over `Spec A`. -/
def Jgen (J : Over (Spec (CommRingCat.of A))) : Over (Spec (CommRingCat.of (FractionRing A))) :=
  (Over.pullback (genMap A)).obj J

instance Jgen.grp (J : Over (Spec (CommRingCat.of A))) [GrpObj J] : GrpObj (Jgen J) :=
  ((Over.pullback (genMap A)).mapGrp.obj (.mk J)).grp

/-- the projection `𝒥_F ⟶ 𝒥`. -/
def genFst (J : Over (Spec (CommRingCat.of A))) : (Jgen J).left ⟶ J.left :=
  pullback.fst J.hom (genMap A)

theorem genFst_comp (J : Over (Spec (CommRingCat.of A))) :
    genFst J ≫ J.hom = (Jgen J).hom ≫ genMap A := pullback.condition

/-- A point of `𝒥_F` over `F` gives a point of `𝒥` over `F`. -/
def genPt (J : Over (Spec (CommRingCat.of A))) [GrpObj J]
    (p : PtsAt (Jgen J) (RingHom.id (FractionRing A))) :
    PtsAt J (algebraMap A (FractionRing A)) :=
  Over.homMk (p.left ≫ genFst J) (by
    have h1 : p.left ≫ (Jgen J).hom = 𝟙 (Spec (CommRingCat.of (FractionRing A))) := by
      have := Over.w p
      simpa [← Spec.map_id] using this
    rw [Category.assoc, genFst_comp, ← Category.assoc, h1]
    exact Category.id_comp _)

/-- restriction of a section over `A` to `F`. -/
def genRestrict (J : Over (Spec (CommRingCat.of A))) [GrpObj J] :
    PtsAt J (algebraMap A A) →* PtsAt J (algebraMap A (FractionRing A)) :=
  PtsAt.map J (algebraMap A (FractionRing A))
    (show (algebraMap A (FractionRing A)).comp (algebraMap A A) = _ by ext; simp)

end KLOS.Descent

end
