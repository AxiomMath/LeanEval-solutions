module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Specialization.Defs
public import StacksFrontier.AlgebraicGeometry.GroupScheme.AbelianSchemeFirstCohomologyGenericPoint

set_option maxSynthPendingDepth 3

/-!
# Points of a group scheme over `Spec A` with values in `A`-algebras

For a group scheme `J` over `Spec A` and a ring map `ψ : A →+* B`, `PtsAt J ψ = J(B)` is the group of
morphisms `Spec B ⟶ J` over `Spec A`.  It is functorial in `B` (`PtsAt.map`), and `Sections J = J(A)`
maps to every `J(B)` (`PtsAt.ofSection`).  A section *vanishes at `φ : A → k`* if its image in `J(k)`
is trivial.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry

universe u

namespace KLOS.Neron.Spec

variable {A : Type u} [CommRing A]

/-- Sections `J(A)` of a group scheme `J` over `Spec A`, as a group. -/
abbrev Sections (J : Over (Spec (CommRingCat.of A))) [GrpObj J] : Type u :=
  𝟙_ (Over (Spec (CommRingCat.of A))) ⟶ J

instance (J : Over (Spec (CommRingCat.of A))) [GrpObj J] : Group (Sections J) :=
  Hom.group

/-- `J(B)` for a ring map `ψ : A →+* B`: morphisms `Spec B ⟶ J` over `Spec A`. -/
abbrev PtsAt (J : Over (Spec (CommRingCat.of A))) [GrpObj J] {B : Type u} [CommRing B]
    (ψ : A →+* B) : Type u :=
  (Over.mk (Spec.map (CommRingCat.ofHom ψ)) : Over (Spec (CommRingCat.of A))) ⟶ J

instance (J : Over (Spec (CommRingCat.of A))) [GrpObj J] {B : Type u} [CommRing B]
    (ψ : A →+* B) : Group (PtsAt J ψ) :=
  Hom.group

instance (J : Over (Spec (CommRingCat.of A))) [GrpObj J] [IsCommMonObj J] :
    CommGroup (Sections J) :=
  Hom.commGroup

instance (J : Over (Spec (CommRingCat.of A))) [GrpObj J] [IsCommMonObj J] {B : Type u}
    [CommRing B] (ψ : A →+* B) : CommGroup (PtsAt J ψ) :=
  Hom.commGroup

variable (J : Over (Spec (CommRingCat.of A))) [GrpObj J] {B B' : Type u} [CommRing B] [CommRing B']

/-- The morphism `Spec B' ⟶ Spec B` of `Spec A`-schemes induced by `ρ : B →+* B'`. -/
def ptsHom {ψ : A →+* B} {ψ' : A →+* B'} (ρ : B →+* B') (h : ρ.comp ψ = ψ') :
    (Over.mk (Spec.map (CommRingCat.ofHom ψ')) : Over (Spec (CommRingCat.of A))) ⟶
      Over.mk (Spec.map (CommRingCat.ofHom ψ)) :=
  Over.homMk (Spec.map (CommRingCat.ofHom ρ)) (by
    simp only [Over.mk_hom]
    rw [← Spec.map_comp]
    congr 1
    rw [← h]
    rfl)

/-- Functoriality of `J(B)` in the `A`-algebra `B` (precomposition with `Spec ρ`). -/
def PtsAt.map {ψ : A →+* B} {ψ' : A →+* B'} (ρ : B →+* B') (h : ρ.comp ψ = ψ') :
    PtsAt J ψ →* PtsAt J ψ' where
  toFun s := ptsHom ρ h ≫ s
  map_one' := by simp [Hom.one_def]
  map_mul' s t := by simp [Hom.mul_def, ← Category.assoc, CartesianMonoidalCategory.comp_lift]

/-- The map `J(A) → J(B)` induced by `A → B`. -/
def PtsAt.ofSection (ψ : A →+* B) : Sections J →* PtsAt J ψ where
  toFun s := CartesianMonoidalCategory.toUnit _ ≫ s
  map_one' := by simp [Hom.one_def]
  map_mul' s t := by simp [Hom.mul_def, ← Category.assoc, CartesianMonoidalCategory.comp_lift]

/-- A section `s ∈ J(A)` vanishes at `φ : A → k` if its image in `J(k)` is trivial. -/
def VanishesAt {k : Type u} [Field k] (φ : A →+* k) (s : Sections J) : Prop :=
  PtsAt.ofSection J φ s = 1

@[simp] theorem PtsAt.map_ofSection {ψ : A →+* B} {ψ' : A →+* B'} (ρ : B →+* B')
    (h : ρ.comp ψ = ψ') (s : Sections J) :
    PtsAt.map J ρ h (PtsAt.ofSection J ψ s) = PtsAt.ofSection J ψ' s := by
  simp [PtsAt.map, PtsAt.ofSection]

theorem PtsAt.map_map {B'' : Type u} [CommRing B''] {ψ : A →+* B} {ψ' : A →+* B'}
    {ψ'' : A →+* B''} (ρ : B →+* B') (ρ' : B' →+* B'') (h : ρ.comp ψ = ψ')
    (h' : ρ'.comp ψ' = ψ'') (w : PtsAt J ψ) :
    PtsAt.map J ρ' h' (PtsAt.map J ρ h w) =
      PtsAt.map J (ρ'.comp ρ) (by rw [RingHom.comp_assoc, h, h']) w := by
  simp only [PtsAt.map, MonoidHom.coe_mk, OneHom.coe_mk]
  rw [← Category.assoc]
  congr 1
  ext
  simp only [ptsHom, Over.comp_left, Over.homMk_left, ← Spec.map_comp]
  rfl

theorem PtsAt.map_id {ψ : A →+* B} (w : PtsAt J ψ) :
    PtsAt.map J (RingHom.id B) (RingHom.id_comp ψ) w = w := by
  simp only [PtsAt.map, MonoidHom.coe_mk, OneHom.coe_mk]
  convert Category.id_comp w
  ext
  simp [ptsHom]

theorem PtsAt.map_congr {ψ : A →+* B} {ψ' : A →+* B'} {ρ ρ' : B →+* B'} (e : ρ = ρ')
    (h : ρ.comp ψ = ψ') (h' : ρ'.comp ψ = ψ') (w : PtsAt J ψ) :
    PtsAt.map J ρ h w = PtsAt.map J ρ' h' w := by
  subst e; rfl

end KLOS.Neron.Spec

end
