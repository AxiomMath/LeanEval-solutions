module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.AbelianVariety.Inverse.KerTrivial

set_option maxSynthPendingDepth 3

/-!
# The `Ω`-points of the kernel of an isogeny form a finite group
-/

@[expose] public noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
  CategoryTheory.CartesianMonoidalCategory AlgebraicGeometry MonObj

namespace KLOS.AV

variable {L : Type u} [Field L] (Ω : Type u) [Field Ω] [Algebra L Ω]
  {A B : Over (Spec (.of L))} [GrpObj A] [GrpObj B] (φ : A ⟶ B) [IsMonHom φ]

/-- `Spec Ω` as an object over `Spec L`. -/
def ΩObj : Over (Spec (.of L)) := Over.mk (specΩ Ω)

/-- The `Ω`-points of `A` killed by `φ`. -/
def kerPts : Subgroup (ΩObj Ω ⟶ A) where
  carrier := {a | a ≫ φ = 1}
  mul_mem' := by
    rintro a b (ha : a ≫ φ = 1) (hb : b ≫ φ = 1)
    show (a * b) ≫ φ = 1
    rw [MonObj.mul_comp, ha, hb, _root_.mul_one]
  one_mem' := by
    show (1 : ΩObj Ω ⟶ A) ≫ φ = 1
    simp
  inv_mem' := by
    rintro a (ha : a ≫ φ = 1)
    show a⁻¹ ≫ φ = 1
    rw [GrpObj.inv_comp, ha, _root_.inv_one]

theorem finite_kerPts [IsAlgClosed Ω] [IsFinite (KLOS.Descent.kerHom φ)] :
    Finite (kerPts Ω φ) := by
  let K := kerObj φ
  haveI : IsFinite K.hom := inferInstanceAs (IsFinite (KLOS.Descent.kerHom φ))
  haveI : IsFinite (pullback.snd K.hom (specΩ Ω)) := inferInstance
  haveI : LocallyOfFiniteType (pullback.snd K.hom (specΩ Ω)) := inferInstance
  have hfin : Finite {s : Spec (.of Ω) ⟶ pullback K.hom (specΩ Ω) //
      s ≫ pullback.snd K.hom (specΩ Ω) = 𝟙 _} := by
    have h1 : Set.Finite ((pullback.snd K.hom (specΩ Ω)) ⁻¹' {IsLocalRing.closedPoint Ω}) :=
      Scheme.Hom.finite_preimage_singleton _ _
    have h2 : (pullback.snd K.hom (specΩ Ω)) ⁻¹' {IsLocalRing.closedPoint Ω} = Set.univ := by
      ext x; simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_univ, iff_true]
      exact Subsingleton.elim _ _
    rw [h2] at h1
    haveI : Finite (closedPoints ↑(pullback K.hom (specΩ Ω) : Scheme)) :=
      (Set.Finite.subset h1 (Set.subset_univ _)).to_subtype
    exact Finite.of_equiv _ (pointEquivClosedPoint (pullback.snd K.hom (specΩ Ω))).symm
  have hcond : ∀ a : kerPts Ω φ, a.1.left ≫ φ.left = specΩ Ω ≫ unitSec B := by
    intro a
    have h := congr_arg (·.left) a.2
    have h' : a.1.left ≫ φ.left = (ΩObj Ω).hom ≫ unitSec B := by
      have := h
      rw [Hom.one_def] at this
      exact this
    exact h'
  have hK : ∀ a : kerPts Ω φ, ∃ c : Spec (.of Ω) ⟶ K.left,
      c ≫ (kerι φ).left = a.1.left ∧ c ≫ K.hom = specΩ Ω := by
    intro a
    refine ⟨pullback.lift a.1.left (specΩ Ω) (hcond a), pullback.lift_fst _ _ _, ?_⟩
    change pullback.lift a.1.left (specΩ Ω) (hcond a) ≫ (kerι φ).left ≫ A.hom
      = specΩ Ω
    exact (pullback.lift_fst_assoc _ _ _ _).trans (Over.w a.1)
  choose c hc1 hc2 using hK
  let F : kerPts Ω φ → {s : Spec (.of Ω) ⟶ pullback K.hom (specΩ Ω) //
      s ≫ pullback.snd K.hom (specΩ Ω) = 𝟙 _} := fun a =>
    ⟨pullback.lift (c a) (𝟙 _) (by rw [hc2 a, Category.id_comp]), pullback.lift_snd _ _ _⟩
  refine Finite.of_injective F fun a b hab => ?_
  have key : ∀ a, (F a).1 ≫ pullback.fst K.hom (specΩ Ω) ≫ (kerι φ).left =
      a.1.left := fun a => by
    rw [← Category.assoc, show (F a).1 ≫ pullback.fst K.hom (specΩ Ω) = c a from
      pullback.lift_fst _ _ _]
    exact hc1 a
  exact Subtype.ext (Over.OverMorphism.ext ((key a).symm.trans
    ((congr_arg (fun s => s.1 ≫ pullback.fst K.hom (specΩ Ω) ≫ (kerι φ).left)
      hab).trans (key b))))

/-- Lagrange: the finite group of `Ω`-points of `ker φ` is killed by its order. -/
theorem exists_exponent [IsAlgClosed Ω] [IsCommMonObj A] [IsFinite (KLOS.Descent.kerHom φ)] :
    ∃ d : ℕ, 0 < d ∧ ∀ a : Spec (.of Ω) ⟶ A.left, a ≫ A.hom = specΩ Ω →
      a ≫ φ.left = specΩ Ω ≫ unitSec B → a ≫ (mulN A d).left = specΩ Ω ≫ unitSec A := by
  haveI := finite_kerPts Ω φ
  refine ⟨Nat.card (kerPts Ω φ), Nat.card_pos, fun a ha1 ha2 => ?_⟩
  let a' : ΩObj Ω ⟶ A := Over.homMk a ha1
  have ha' : a' ∈ kerPts Ω φ := by
    show a' ≫ φ = 1
    ext
    rw [Hom.one_def]
    exact ha2
  have h1 : (⟨a', ha'⟩ : kerPts Ω φ) ^ Nat.card (kerPts Ω φ) = 1 := pow_card_eq_one'
  have h2 : a' ^ Nat.card (kerPts Ω φ) = 1 := by
    have := congr_arg Subtype.val h1
    exact this
  have h3 : a' ≫ mulN A (Nat.card (kerPts Ω φ)) = 1 := by
    rw [mulN, GrpObj.comp_zpow, Category.comp_id, zpow_natCast]
    exact h2
  have h4 := congr_arg (·.left) h3
  rw [Hom.one_def] at h4
  exact h4

end KLOS.AV

end
