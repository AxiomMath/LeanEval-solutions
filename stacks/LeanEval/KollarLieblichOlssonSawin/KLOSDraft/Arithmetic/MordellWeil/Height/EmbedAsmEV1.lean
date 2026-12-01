module

public import StacksFrontier.AlgebraicGeometry.GradedSectionRing.Basic

set_option maxSynthPendingDepth 3

/-!
# Power systems and sections along a strong monoidal functor (node `HT-3`, evaluation lemma)
-/

@[expose] public noncomputable section

open CategoryTheory MonoidalCategory Stacks.Monoidal

namespace KLOS.MordellWeil.Height.EV

universe v₁ v₂ u₁ u₂

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D]

/-- The image of a power system under a strong monoidal functor. -/
@[implicit_reducible]
def mapPS (S : PowerSystem C) (G : C ⥤ D) [G.Monoidal] : PowerSystem D where
  gen := G.obj S.gen
  obj n := G.obj (S.obj n)
  objZeroIso := G.mapIso S.objZeroIso ≪≫ (Functor.Monoidal.εIso G).symm
  succIso n := Functor.Monoidal.μIso G _ _ ≪≫ G.mapIso (S.succIso n)

theorem mulIso_map (S : PowerSystem C) (G : C ⥤ D) [G.Monoidal] (a : ℕ) : ∀ b : ℕ,
    Functor.LaxMonoidal.μ G (S.obj a) (S.obj b) ≫ G.map (S.mulIso a b).hom =
      ((mapPS S G).mulIso a b).hom
  | 0 => by
      have h := Functor.LaxMonoidal.right_unitality G (S.obj a)
      show _ = (G.obj (S.obj a) ◁ (G.map S.objZeroIso.hom ≫ (Functor.Monoidal.εIso G).inv)) ≫
        (ρ_ _).hom
      simp only [PowerSystem.mulIso_zero, Iso.trans_hom, whiskerLeftIso_hom, Functor.map_comp,
        whiskerLeft_comp, Category.assoc]
      rw [reassoc_of% (Functor.LaxMonoidal.μ_natural_right G (S.obj a) S.objZeroIso.hom).symm]
      congr 1
      rw [h]
      simp only [Functor.Monoidal.εIso_inv, ← whiskerLeft_comp_assoc]
      simp [Functor.Monoidal.ε_η]
  | b + 1 => by
      have ih := mulIso_map S G a b
      have hassoc := Functor.LaxMonoidal.associativity G (S.obj a) (S.obj b) S.gen
      rw [PowerSystem.mulIso_succ S a b, PowerSystem.mulIso_succ (mapPS S G) a b]
      show Functor.LaxMonoidal.μ G (S.obj a) (S.obj (b + 1)) ≫
        G.map ((S.obj a ◁ (S.succIso b).inv) ≫ (α_ (S.obj a) (S.obj b) S.gen).inv ≫
          ((S.mulIso a b).hom ▷ S.gen) ≫ (S.succIso (a + b)).hom) =
        (G.obj (S.obj a) ◁ (G.map (S.succIso b).inv ≫ (Functor.Monoidal.μIso G _ _).inv)) ≫
          (α_ (G.obj (S.obj a)) (G.obj (S.obj b)) (G.obj S.gen)).inv ≫
          (((mapPS S G).mulIso a b).hom ▷
            G.obj S.gen) ≫
          Functor.LaxMonoidal.μ G (S.obj (a + b)) S.gen ≫ G.map (S.succIso (a + b)).hom
      rw [← ih]
      have hK : (G.obj (S.obj a) ◁ Functor.LaxMonoidal.μ G (S.obj b) S.gen) ≫
          Functor.LaxMonoidal.μ G (S.obj a) (S.obj b ⊗ S.gen) ≫
          G.map (α_ (S.obj a) (S.obj b) S.gen).inv =
          (α_ (G.obj (S.obj a)) (G.obj (S.obj b)) (G.obj S.gen)).inv ≫
          (Functor.LaxMonoidal.μ G (S.obj a) (S.obj b) ▷ G.obj S.gen) ≫
          Functor.LaxMonoidal.μ G (S.obj a ⊗ S.obj b) S.gen := by
        rw [Iso.eq_inv_comp, ← cancel_mono (G.map (α_ (S.obj a) (S.obj b) S.gen).hom)]
        simp only [Category.assoc, ← Functor.map_comp, Iso.inv_hom_id, Functor.map_id,
          Category.comp_id]
        simpa using hassoc.symm
      have hK' : Functor.LaxMonoidal.μ G (S.obj a) (S.obj b ⊗ S.gen) ≫
          G.map (α_ (S.obj a) (S.obj b) S.gen).inv =
          (G.obj (S.obj a) ◁ (Functor.Monoidal.μIso G (S.obj b) S.gen).inv) ≫
          (α_ (G.obj (S.obj a)) (G.obj (S.obj b)) (G.obj S.gen)).inv ≫
          (Functor.LaxMonoidal.μ G (S.obj a) (S.obj b) ▷ G.obj S.gen) ≫
          Functor.LaxMonoidal.μ G (S.obj a ⊗ S.obj b) S.gen := by
        rw [← hK, ← whiskerLeft_comp_assoc]
        simp
      simp only [Functor.map_comp, whiskerLeft_comp, Category.assoc]
      rw [reassoc_of% (Functor.LaxMonoidal.μ_natural_right G (S.obj a) (S.succIso b).inv).symm]
      rw [reassoc_of% hK',
        reassoc_of% (Functor.LaxMonoidal.μ_natural_left G (S.mulIso a b).hom S.gen).symm]
      simp only [comp_whiskerRight, Category.assoc]

/-- The pullback of a global section along a monoidal functor. -/
def pbSec (G : C ⥤ D) [G.Monoidal] {M : C} (s : 𝟙_ C ⟶ M) : 𝟙_ D ⟶ G.obj M :=
  Functor.LaxMonoidal.ε G ≫ G.map s

theorem unit_aux (G : C ⥤ D) [G.Monoidal] :
    (λ_ (𝟙_ D)).inv ≫ (Functor.LaxMonoidal.ε G ⊗ₘ Functor.LaxMonoidal.ε G) ≫
      Functor.LaxMonoidal.μ G (𝟙_ C) (𝟙_ C) =
    Functor.LaxMonoidal.ε G ≫ G.map (λ_ (𝟙_ C)).inv := by
  have h1 := Functor.LaxMonoidal.right_unitality G (𝟙_ C)
  rw [← cancel_mono (G.map (λ_ (𝟙_ C)).hom)]
  simp only [Category.assoc, ← Functor.map_comp, Iso.inv_hom_id, Functor.map_id,
    Category.comp_id]
  have hu : (λ_ (𝟙_ C)).hom = (ρ_ (𝟙_ C)).hom := unitors_equal
  rw [tensorHom_def, hu]
  simp only [Category.assoc]
  rw [← h1, rightUnitor_naturality, ← unitors_equal]
  simp

theorem pbSec_sectionTensor (G : C ⥤ D) [G.Monoidal] {M N : C} (s : 𝟙_ C ⟶ M) (t : 𝟙_ C ⟶ N) :
    pbSec G (sectionTensor s t) = sectionTensor (pbSec G s) (pbSec G t) ≫
      Functor.LaxMonoidal.μ G M N := by
  unfold pbSec sectionTensor
  simp only [Functor.map_comp, Category.assoc]
  rw [← tensorHom_comp_tensorHom]
  simp only [Category.assoc]
  rw [Functor.LaxMonoidal.μ_natural G s t,
    reassoc_of% unit_aux G]

theorem pbSec_comp (G : C ⥤ D) [G.Monoidal] {M N : C} (s : 𝟙_ C ⟶ M) (f : M ⟶ N) :
    pbSec G (s ≫ f) = pbSec G s ≫ G.map f := by
  simp [pbSec]

theorem pbSec_sectionMul (S : PowerSystem C) (G : C ⥤ D) [G.Monoidal] {a b : ℕ}
    (s : 𝟙_ C ⟶ S.obj a) (t : 𝟙_ C ⟶ S.obj b) :
    pbSec G (S.sectionMul s t) = (mapPS S G).sectionMul (pbSec G s) (pbSec G t) := by
  unfold PowerSystem.sectionMul
  rw [pbSec_comp, pbSec_sectionTensor, Category.assoc, mulIso_map]

theorem pbSec_sectionOne (S : PowerSystem C) (G : C ⥤ D) [G.Monoidal] :
    pbSec G S.sectionOne = (mapPS S G).sectionOne := rfl

/-! ### Sections of a power system generated by an invertible section of degree one -/

section Gen

variable (Q : PowerSystem D)

theorem sectionTensor_comp_left {M N : D} (c : 𝟙_ D ⟶ 𝟙_ D) (s : 𝟙_ D ⟶ M) (t : 𝟙_ D ⟶ N) :
    sectionTensor (c ≫ s) t = c ≫ sectionTensor s t := by
  unfold sectionTensor
  have : (c ≫ s) ⊗ₘ t = (c ▷ 𝟙_ D) ≫ (s ⊗ₘ t) := by
    rw [← tensorHom_id, tensorHom_comp_tensorHom, Category.id_comp]
  have hu : (λ_ (𝟙_ D)).inv = (ρ_ (𝟙_ D)).inv := unitors_inv_equal
  rw [this, ← Category.assoc, hu, ← rightUnitor_inv_naturality, ← hu, Category.assoc]

theorem sectionTensor_comp_right {M N : D} (d : 𝟙_ D ⟶ 𝟙_ D) (s : 𝟙_ D ⟶ M) (t : 𝟙_ D ⟶ N) :
    sectionTensor s (d ≫ t) = d ≫ sectionTensor s t := by
  unfold sectionTensor
  have : s ⊗ₘ (d ≫ t) = (𝟙_ D ◁ d) ≫ (s ⊗ₘ t) := by
    rw [← id_tensorHom, tensorHom_comp_tensorHom, Category.id_comp]
  rw [this, ← Category.assoc, ← leftUnitor_inv_naturality]
  simp

theorem sectionMul_comp {a b : ℕ} (c d : 𝟙_ D ⟶ 𝟙_ D) (x : 𝟙_ D ⟶ Q.obj a)
    (y : 𝟙_ D ⟶ Q.obj b) : Q.sectionMul (c ≫ x) (d ≫ y) = c ≫ d ≫ Q.sectionMul x y := by
  unfold PowerSystem.sectionMul
  rw [sectionTensor_comp_left, sectionTensor_comp_right]
  simp

instance isIso_sectionTensor {M N : D} (s : 𝟙_ D ⟶ M) (t : 𝟙_ D ⟶ N) [IsIso s] [IsIso t] :
    IsIso (sectionTensor s t) := by
  unfold sectionTensor
  infer_instance

instance isIso_sectionMul {a b : ℕ} (s : 𝟙_ D ⟶ Q.obj a) (t : 𝟙_ D ⟶ Q.obj b) [IsIso s]
    [IsIso t] : IsIso (Q.sectionMul s t) := by
  unfold PowerSystem.sectionMul
  infer_instance

/-- The powers of a section of degree one. -/
def gseq (g1 : 𝟙_ D ⟶ Q.obj 1) : ∀ n : ℕ, 𝟙_ D ⟶ Q.obj n
  | 0 => Q.sectionOne
  | n + 1 => Q.sectionMul (gseq g1 n) g1

instance isIso_sectionOne : IsIso Q.sectionOne := by
  unfold PowerSystem.sectionOne
  infer_instance

instance isIso_gseq (g1 : 𝟙_ D ⟶ Q.obj 1) [IsIso g1] (n : ℕ) : IsIso (gseq Q g1 n) := by
  induction n with
  | zero => exact isIso_sectionOne Q
  | succ n ih => exact isIso_sectionMul Q _ _

theorem sectionMul_gseq (g1 : 𝟙_ D ⟶ Q.obj 1) (n : ℕ) : ∀ m : ℕ,
    Q.sectionMul (gseq Q g1 n) (gseq Q g1 m) = gseq Q g1 (n + m)
  | 0 => by
      show Q.sectionMul (gseq Q g1 n) Q.sectionOne = gseq Q g1 n
      exact Q.sectionMul_sectionOne _
  | m + 1 => by
      have h := Q.sectionMul_assoc (gseq Q g1 n) (gseq Q g1 m) g1
      rw [sectionMul_gseq g1 n m] at h
      show Q.sectionMul (gseq Q g1 n) (Q.sectionMul (gseq Q g1 m) g1) = gseq Q g1 (n + m + 1)
      show _ = Q.sectionMul (gseq Q g1 (n + m)) g1
      simpa using h.symm

end Gen

end KLOS.MordellWeil.Height.EV

end
