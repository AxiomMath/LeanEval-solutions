module

public import Mathlib.CategoryTheory.Abelian.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.BinaryBiproducts

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 100000

/-!
# Cancellation of a summand with division-ring endomorphisms

If every endomorphism of `A` is `0` or an isomorphism, then `A ⊞ B ≅ A ⊞ C` implies `B ≅ C`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

namespace ChowlaDraft

universe v u

variable {𝒞 : Type u} [Category.{v} 𝒞] [Abelian 𝒞]

/-- `coker (inl : A ⟶ A ⊞ B) ≅ B`. -/
noncomputable def cokernelInlIso (A B : 𝒞) : cokernel (biprod.inl : A ⟶ A ⊞ B) ≅ B :=
  (BinaryBicone.isColimitInlCokernelCofork (c := BinaryBiproduct.bicone A B)
    (BinaryBiproduct.isColimit A B)).coconePointUniqueUpToIso (colimit.isColimit _) |>.symm

/-- If the `A`-`A` component of an isomorphism `A ⊞ B ≅ A ⊞ C` is invertible, then `B ≅ C`. -/
theorem nonempty_iso_of_biprod_iso_of_isIso {A B C : 𝒞} (φ : A ⊞ B ≅ A ⊞ C)
    (hα : IsIso (biprod.inl ≫ φ.hom ≫ biprod.fst)) : Nonempty (B ≅ C) := by
  set α : A ⟶ A := biprod.inl ≫ φ.hom ≫ biprod.fst with hαdef
  set γ : A ⟶ C := biprod.inl ≫ φ.hom ≫ biprod.snd with hγdef
  have hin : biprod.inl ≫ φ.hom = biprod.lift α γ := by
    ext <;> simp [hαdef, hγdef]
  let s : A ⟶ C := inv α ≫ γ
  let T : A ⊞ C ≅ A ⊞ C :=
    { hom := biprod.lift biprod.fst (biprod.fst ≫ s + biprod.snd)
      inv := biprod.lift biprod.fst (-(biprod.fst ≫ s) + biprod.snd)
      hom_inv_id := by ext <;> simp
      inv_hom_id := by ext <;> simp }
  have w : (asIso α).hom ≫ (biprod.inl : A ⟶ A ⊞ C) = (biprod.inl ≫ φ.hom) ≫ T.inv := by
    rw [hin]
    ext <;> simp [T, s]
  exact ⟨(cokernelInlIso A B).symm ≪≫ cokernel.mapIso (biprod.inl : A ⟶ A ⊞ B)
      (biprod.inl ≫ φ.hom) (Iso.refl A) φ (by simp) ≪≫
    cokernel.mapIso (biprod.inl ≫ φ.hom) (biprod.inl : A ⟶ A ⊞ C) (asIso α) T.symm w.symm ≪≫
    cokernelInlIso A C⟩

/-- **Cancellation of a summand with division-ring endomorphisms.** -/
theorem nonempty_iso_of_biprod_iso {A B C : 𝒞} (hA : ∀ f : A ⟶ A, f = 0 ∨ IsIso f)
    (φ : A ⊞ B ≅ A ⊞ C) : Nonempty (B ≅ C) := by
  rcases hA (biprod.inl ≫ φ.hom ≫ biprod.fst) with h0 | hi
  · set γ' : A ⟶ B := biprod.inl ≫ φ.inv ≫ biprod.snd with hγ'
    set β : B ⟶ A := biprod.inr ≫ φ.hom ≫ biprod.fst with hβ
    set α' : A ⟶ A := biprod.inl ≫ φ.inv ≫ biprod.fst with hα'
    have e1 : φ.hom ≫ biprod.fst = biprod.desc (biprod.inl ≫ φ.hom ≫ biprod.fst) β := by
      ext <;> simp [hβ]
    have e2 : biprod.inl ≫ φ.inv = biprod.lift α' γ' := by
      ext <;> simp [hα', hγ']
    have key : biprod.lift α' γ' ≫ biprod.desc (biprod.inl ≫ φ.hom ≫ biprod.fst) β = 𝟙 A := by
      rw [← e1, ← e2]
      simp
    rw [biprod.lift_desc, h0] at key
    simp only [comp_zero, zero_add] at key
    let τ : A ⊞ B ≅ A ⊞ B :=
      { hom := biprod.lift biprod.fst (biprod.fst ≫ γ' + biprod.snd)
        inv := biprod.lift biprod.fst (-(biprod.fst ≫ γ') + biprod.snd)
        hom_inv_id := by ext <;> simp
        inv_hom_id := by ext <;> simp }
    refine nonempty_iso_of_biprod_iso_of_isIso (τ ≪≫ φ) ?_
    have : biprod.inl ≫ τ.hom ≫ φ.hom ≫ biprod.fst = 𝟙 A := by
      have : biprod.inl ≫ τ.hom = biprod.lift (𝟙 A) γ' := by ext <;> simp [τ]
      rw [← Category.assoc, this, e1, biprod.lift_desc, h0]
      simp [key]
    simpa using this ▸ (inferInstance : IsIso (𝟙 A))
  · exact nonempty_iso_of_biprod_iso_of_isIso φ hi

end ChowlaDraft
