module

public import Mathlib.CategoryTheory.Monoidal.CoherenceLemmas
public import Mathlib.CategoryTheory.Monoidal.Preadditive
public import Mathlib.Combinatorics.Quiver.ReflQuiver

set_option maxSynthPendingDepth 3

/-!
# A section of `P ⊗ 𝒪^{⊕ I}` pushed along `P ◁ π` is a sum of products (node `HT-3`, piece (b))

Generic statement in a preadditive monoidal category with finite coproducts: let `π : ∐_{i:I} 𝟙 ⟶ M`
with `ι_i ≫ π = σ_i`.  Every morphism `𝟙 ⟶ P ⊗ M` of the form `x ≫ (P ◁ π)` equals
`∑ᵢ sectionTensor vᵢ σᵢ` for suitable `vᵢ : 𝟙 ⟶ P`.
-/

@[expose] public noncomputable section

open CategoryTheory MonoidalCategory Limits

namespace KLOS.MordellWeil.Height.EmbedMult

universe w v u

variable {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C] [MonoidalPreadditive C]

/-- The product of two global sections `s : 𝟙 ⟶ P`, `t : 𝟙 ⟶ M`, a global section of `P ⊗ M`
(same definition as `Stacks.Monoidal.PowerSystem.sectionTensor`). -/
def secTensor {P M : C} (s : 𝟙_ C ⟶ P) (t : 𝟙_ C ⟶ M) : 𝟙_ C ⟶ P ⊗ M :=
  (λ_ (𝟙_ C)).inv ≫ (s ⊗ₘ t)

theorem secTensor_eq {P M : C} (s : 𝟙_ C ⟶ P) (t : 𝟙_ C ⟶ M) :
    secTensor s t = s ≫ (ρ_ P).inv ≫ (P ◁ t) := by
  calc secTensor s t = (λ_ (𝟙_ C)).inv ≫ s ▷ (𝟙_ C) ≫ P ◁ t := by
        rw [secTensor, MonoidalCategory.tensorHom_def]
    _ = (ρ_ (𝟙_ C)).inv ≫ s ▷ (𝟙_ C) ≫ P ◁ t := by rw [unitors_inv_equal]
    _ = s ≫ (ρ_ P).inv ≫ P ◁ t := by
        rw [← Category.assoc, ← rightUnitor_inv_naturality, Category.assoc]

theorem secTensor_eq' {P M : C} (s : 𝟙_ C ⟶ P) (t : 𝟙_ C ⟶ M) :
    secTensor s t = t ≫ (λ_ M).inv ≫ (s ▷ M) := by
  rw [secTensor, MonoidalCategory.tensorHom_def', ← Category.assoc, ← leftUnitor_inv_naturality,
    Category.assoc]

theorem exists_sum_secTensor {I : Type w} [Fintype I] [DecidableEq I] [HasCoproduct (fun _ : I => 𝟙_ C)]
    {P M : C} (σ : I → (𝟙_ C ⟶ M)) (π : (∐ fun _ : I => 𝟙_ C) ⟶ M)
    (hπ : ∀ i, Sigma.ι (fun _ : I => 𝟙_ C) i ≫ π = σ i)
    (x : 𝟙_ C ⟶ P ⊗ (∐ fun _ : I => 𝟙_ C)) :
    ∃ v : I → (𝟙_ C ⟶ P), x ≫ (P ◁ π) = ∑ i, secTensor (v i) (σ i) := by
  let p : I → ((∐ fun _ : I => 𝟙_ C) ⟶ 𝟙_ C) := fun i =>
    Sigma.desc (fun j => if i = j then 𝟙 (𝟙_ C) else 0)
  have htot : ∑ i, p i ≫ Sigma.ι (fun _ : I => 𝟙_ C) i = 𝟙 _ := by
    refine Sigma.hom_ext _ _ fun j => ?_
    simp only [p, Preadditive.comp_sum, Category.comp_id]
    rw [Finset.sum_eq_single j]
    · simp
    · intro b _ hb
      simp [if_neg hb]
    · simp
  refine ⟨fun i => x ≫ P ◁ p i ≫ (ρ_ P).hom, ?_⟩
  have h1 : x ≫ (P ◁ π) = x ≫ P ◁ (∑ i, p i ≫ Sigma.ι (fun _ : I => 𝟙_ C) i) ≫ P ◁ π := by
    rw [htot]; simp
  rw [h1, whiskerLeft_sum, Preadditive.sum_comp, Preadditive.comp_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [secTensor_eq]
  simp only [Category.assoc, Iso.hom_inv_id_assoc, MonoidalCategory.whiskerLeft_comp, ← hπ]

end KLOS.MordellWeil.Height.EmbedMult

end
