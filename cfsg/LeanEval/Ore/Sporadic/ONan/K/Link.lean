module

public import LeanEval.Ore.Sporadic.ONan.K.Emb
public import LeanEval.Ore.Sporadic.ONan.K.Abs3
public import LeanEval.Ore.Sporadic.ONan.K.Blk
public import LeanEval.Ore.Sporadic.ONan.K.Cls
public import LeanEval.Ore.Sporadic.ONan.K.Word
public import LeanEval.Ore.Sporadic.ONan.K.Transport

/-!
# O'Nan, class certificate of `L3(7):2`: the link theorem

From the Boolean checks (kernel-verified elsewhere) to class data of the line stabiliser.
-/

public section

set_option maxRecDepth 100000

namespace CFSG.LeanEval.Ore.ONK

open Equiv Pointwise CFSG.LeanEval.Ore.CertKitFast CFSG.Sporadic.ON CFSG.Sporadic.ON.Native

section generic

variable {G L : Type*} [Group G] [MulAction G L] {n : ℕ} {ℓ : Fin n → L}

theorem evalG_mem_closure (a b : G) (W : List ℕ) : evalG a b W ∈ Subgroup.closure ({a, b} : Set G) := by
  induction W with
  | nil => exact Subgroup.one_mem _
  | cons l W ih =>
    unfold evalG at *
    simp only [List.map_cons, List.prod_cons]
    refine Subgroup.mul_mem _ ?_ ih
    have hA : a ∈ Subgroup.closure ({a, b} : Set G) := Subgroup.subset_closure (Or.inl rfl)
    have hB : b ∈ Subgroup.closure ({a, b} : Set G) := Subgroup.subset_closure (Or.inr rfl)
    split_ifs
    · exact hA
    · exact hB
    · exact Subgroup.inv_mem _ hA
    · exact Subgroup.inv_mem _ hB

theorem genHom_evalG (hℓ : Function.Injective ℓ) {a b : G} {A B : Perm (Fin n)}
    (ha : ∀ i, a • ℓ i = ℓ (A i)) (hb : ∀ i, b • ℓ i = ℓ (B i)) (W : List ℕ) :
    genHom hℓ ha hb ⟨evalG a b W, evalG_mem_closure a b W⟩ = evalG A B W := by
  induction W with
  | nil =>
    show genHom hℓ ha hb 1 = 1
    exact map_one _
  | cons l W ih =>
    have e : (⟨evalG a b (l :: W), evalG_mem_closure a b _⟩ : Subgroup.closure ({a, b} : Set G)) =
        ⟨(if l = 0 then a else if l = 1 then b else if l = 2 then a⁻¹ else b⁻¹),
          by
            have hA : a ∈ Subgroup.closure ({a, b} : Set G) := Subgroup.subset_closure (Or.inl rfl)
            have hB : b ∈ Subgroup.closure ({a, b} : Set G) := Subgroup.subset_closure (Or.inr rfl)
            split_ifs
            · exact hA
            · exact hB
            · exact Subgroup.inv_mem _ hA
            · exact Subgroup.inv_mem _ hB⟩ *
          ⟨evalG a b W, evalG_mem_closure a b W⟩ := by
      apply Subtype.ext
      simp [evalG]
    rw [e, map_mul, ih]
    have hA : genHom hℓ ha hb ⟨a, Subgroup.subset_closure (Or.inl rfl)⟩ = A :=
      (perm_unique hℓ _ A ha).symm
    have hB : genHom hℓ ha hb ⟨b, Subgroup.subset_closure (Or.inr rfl)⟩ = B :=
      (perm_unique hℓ _ B hb).symm
    have hl : ∀ (g : G) (hg : g ∈ Subgroup.closure ({a, b} : Set G)), genHom hℓ ha hb ⟨g, hg⟩ = 1 →
        True := fun _ _ _ => trivial
    simp only [evalG, List.map_cons, List.prod_cons]
    congr 1
    split_ifs
    · exact hA
    · exact hB
    · rw [show (⟨a⁻¹, _⟩ : Subgroup.closure ({a, b} : Set G)) =
        (⟨a, Subgroup.subset_closure (Or.inl rfl)⟩ : Subgroup.closure ({a, b} : Set G))⁻¹ from rfl,
        map_inv, hA]
    · rw [show (⟨b⁻¹, _⟩ : Subgroup.closure ({a, b} : Set G)) =
        (⟨b, Subgroup.subset_closure (Or.inr rfl)⟩ : Subgroup.closure ({a, b} : Set G))⁻¹ from rfl,
        map_inv, hB]

end generic

end CFSG.LeanEval.Ore.ONK
