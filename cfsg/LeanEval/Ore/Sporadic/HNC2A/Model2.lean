module

public import LeanEval.Ore.Sporadic.HNC2A.Model

/-!
# HN, the block `C(2A)`: the central extension `Kp → Perm (Fin n)`
-/

public section

namespace CFSG.LeanEval.Ore.HNC2A

open CFSG.LeanEval.Ore.HNCls _root_.Ore.HNFix CFSG.Sporadic.HNSchreier Equiv
open CFSG.LeanEval.Ore.ONK (genHom genHom_range acts perm perm_spec perm_unique)

section generic

variable {G L : Type*} [Group G] [MulAction G L] {n : ℕ} {ℓ : Fin n → L}

theorem genHom_evalG (hℓ : Function.Injective ℓ) {a b : G} {A B : Perm (Fin n)}
    (ha : ∀ i, a • ℓ i = ℓ (A i)) (hb : ∀ i, b • ℓ i = ℓ (B i)) (W : List ℕ) :
    genHom hℓ ha hb ⟨evalG a b W, evalG_mem_closure a b W⟩ = evalG A B W := by
  induction W with
  | nil =>
    show genHom hℓ ha hb 1 = 1
    exact map_one _
  | cons l W ih =>
    have hA : a ∈ Subgroup.closure ({a, b} : Set G) := Subgroup.subset_closure (Or.inl rfl)
    have hB : b ∈ Subgroup.closure ({a, b} : Set G) := Subgroup.subset_closure (Or.inr rfl)
    have hgA : genHom hℓ ha hb ⟨a, hA⟩ = A := (perm_unique hℓ _ A ha).symm
    have hgB : genHom hℓ ha hb ⟨b, hB⟩ = B := (perm_unique hℓ _ B hb).symm
    have e : (⟨evalG a b (l :: W), evalG_mem_closure a b _⟩ : Subgroup.closure ({a, b} : Set G)) =
        (if l = 0 then ⟨a, hA⟩ else if l = 1 then ⟨b, hB⟩ else if l = 2 then ⟨a, hA⟩⁻¹ else
          ⟨b, hB⟩⁻¹) * ⟨evalG a b W, evalG_mem_closure a b W⟩ := by
      apply Subtype.ext
      by_cases h0 : l = 0
      · simp [evalG, h0]
      by_cases h1 : l = 1
      · simp [evalG, h1]
      by_cases h2 : l = 2
      · simp [evalG, h2]
      · simp [evalG, h0, h1, h2]
    rw [e, map_mul, ih]
    refine congrArg (· * evalG A B W) ?_
    by_cases h0 : l = 0
    · simp [h0, hgA]
    by_cases h1 : l = 1
    · simp [h1, hgB]
    by_cases h2 : l = 2
    · simp [h2, map_inv, hgA]
    · simp [h0, h1, h2, map_inv, hgB]

end generic

end CFSG.LeanEval.Ore.HNC2A
