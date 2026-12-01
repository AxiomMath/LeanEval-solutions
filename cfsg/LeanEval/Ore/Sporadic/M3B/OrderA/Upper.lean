module

public import LeanEval.Ore.Sporadic.M3B.OrderA.Fact

/-!
# M-3B P9: the abstract upper bound from the sifting checks (4 levels)
-/

public section

namespace CFSG.LeanEval.Ore.M3B

open CFSG.LeanEval.Ore.Sporadic Matrix

variable {Γ : Type*} [Group Γ] [Finite Γ]

/-- the combinatorial hypotheses are exactly what `sweep_spec` delivers -/
theorem bsgs_bound (Y : ℕ → Set Γ) (G : ℕ → GLevel Γ) (P : ℕ → PLevel)
    (hn : ∀ a, (G a).n = (P a).n)
    (hmono : ∀ i, i < 4 → Y (i + 1) ⊆ Subgroup.closure (Y i))
    (hone : ∀ i, i < 4 → ∃ k, k < (G i).n ∧ (G i).Tg k = 1)
    (hT : ∀ i, i < 4 → ∀ k, k < (G i).n → (G i).Tg k ∈ Subgroup.closure (Y i))
    (hS : ∀ i, i < 4 → ∀ x ∈ Y i, ∀ k, k < (G i).n → ∃ H : ℕ, H % 2 ^ 20 < (G i).n ∧
        chainOK P (i + 1) (3 - i) (H / 2 ^ 20) = true ∧
        x * (G i).Tg k = (G i).Tg (H % 2 ^ 20) * prodG G (i + 1) (3 - i) (H / 2 ^ 20))
    (hX : Y 4 ⊆ {1}) :
    Nat.card (Subgroup.closure (Y 0)) ≤ (G 0).n * ((G 1).n * ((G 2).n * (G 3).n)) := by
  have h := CFSG.LeanEval.Ore.M3B.SS.card_closure_le 4 Y (Tlist G) hmono
    (fun i hi => by
      obtain ⟨k, hk, e⟩ := hone i hi
      simp only [Tlist, List.mem_map, List.mem_range]
      exact ⟨k, hk, e⟩)
    (fun i hi t ht => by
      simp only [Tlist, List.mem_map, List.mem_range] at ht
      obtain ⟨k, hk, rfl⟩ := ht
      exact hT i hi k hk)
    (fun i hi x hx t ht => by
      simp only [Tlist, List.mem_map, List.mem_range] at ht
      obtain ⟨k, hk, rfl⟩ := ht
      obtain ⟨H, h1, h2, h3⟩ := hS i hi x hx k hk
      refine ⟨(G i).Tg (H % 2 ^ 20), ?_, prodG G (i + 1) (3 - i) (H / 2 ^ 20), ?_, h3⟩
      · simp only [Tlist, List.mem_map, List.mem_range]
        exact ⟨_, h1, rfl⟩
      · have := prodG_mem G P hn (3 - i) (i + 1) (H / 2 ^ 20) h2
        have e : 4 - (i + 1) = 3 - i := by omega
        rw [e]; exact this)
    hX
  simpa [Finset.prod_range_succ, Tlist, mul_assoc] using h

end CFSG.LeanEval.Ore.M3B
