module

public import LeanEval.Ore.Lie.GLCore.Split2Frame
public import LeanEval.Ore.Lie.GLCore.Split2Step

/-!
# split_two: building `IsFrame2` from (W, U)-data
-/

public section

namespace CFSG.LeanEval.Ore.GLCore

open Matrix

variable {K : Type*} [Field K]

theorem frameE_eq {N : ℕ} (A : Matrix (Fin N) (Fin N) K) (x : Fin 3 → (Fin N → K))
    (u : Fin 2 → (Fin N → K)) :
    frameE A x u = (Submodule.span K (Set.range x)).map (Tl A) ⊔ Submodule.span K (Set.range u) := by
  unfold frameE
  rw [Set.Sum.elim_range, Submodule.span_union, Submodule.map_span, ← Set.range_comp]
  rfl

/-- `Good`-vectors for the `U` part. -/
@[expose] def GoodU {N : ℕ} (A Ai : Matrix (Fin N) (Fin N) K) (c0 : Fin N → K)
    (W : Submodule K (Fin N → K)) (u : Fin N → K) : Prop :=
  u ∉ W ⊔ W.map (Tl A) ∧ (Ai - 1) *ᵥ u ∉ W ∧ ∀ τ ∈ W.map (Tl A), u ≠ c0 + τ

theorem isFrame2_of_data [Finite K] (hK : Nat.card K = 2) {N : ℕ} (A Ai : Matrix (Fin N) (Fin N) K)
    (c0 r0 : Fin N → K) (x : Fin 3 → (Fin N → K)) (u₁ u₂ : Fin N → K)
    (hx : LinearIndependent K x)
    (hWT : Disjoint (Submodule.span K (Set.range x)) ((Submodule.span K (Set.range x)).map (Tl A)))
    (hc0 : c0 ∉ (Submodule.span K (Set.range x)).map (Tl A))
    (hu₁ : GoodU A Ai c0 (Submodule.span K (Set.range x)) u₁)
    (hu₂ : GoodU A Ai c0 (Submodule.span K (Set.range x)) u₂)
    (hu₃ : GoodU A Ai c0 (Submodule.span K (Set.range x)) (u₁ + u₂))
    (h3 : ∃ j, (A - 1) *ᵥ x j ≠ 0)
    (h4 : ∃ v, (A - 1) *ᵥ v ∉ (Submodule.span K (Set.range x)).map (Tl A) ⊔
        Submodule.span K (Set.range ![u₁, u₂]))
    (h5 : ∃ j, r0 ⬝ᵥ x j ≠ 0) :
    IsFrame2 A Ai c0 r0 x ![u₁, u₂] := by
  set W := Submodule.span K (Set.range x) with hW
  have hcomb : ∀ c : Fin 2 → K, c ≠ 0 → GoodU A Ai c0 W (∑ i, c i • ![u₁, u₂] i) := by
    intro c hc
    rw [Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    rcases card_two_cases hK (c 0) with h0 | h0 <;> rcases card_two_cases hK (c 1) with h1 | h1
    · exact absurd (funext fun i => by fin_cases i <;> simpa [h0, h1]) hc
    · simpa [h0, h1] using hu₂
    · simpa [h0, h1] using hu₁
    · simpa [h0, h1] using hu₃
  refine ⟨?_, ?_, h3, ?_, ?_, h5⟩
  · intro a b c hbc
    set w := ∑ j, a j • x j with hw
    set τ := ∑ j, b j • ((A - 1) *ᵥ x j) with hτ
    have hwW : w ∈ W := Submodule.sum_mem _ fun j _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
    have hτT : τ ∈ W.map (Tl A) := Submodule.sum_mem _ fun j _ =>
      Submodule.smul_mem _ _ (Submodule.mem_map_of_mem (Submodule.subset_span ⟨j, rfl⟩))
    by_cases hc : c = 0
    · subst hc
      simp only [Pi.zero_apply, zero_smul, Finset.sum_const_zero, add_zero] at hbc
      have hwτ : w ∈ W.map (Tl A) := by rw [hbc]; exact hτT
      have hw0 : w = 0 := Submodule.disjoint_def.mp hWT w hwW hwτ
      exact funext ((Fintype.linearIndependent_iff.mp hx) a hw0)
    · exfalso
      obtain ⟨hu1, -⟩ := hcomb c hc
      apply hu1
      have : ∑ i, c i • ![u₁, u₂] i = w - τ := by
        rw [hbc]; abel
      rw [this]
      exact Submodule.sub_mem _ (Submodule.mem_sup_left hwW) (Submodule.mem_sup_right hτT)
  · intro c hc
    exact (hcomb c hc).2.1
  · rw [frameE_eq]
    intro hmem
    obtain ⟨τ, hτ, u, hu, hsum⟩ := Submodule.mem_sup.mp hmem
    obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun K).mp hu
    by_cases hc : c = 0
    · subst hc
      simp only [Pi.zero_apply, zero_smul, Finset.sum_const_zero, add_zero] at hsum
      exact hc0 (hsum ▸ hτ)
    · apply (hcomb c hc).2.2 (-τ) (Submodule.neg_mem _ hτ)
      rw [← hsum]; abel
  · rw [frameE_eq]; exact h4

end CFSG.LeanEval.Ore.GLCore
