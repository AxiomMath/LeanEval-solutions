module

public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.LargeField.A.Basic
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.LargeField.A.SurClasses
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.LargeField.A.VblockE1

/-!
# Node `lf-A4`: the group `V` (first row and last column; NS2 Prop. 6.7 "manyW", `q = 1`, type `A`)

`V = W₁ · V² `, `V² = W₂ ⋯ W_{n-3} · V³`, `V³ = W_{n-2}` where `W_i = ⟨x_{0,i}, x_{n-1-i,n-1}⟩`
(orbital subgroups: stable under the diagonal-and-field-and-graph automorphisms, abelian for
`i ≥ 2`... check).  `W_1, W_{n-2}` by the orbital proposition (Prop. 6.3, sur on each root, classes
bounded), `V²/V³ ≅ K^{2(n-3)}` by `diag(λ^{-1},*,1,…,1,*,λ)` (acts by `λ`) and `sur_classes`.
Here the inner element `c i` is chosen as a diagonal matrix times (the antidiagonal `w` if
`ε i = 1`) so that `conj(c i) * slStd` stabilises `V`; the fixed `diag(t,1,…,1)` contributes only
a bounded number of multiplier classes (`1, t, t⁻¹`).
-/

public section

namespace NikolovSegal.Quasisimple.LargeField.A

theorem vblock : ∃ K₁ L : ℕ, ∀ (n : ℕ), 6 ≤ n → ∀ (K : Type) [Field K] [Finite K],
    K₁ < Nat.card K → ∀ (t : Fin L → Kˣ) (σ : Fin L → (K ≃+* K)) (ε : Fin L → ℕ),
    (∀ i, ε i ≤ 1) → ∃ c : Fin L → SL n K, ∀ g ∈ Vgrp n K, ∃ x : Fin L → SL n K,
      (∀ i, x i ∈ Vgrp n K) ∧
      g = prodFin fun i => twComm (MulAut.conj (c i) * slStd n K (t i) (σ i) (ε i)) (x i) := by
  classical
  refine ⟨6, 24, fun n hn K _ _ hK t σ ε hε => ?_⟩
  haveI : Fact (2 ≤ n) := ⟨by omega⟩
  have hsum := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin 24)))
    (fun i => ε i = 0)
  simp only [Finset.card_univ, Fintype.card_fin] at hsum
  by_cases h : 12 ≤ (Finset.univ.filter fun i : Fin 24 => ε i = 0).card
  · have hle : Fintype.card (Fin 3 × Fin 4) ≤ Fintype.card {i : Fin 24 // ε i = 0} := by
      rw [Fintype.card_subtype]; simpa using h
    obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le hle
    exact vblock_e0 hK t σ ε (f.trans (Function.Embedding.subtype _)) (fun p => (f p).2)
  · have h' : 12 ≤ (Finset.univ.filter fun i : Fin 24 => ¬ ε i = 0).card := by omega
    have hle : Fintype.card (Fin 3 × Fin 4) ≤ Fintype.card {i : Fin 24 // ε i = 1} := by
      rw [Fintype.card_subtype]
      have : (Finset.univ.filter fun i : Fin 24 => ε i = 1) =
          Finset.univ.filter fun i : Fin 24 => ¬ ε i = 0 := by
        ext i; have := hε i; simp; omega
      rw [this]; simpa using h'
    obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le hle
    exact vblock_e1 hn hK t σ ε (f.trans (Function.Embedding.subtype _)) (fun p => (f p).2)

end NikolovSegal.Quasisimple.LargeField.A
