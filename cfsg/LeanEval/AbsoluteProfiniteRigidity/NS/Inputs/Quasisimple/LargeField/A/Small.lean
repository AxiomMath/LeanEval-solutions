module

public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.LargeField.A.Basic
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.LargeField.A.SurClasses
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.LargeField.A.SmallLayer

/-!
# Node `lf-A6`: `U₊` for `n = 3, 4, 5` (bounded rank)

Here `U₊` is a product of at most `10` root groups and `c i` can be taken in the SL-torus
`diag(λ^{n-1}, λ^{n-3}, …, λ^{1-n})` (acts on `x_{ab}` by `λ^{2(b-a)}`, exponent `≤ 8`) times
`w` if `ε i = 1`; there are only boundedly many root-classes, so `sur_classes` applies with
`B ≤ 10 · 3` classes (multiplier `1, t, t⁻¹`), after passing to the square (`LayerCovers.of_pow`)
and a chain `U₊ = U₁ > U₂ > ⋯` of abelian layers (`Covers.of_chain`).
-/

public section

namespace NikolovSegal.Quasisimple.LargeField.A

theorem ucover_small : ∃ K₀ L : ℕ, ∀ (n : ℕ), 3 ≤ n → n ≤ 5 → ∀ (K : Type) [Field K] [Finite K],
    K₀ < Nat.card K → ∀ (t : Fin L → Kˣ) (σ : Fin L → (K ≃+* K)) (ε : Fin L → ℕ),
    (∀ i, ε i ≤ 1) → ∃ c : Fin L → SL n K, ∀ g ∈ Uplus n K, ∃ x : Fin L → SL n K,
      (∀ i, x i ∈ Uplus n K) ∧
      g = prodFin fun i => twComm (MulAut.conj (c i) * slStd n K (t i) (σ i) (ε i)) (x i) := by
  refine ⟨12, 100, fun n h3 h5 K _ _ hK t σ ε hε => ?_⟩
  set dsl : List (Adat K) := List.ofFn (fun i : Fin 100 => (t i, σ i, ε i)) with hdsl
  have hdl : dsl.length = 100 := List.length_ofFn
  obtain ⟨cs, hcl, hr⟩ := chain (j := 1) (d := n - 1) h3 h5 hK (by omega) le_rfl dsl
    (by omega) (by
      intro x hx
      obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hx
      exact hε i)
  refine ⟨fun i => cs[i.val]'(by rw [hcl, hdl]; exact i.isLt), fun g hg => ?_⟩
  obtain ⟨xs, hxl, hxm, hg⟩ := hr g hg
  refine ⟨fun i => xs[i.val]'(by rw [hxl, hdl]; exact i.isLt), fun i => hxm _ (List.getElem_mem _), ?_⟩
  rw [hg]
  show _ = (List.ofFn _).prod
  congr 1
  apply List.ext_getElem
  · simp only [List.length_zipWith, List.length_ofFn, hxl, hcl, hdl, min_self]
  · intro i h1 h2
    simp only [List.getElem_zipWith, hdsl, List.getElem_ofFn]
    rfl
end NikolovSegal.Quasisimple.LargeField.A
