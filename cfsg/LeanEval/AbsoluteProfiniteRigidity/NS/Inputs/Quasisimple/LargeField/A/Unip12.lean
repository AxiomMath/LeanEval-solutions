module

public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.LargeField.A.Basic
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.LargeField.A.SurClasses
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.LargeField.A.Unip12Aux

/-!
# Node `lf-A2`: layers 1 and 2 of `U` (NS2 §9, end of the proof of Prop. 6.4)

Automorphisms `conj(diag η) · σ · τ^ε` (`η` free diagonal, chosen by us; this is realised by *inner*
elements only inside the middle block, see `Transfer.lean`).  Layer 1 uses
`η = diag(1,λ,λ²,…)` (acts on every simple root by `λ^{±1}`), layer 2 uses
`diag(1,1,λ,λ,λ²,λ²,…)`; apply `sur_classes` to `(β_i)²` (which stabilises every root group, as
`τ²` acts by signs) and `LayerCovers.of_pow` (Layers.lean).  Needs the layer homomorphism
`g ↦ (g_{i,i+k})_i` on `U_k` (kernel `U_{k+1}`).
-/

public section

namespace NikolovSegal.Quasisimple.LargeField.A

theorem unip12 : ∃ K₁ L : ℕ, ∀ (n : ℕ) (K : Type) [Field K] [Finite K], K₁ < Nat.card K →
    ∀ (σ : Fin L → (K ≃+* K)) (ε : Fin L → ℕ), (∀ i, ε i ≤ 1) →
    ∃ η : Fin L → Fin n → Kˣ, ∀ g ∈ Uplus n K, ∃ x : Fin L → SL n K, (∀ i, x i ∈ Uplus n K) ∧
      (prodFin fun i => twComm (slConjD (η i) * (slFld (σ i) * slTau n K ^ ε i)) (x i))⁻¹ * g
        ∈ Ulay n K 3 := by
  refine ⟨2, 9 + 9, fun n K _ _ hK σ ε hε => ?_⟩
  obtain ⟨η1, h1⟩ := layer_cover (n := n) (k := 1) le_rfl hK (fun j => σ (Fin.castAdd 9 j))
    (fun j => ε (Fin.castAdd 9 j)) (fun j => hε _)
  obtain ⟨η2, h2⟩ := layer_cover (n := n) (k := 2) (by norm_num) hK (fun j => σ (Fin.natAdd 9 j))
    (fun j => ε (Fin.natAdd 9 j)) (fun j => hε _)
  refine ⟨Fin.append η1 η2, fun g hg => ?_⟩
  obtain ⟨x1, hx1, hP1⟩ := h1 g hg
  obtain ⟨x2, hx2, hP2⟩ := h2 _ hP1
  refine ⟨Fin.append x1 x2, fun i => ?_, ?_⟩
  · refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · rw [Fin.append_left]; exact hx1 j
    · rw [Fin.append_right]
      exact (fun a b hab => hx2 j a b (by omega) : x2 j ∈ Ulay n K 1)
  · have hsplit : (prodFin fun i : Fin (9 + 9) => twComm (slConjD (Fin.append η1 η2 i) *
        (slFld (σ i) * slTau n K ^ ε i)) (Fin.append x1 x2 i)) =
        (prodFin fun j => twComm (bet (η1 j) (σ (Fin.castAdd 9 j)) (ε (Fin.castAdd 9 j))) (x1 j)) *
        (prodFin fun j => twComm (bet (η2 j) (σ (Fin.natAdd 9 j)) (ε (Fin.natAdd 9 j))) (x2 j)) := by
      have : (fun i : Fin (9 + 9) => twComm (slConjD (Fin.append η1 η2 i) *
          (slFld (σ i) * slTau n K ^ ε i)) (Fin.append x1 x2 i)) =
          Fin.append (fun j => twComm (bet (η1 j) (σ (Fin.castAdd 9 j)) (ε (Fin.castAdd 9 j))) (x1 j))
            (fun j => twComm (bet (η2 j) (σ (Fin.natAdd 9 j)) (ε (Fin.natAdd 9 j))) (x2 j)) := by
        funext i
        refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;>
          simp only [Fin.append_left, Fin.append_right, bet]
      rw [this]
      simp only [prodFin, List.ofFn_fin_append, List.prod_append]
    rw [hsplit, mul_inv_rev, mul_assoc]
    exact hP2

end NikolovSegal.Quasisimple.LargeField.A
