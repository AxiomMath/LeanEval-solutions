module

public import LeanEval.FiveTransitive.SiegelCount
public import CFSG.LieType.Universal.Spin.Forms

public section

namespace CFSG.Applications.LeanEval.FiveTransitive.Siegel

open CFSG.LieType.Universal.Spin QuadraticMap CFSG.Open

section Plus

variable (r : ℕ) {K : Type} [Field K] [Finite K]

/-- `(Fin r ⊕ Fin r → K) ≃ (Fin r → K) × (Fin r → K) × Unit`. -/
@[expose] def ePlus : (Fin r ⊕ Fin r → K) ≃ (Fin r → K) × (Fin r → K) × Unit where
  toFun v := (fun i => v (.inl i), fun i => v (.inr i), ())
  invFun p := Sum.elim p.1 p.2.1
  left_inv v := by ext (i | i) <;> rfl
  right_inv p := by rcases p with ⟨x, y, u⟩; rfl

theorem card_zeros_plus :
    Nat.card {v : Fin r ⊕ Fin r → K // quadPlus r K v = 0} * Nat.card K =
      Nat.card K ^ (r + 1) + (Nat.card K ^ r - 1) * Nat.card K ^ r := by
  classical
  letI : Fintype K := Fintype.ofFinite K
  have h := card_zeros_hyp (K := K) (J := Fin r) (R := Unit) (fun _ => 0)
  have e : Fintype.card {v : Fin r ⊕ Fin r → K // quadPlus r K v = 0} =
      Fintype.card {v : (Fin r → K) × (Fin r → K) × Unit // v.1 ⬝ᵥ v.2.1 + (fun _ : Unit => (0 : K)) v.2.2 = 0} := by
    refine Fintype.card_congr (Equiv.subtypeEquiv (ePlus r) fun v => ?_)
    simp [quadPlus_apply, ePlus, dotProduct]
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, e, h]
  simp

end Plus

section Minus

variable (n : ℕ) {K : Type} [Field K] [Finite K]

/-- `(Fin m ⊕ Fin m ⊕ Fin 2 → K) ≃ (Fin m → K) × (Fin m → K) × (Fin 2 → K)`. -/
@[expose] def eMinus (m : ℕ) : (Fin m ⊕ Fin m ⊕ Fin 2 → K) ≃ (Fin m → K) × (Fin m → K) × (Fin 2 → K) where
  toFun v := (fun i => v (.inl i), fun i => v (.inr (.inl i)), fun j => v (.inr (.inr j)))
  invFun p := Sum.elim p.1 (Sum.elim p.2.1 p.2.2)
  left_inv v := by ext (i | i | i) <;> rfl
  right_inv p := by rcases p with ⟨x, y, u⟩; rfl

theorem card_zeros_minus {b c : K} (h : ∀ s : K, s ^ 2 + b * s + c ≠ 0) :
    Nat.card {v : Fin (n - 1) ⊕ Fin (n - 1) ⊕ Fin 2 → K // quadMinus n K b c v = 0} * Nat.card K =
      Nat.card K ^ (n - 1 + 1) + Nat.card K ^ 2 * (Nat.card K ^ (n - 1) - 1) * Nat.card K ^ (n - 1) := by
  classical
  letI : Fintype K := Fintype.ofFinite K
  let N : (Fin 2 → K) → K := fun w => w 0 ^ 2 + b * w 0 * w 1 + c * w 1 ^ 2
  have h0 : Fintype.card {w : Fin 2 → K // N w = 0} = 1 := by
    rw [Fintype.card_eq_one_iff]
    refine ⟨⟨0, by simp [N]⟩, fun w => ?_⟩
    apply Subtype.ext
    have hw := w.2
    simp only [N] at hw
    by_cases h1 : w.1 1 = 0
    · rw [h1] at hw
      have h0 : w.1 0 = 0 := by simpa using hw
      ext i; fin_cases i <;> simp [h0, h1]
    · exfalso
      apply h (w.1 0 / w.1 1)
      have : (w.1 1) ^ 2 * ((w.1 0 / w.1 1) ^ 2 + b * (w.1 0 / w.1 1) + c) = 0 := by
        field_simp; linear_combination hw
      rcases mul_eq_zero.mp this with h2 | h2
      · exact absurd (pow_eq_zero_iff (two_ne_zero)|>.mp h2) h1
      · exact h2
  have hh := card_zeros_hyp (K := K) (J := Fin (n - 1)) (R := Fin 2 → K) N
  have e : Fintype.card {v : Fin (n - 1) ⊕ Fin (n - 1) ⊕ Fin 2 → K // quadMinus n K b c v = 0} =
      Fintype.card {v : (Fin (n - 1) → K) × (Fin (n - 1) → K) × (Fin 2 → K) //
        v.1 ⬝ᵥ v.2.1 + N v.2.2 = 0} := by
    refine Fintype.card_congr (Equiv.subtypeEquiv (eMinus (n - 1)) fun v => ?_)
    simp [quadMinus_apply, eMinus, dotProduct, N, add_assoc]
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, e, hh, h0]
  simp [Fintype.card_fun]

end Minus

end CFSG.Applications.LeanEval.FiveTransitive.Siegel
