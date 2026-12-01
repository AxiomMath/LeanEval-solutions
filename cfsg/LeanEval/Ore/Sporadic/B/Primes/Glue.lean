module

public import CFSG.Sporadic.Bridge.Common
public import Mathlib.Algebra.BigOperators.Group.List.Basic

/-!
# Glue for word products

Small lemmas relating homomorphic images of word products (`wordProd`) to chains of partial products.
-/

public section

namespace CFSG.LeanEval.Ore

open CFSG.Sporadic.Bridge

/-- A chain of partial products `P j` witnesses `φ (wordProd x w) = P w.length`. -/
theorem wordProd_chain {G M : Type*} [Group G] [Monoid M] (φ : G →* M) (x : ℕ → G)
    (L : ℕ × Bool → M) (hL : ∀ l : ℕ × Bool, φ (if l.2 then x l.1 else (x l.1)⁻¹) = L l)
    (w : List (ℕ × Bool)) (P : ℕ → M) (h0 : P 0 = 1)
    (hs : ∀ j < w.length, P (j + 1) = P j * L (w.getD j (0, true))) :
    φ (wordProd x w) = P w.length := by
  have key : ∀ j, j ≤ w.length → φ (wordProd x (w.take j)) = P j := by
    intro j
    induction j with
    | zero => intro _; simp [wordProd, h0]
    | succ j ih =>
      intro hj
      have hj' : j < w.length := hj
      have e : w.take (j + 1) = w.take j ++ [w.getD j (0, true)] := by
        rw [List.take_succ]
        have : w[j]? = some (w.getD j (0, true)) := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj']; rfl
        rw [this]; rfl
      rw [e, hs j hj', ← ih (Nat.le_of_lt hj')]
      simp only [wordProd, List.map_append, List.prod_append, List.map_cons, List.map_nil,
        List.prod_cons, List.prod_nil, mul_one, map_mul]
      rw [hL]
  have := key w.length le_rfl
  simpa using this

/-- Inverse letters: if `φ x * Y = 1` then `φ x⁻¹ = Y`. -/
theorem map_inv_eq_of_mul_eq_one {G M : Type*} [Group G] [Monoid M] (φ : G →* M) (x : G) {Y : M}
    (h : φ x * Y = 1) : φ x⁻¹ = Y := by
  calc φ x⁻¹ = φ x⁻¹ * (φ x * Y) := by rw [h, mul_one]
    _ = (φ x⁻¹ * φ x) * Y := by rw [mul_assoc]
    _ = Y := by rw [← map_mul, inv_mul_cancel, map_one, one_mul]

end CFSG.LeanEval.Ore
