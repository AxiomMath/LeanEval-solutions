module

public import LeanEval.Ore.Sporadic.J4Two.Word

/-!
# J4-2: coset sweeping in the normal subgroup `E = 2^11` of `Hj`

For `A B` and an abelian family `η` with `η c * η d = η (c ⊕ d)` and conjugation maps `Φ_A, Φ_{AB}, Φ_{ABA⁻¹}`:
`⁅A η c1, B η c2⁆ = η (Φ_A c1 ⊕ Φ_{AB} c2 ⊕ Φ_{AB} c1 ⊕ Φ_{ABA⁻¹} c2) * ⁅A, B⁆`.
-/

public section

namespace CFSG.LeanEval.Ore.J4Two

attribute [local instance] commutatorElement

variable {G : Type*} [Group G]

theorem sweep_comm (η : ℕ → G) (h0 : η 0 = 1) (hxor : ∀ c d, η c * η d = η (c ^^^ d)) (A B : G)
    (Φ1 Φ2 Φ3 : ℕ → ℕ) (h1 : ∀ c, A * η c * A⁻¹ = η (Φ1 c))
    (h2 : ∀ c, (A * B) * η c * (A * B)⁻¹ = η (Φ2 c))
    (h3 : ∀ c, (A * B * A⁻¹) * η c * (A * B * A⁻¹)⁻¹ = η (Φ3 c)) (c1 c2 : ℕ) :
    ⁅A * η c1, B * η c2⁆ = η (Φ1 c1 ^^^ Φ2 c2 ^^^ Φ2 c1 ^^^ Φ3 c2) * (A * B * A⁻¹ * B⁻¹) := by
  have hinv : ∀ c, (η c)⁻¹ = η c := fun c => by
    rw [inv_eq_iff_mul_eq_one, hxor, Nat.xor_self, h0]
  have M1 : ∀ X, A * (η c1 * X) = η (Φ1 c1) * (A * X) := fun X => by
    calc A * (η c1 * X) = (A * η c1 * A⁻¹) * (A * X) := by group
      _ = _ := by rw [h1]
  have M2 : ∀ X, A * (B * (η c2 * X)) = η (Φ2 c2) * (A * (B * X)) := fun X => by
    calc A * (B * (η c2 * X)) = ((A * B) * η c2 * (A * B)⁻¹) * (A * (B * X)) := by group
      _ = _ := by rw [h2]
  have M3 : ∀ X, A * (B * (η c1 * X)) = η (Φ2 c1) * (A * (B * X)) := fun X => by
    calc A * (B * (η c1 * X)) = ((A * B) * η c1 * (A * B)⁻¹) * (A * (B * X)) := by group
      _ = _ := by rw [h2]
  have M4 : ∀ X, A * (B * (A⁻¹ * (η c2 * X))) = η (Φ3 c2) * (A * (B * (A⁻¹ * X))) := fun X => by
    calc A * (B * (A⁻¹ * (η c2 * X))) =
        ((A * B * A⁻¹) * η c2 * (A * B * A⁻¹)⁻¹) * (A * (B * (A⁻¹ * X))) := by group
      _ = _ := by rw [h3]
  have key : ⁅A * η c1, B * η c2⁆ = A * (η c1 * (B * (η c2 * (η c1 * (A⁻¹ * (η c2 * B⁻¹)))))) := by
    simp only [commutatorElement_def, mul_inv_rev, hinv, mul_assoc]
  rw [key, M1, M2, M3, M4]
  have e : η (Φ1 c1 ^^^ Φ2 c2 ^^^ Φ2 c1 ^^^ Φ3 c2) =
      η (Φ1 c1) * (η (Φ2 c2) * (η (Φ2 c1) * η (Φ3 c2))) := by
    rw [hxor, hxor, hxor]
    simp only [Nat.xor_assoc]
  rw [e]
  simp only [mul_assoc]

end CFSG.LeanEval.Ore.J4Two
