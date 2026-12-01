module

public import Mathlib.FieldTheory.Finite.Basic
public import CFSG.Assembly.OrderReductions.LinearOrders

/-!
# `|fixed field of θ| = q` for `θ = Frob_q` on a field with `q²` elements (²E₆ item R)
-/

public section

namespace CFSG.LeanEval.Ore.TwistedE6Core

theorem card_eqLocusField_eq {K : Type} [Field K] [Finite K] {θ : K →+* K} {q : ℕ} (hq : 2 ≤ q)
    (hK : Nat.card K = q ^ 2) (hθ : ∀ c, θ c = c ^ q) :
    Nat.card (RingHom.eqLocusField θ (RingHom.id K)) = q := by
  classical
  have : Fintype K := Fintype.ofFinite K
  have hmem : ∀ x : K, x ∈ RingHom.eqLocusField θ (RingHom.id K) ↔ x ^ q = x := fun x => by
    rw [RingHom.mem_eqLocusField, hθ]; rfl
  have h1 : Nat.card (RingHom.eqLocusField θ (RingHom.id K)) = Nat.card {x : K // x ^ q = x} :=
    Nat.card_congr (Equiv.subtypeEquivRight hmem)
  rw [h1, Nat.card_eq_fintype_card, Fintype.card_subtype]
  set N := (Finset.univ.filter fun x : K => x ^ q = x) with hN
  have hdvd : q - 1 ∣ Nat.card K - 1 := by
    rw [hK]
    have : q ^ 2 - 1 = (q - 1) * (q + 1) := by
      obtain ⟨m, rfl⟩ : ∃ m, q = m + 1 := ⟨q - 1, by omega⟩
      simp only [Nat.add_sub_cancel]
      have : (m + 1) ^ 2 = m * (m + 1 + 1) + 1 := by ring
      omega
    rw [this]; exact Dvd.intro _ rfl
  have hR : Nat.card (rootsOfUnity (q - 1) K) = q - 1 := by
    rw [CFSG.OrderReductions.LinearOrders.card_rootsOfUnity_finite_field, Nat.gcd_eq_left hdvd]
  have hq0 : q - 1 ≠ 0 := by omega
  let f : rootsOfUnity (q - 1) K → K := fun u => ((u : Kˣ) : K)
  have hf : Function.Injective f := fun u v h =>
    Subtype.ext (Units.ext h)
  have hNeq : N = insert 0 (Finset.univ.image f) := by
    ext x
    simp only [hN, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_image]
    constructor
    · intro hx
      by_cases h0 : x = 0
      · exact Or.inl h0
      · right
        have h1 : x ^ (q - 1) = 1 := by
          have : x * x ^ (q - 1) = x * 1 := by
            rw [mul_one, ← pow_succ', Nat.sub_add_cancel (by omega)]; exact hx
          exact mul_left_cancel₀ h0 this
        refine ⟨⟨Units.mk0 x h0, ?_⟩, rfl⟩
        rw [mem_rootsOfUnity]
        exact Units.ext (by simpa using h1)
    · rintro (rfl | ⟨u, rfl⟩)
      · simp; omega
      · have h1 := (mem_rootsOfUnity _ _).1 u.2
        have h2 : ((u : Kˣ) : K) ^ (q - 1) = 1 := by
          have := congrArg Units.val h1
          simpa using this
        change ((u : Kˣ) : K) ^ q = ((u : Kˣ) : K)
        have hq1 : q = (q - 1) + 1 := by omega
        calc ((u : Kˣ) : K) ^ q = ((u : Kˣ) : K) ^ (q - 1) * ((u : Kˣ) : K) := by
              rw [← pow_succ, ← hq1]
          _ = _ := by rw [h2, one_mul]
  rw [hNeq, Finset.card_insert_of_notMem, Finset.card_image_of_injective _ hf]
  · simp only [Finset.card_univ]
    rw [Nat.card_eq_fintype_card] at hR
    rw [hR]; omega
  · simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
    intro u h
    exact (Units.ne_zero _) h

theorem frob_sq_eq_id {K : Type} [Field K] [Finite K] {θ : K →+* K} {q : ℕ}
    (hK : Nat.card K = q ^ 2) (hθ : ∀ c, θ c = c ^ q) (c : K) : θ (θ c) = c := by
  have : Fintype K := Fintype.ofFinite K
  rw [hθ, hθ, ← pow_mul, ← sq, ← hK, Nat.card_eq_fintype_card]
  exact FiniteField.pow_card c

end CFSG.LeanEval.Ore.TwistedE6Core
