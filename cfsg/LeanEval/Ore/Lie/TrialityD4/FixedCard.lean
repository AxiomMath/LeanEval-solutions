module

public import Mathlib.GroupTheory.SpecificGroups.Cyclic
public import Mathlib.FieldTheory.Finite.Basic
public import CFSG.LieType.Steinberg.TwistedD4.RankOne
public import CFSG.Assembly.OrderReductions.LinearOrders

/-!
# `|fixedField σ| = q` for `σ = Frob_q` on a field with `q³` elements.
-/

public noncomputable section

namespace CFSG.LeanEval.Ore.TrialityD4Core

open CFSG.LieType.Steinberg.TwistedD4

theorem card_fixedField_eq {K : Type} [Field K] [Finite K] {σ : K →+* K} {q : ℕ} (hq : 2 ≤ q)
    (hK : Nat.card K = q ^ 3) (hσ : ∀ c, σ c = c ^ q) : Nat.card (fixedField σ) = q := by
  classical
  have : Fintype K := Fintype.ofFinite K
  have hmem : ∀ x : K, x ∈ fixedField σ ↔ x ^ q = x := fun x => by
    rw [← hσ]; exact Iff.rfl
  have h1 : Nat.card (fixedField σ) = Nat.card {x : K // x ^ q = x} :=
    Nat.card_congr (Equiv.subtypeEquivRight hmem)
  rw [h1, Nat.card_eq_fintype_card, Fintype.card_subtype]
  set N := (Finset.univ.filter fun x : K => x ^ q = x) with hN
  have hdvd : q - 1 ∣ Nat.card K - 1 := by
    rw [hK]
    have : q ^ 3 - 1 = (q - 1) * (q ^ 2 + q + 1) := by
      obtain ⟨m, rfl⟩ : ∃ m, q = m + 1 := ⟨q - 1, by omega⟩
      simp only [Nat.add_sub_cancel]
      have : (m + 1) ^ 3 = m * ((m + 1) ^ 2 + (m + 1) + 1) + 1 := by ring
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

end CFSG.LeanEval.Ore.TrialityD4Core
