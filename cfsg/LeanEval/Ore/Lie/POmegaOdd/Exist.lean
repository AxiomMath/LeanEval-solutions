module

public import LeanEval.Ore.Lie.POmegaOdd.Swap

/-!
# A regular square-weight torus element exists when `|K| ≥ 4n + 3`
-/

public section

namespace CFSG.LeanEval.Ore

open Matrix

variable {n : ℕ} {K : Type} [Field K]

theorem exists_regular_square_weights [Finite K] (hq : 4 * n + 3 ≤ Nat.card K) :
    ∃ s : Fin n → Kˣ, Function.Injective (wOdd (K := K) (s * s)) := by
  haveI := Fintype.ofFinite K
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Kˣ)
  have hord : orderOf g = Fintype.card K - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_units, Nat.card_eq_fintype_card]
  have hN : 4 * n + 2 ≤ orderOf g := by
    rw [hord]; rw [Nat.card_eq_fintype_card] at hq; omega
  refine ⟨fun i => g ^ ((i : ℕ) + 1), ?_⟩
  let e : Ix n → ℤ
    | .inl i => 2 * ((i : ℕ) + 1)
    | .inr (.inl i) => -(2 * ((i : ℕ) + 1))
    | .inr (.inr ()) => 0
  have hw : ∀ a, wOdd (K := K) ((fun i : Fin n => g ^ ((i : ℕ) + 1)) * (fun i : Fin n => g ^ ((i : ℕ) + 1))) a
      = ((g ^ e a : Kˣ) : K) := by
    intro a
    rcases a with i | i | ⟨⟩
    · simp only [wOdd, e, Pi.mul_apply]
      rw [← pow_add, show ((i : ℕ) + 1 + ((i : ℕ) + 1)) = 2 * ((i : ℕ) + 1) by ring]
      simp [zpow_natCast]
      norm_cast
    · simp only [wOdd, e, Pi.mul_apply]
      rw [← pow_add, show ((i : ℕ) + 1 + ((i : ℕ) + 1)) = 2 * ((i : ℕ) + 1) by ring]
      simp [_root_.zpow_neg, zpow_natCast]
      norm_cast
    · simp [wOdd, e]
  have he : ∀ a, |e a| ≤ 2 * n := by
    intro a
    rcases a with ⟨i, hi⟩ | ⟨i, hi⟩ | ⟨⟩ <;> simp only [e] <;> rw [abs_le] <;> omega
  intro a b hab
  rw [hw, hw] at hab
  have h1 : g ^ e a = g ^ e b := Units.ext hab
  have h2 : g ^ (e a - e b) = 1 := by rw [_root_.zpow_sub, h1, mul_inv_cancel]
  have h3 : (orderOf g : ℤ) ∣ e a - e b := orderOf_dvd_iff_zpow_eq_one.2 h2
  have h4 : e a = e b := by
    have := Int.eq_zero_of_abs_lt_dvd h3 (by
      have := he a; have := he b
      rw [abs_lt]; constructor <;> (rw [abs_le] at *; omega))
    omega
  -- injectivity of `e`
  rcases a with ⟨i, hi⟩ | ⟨i, hi⟩ | ⟨⟩ <;> rcases b with ⟨j, hj⟩ | ⟨j, hj⟩ | ⟨⟩ <;>
    simp only [e] at h4 <;> simp [Fin.ext_iff] <;> omega

end CFSG.LeanEval.Ore
