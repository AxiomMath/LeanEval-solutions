module

public import LeanEval.Ore.Sporadic.B.Primes.CycAut
public import LeanEval.Ore.Sporadic.B.Primes.CycTwo
public import Mathlib.GroupTheory.NoncommCoprod

/-!
# H17: `C(t) = ⟨t⟩ × 2²`, with `x` swapping the two 2A involutions

`h17_cover`: from `t` of order 17, `x t x⁻¹ = t³`, commuting involutions `k1 ≠ k2` centralising `t`
with `x k1 x⁻¹ = k2`, `x k2 x⁻¹ = k1`, `|C(t)| ≤ 68` and the witnesses `t k1 k2` (34a), `t k1` (34b),
`t k2` (34c), get `HOdd 17 {t, t⁻¹}` (via `cyc_cover_aut`, `K = 2 × 2`, `φ` = swap).
-/

public section

namespace CFSG.LeanEval.Ore

variable {G : Type*} [Group G]

/-- the swap of `2 × 2` -/
@[expose] def swap22 : Multiplicative (ZMod 2) × Multiplicative (ZMod 2) →
    Multiplicative (ZMod 2) × Multiplicative (ZMod 2) := fun k => (k.2, k.1)

/-- The Klein four-group `2 × 2`. -/
abbrev K4 := Multiplicative (ZMod 2) × Multiplicative (ZMod 2)

/-- Representatives of the witnesses `t k1 k2`, `t k1`, `t k2` (34a, 34b, 34c) in `K4`. -/
@[expose] def R17 : List (ℕ × K4) :=
  [(1, 1), (1, (Multiplicative.ofAdd 1, Multiplicative.ofAdd 1)), (1, (Multiplicative.ofAdd 1, 1)),
    (1, (1, Multiplicative.ofAdd 1))]

/-- Iterates of the swap depend only on the parity of the iteration count. -/
theorem swap22_iter (j : ℕ) (k : K4) : swap22^[j] k = swap22^[j % 2] k := by
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    rcases j with _ | _ | j
    · rfl
    · rfl
    · rw [show j + 2 = (j + 1) + 1 by omega, Function.iterate_succ_apply', Function.iterate_succ_apply',
        show (j + 1 + 1) % 2 = j % 2 by omega, ← ih j (by omega)]
      rfl

/-- `3` is a primitive root mod 17. -/
theorem h17_j : ∀ i, i < 17 → 0 < i → ∃ j, j < 17 ∧ (3 ^ j * 1) % 17 = i := by decide

/-- Every element of `K4` is, up to the swap, one of the listed representatives with exponent 1. -/
theorem h17_k : ∀ j, j < 2 → ∀ k : K4, ∃ r ∈ R17, r.1 = 1 ∧ swap22^[j] r.2 = k := by decide

/-- The fusion hypothesis of `cyc_cover_aut` for `p = 17`, `K = K4`. -/
theorem h17_fus : ∀ i, i < 17 → 0 < i → ∀ k : K4, True →
    ∃ r ∈ R17, ∃ j, j < 17 ∧ ∃ τ : K4, (3 ^ j * r.1) % 17 = i ∧ swap22^[j] (τ * r.2 * τ⁻¹) = k := by
  intro i hi hi0 k _
  obtain ⟨j, hj, hji⟩ := h17_j i hi hi0
  obtain ⟨r, hr, hr1, hrk⟩ := h17_k (j % 2) (Nat.mod_lt _ (by norm_num)) k
  refine ⟨r, hr, j, hj, 1, by rw [hr1]; exact hji, ?_⟩
  rw [one_mul, inv_one, mul_one, swap22_iter]; exact hrk

/-- The H17 covering lemma; see the module docstring. -/
theorem h17_cover [Finite G] {t x k1 k2 : G} (ht : orderOf t = 17) (hx : x * t * x⁻¹ = t ^ 3)
    (h1 : k1 * k1 = 1) (h2 : k2 * k2 = 1) (h12 : k1 * k2 = k2 * k1) (n1 : k1 ≠ 1) (n2 : k2 ≠ 1)
    (n12 : k1 ≠ k2) (ht1 : t * k1 = k1 * t) (ht2 : t * k2 = k2 * t)
    (hx1 : x * k1 * x⁻¹ = k2) (hx2 : x * k2 * x⁻¹ = k1)
    (hcard : Nat.card (Subgroup.centralizer ({t} : Set G)) ≤ 68)
    (w0 : t * (k1 * k2) ∈ commutatorSet G) (w1 : t * k1 ∈ commutatorSet G)
    (w2 : t * k2 ∈ commutatorSet G) :
    ∀ t' ∈ ({t, t⁻¹} : Set G), ∀ g ∈ Subgroup.centralizer {t'}, t' ∈ Subgroup.zpowers g →
      (∀ q, q.Prime → q ≠ 2 → q < 17 → ¬ q ∣ orderOf g) → g ∈ commutatorSet G := by
  classical
  have hp : Nat.Prime 17 := by decide
  let f1 := twoHom k1 h1
  let f2 := twoHom k2 h2
  have hc : ∀ a b, Commute (f1 a) (f2 b) := by
    intro a b
    simp only [f1, f2, twoHom_apply]
    exact (Commute.pow_pow (show Commute k1 k2 from h12) _ _)
  let ψ := MonoidHom.noncommCoprod f1 f2 hc
  have hψ : ∀ a b, ψ (a, b) = k1 ^ (Multiplicative.toAdd a).val * k2 ^ (Multiplicative.toAdd b).val :=
    fun a b => rfl
  have hval : ∀ a : Multiplicative (ZMod 2), a = 1 ∨ a = Multiplicative.ofAdd 1 := by decide
  have h1v : (Multiplicative.toAdd (Multiplicative.ofAdd (1 : ZMod 2))).val = 1 := rfl
  have h0v : (Multiplicative.toAdd (1 : Multiplicative (ZMod 2))).val = 0 := rfl
  have hinj : Function.Injective ψ := by
    rw [injective_iff_map_eq_one]
    rintro ⟨a, b⟩ hab
    rw [hψ] at hab
    rcases hval a with rfl | rfl <;> rcases hval b with rfl | rfl
    · rfl
    · rw [h0v, h1v, pow_zero, pow_one, one_mul] at hab; exact absurd hab n2
    · rw [h0v, h1v, pow_zero, pow_one, mul_one] at hab; exact absurd hab n1
    · rw [h1v, pow_one, pow_one] at hab
      exact absurd ((mul_eq_one_iff_eq_inv.1 hab).trans (inv_eq_of_mul_eq_one_right h2)) n12
  have htψ : ∀ k, ψ k * t = t * ψ k := by
    rintro ⟨a, b⟩
    rw [hψ]
    rcases hval a with rfl | rfl <;> rcases hval b with rfl | rfl <;>
      simp only [h0v, h1v, pow_zero, pow_one, one_mul, mul_one]
    · exact ht2.symm
    · exact ht1.symm
    · rw [mul_assoc, ← ht2, ← mul_assoc, ← ht1, mul_assoc]
  have hxψ : ∀ k, x * ψ k * x⁻¹ = ψ (swap22 k) := by
    rintro ⟨a, b⟩
    show x * ψ (a, b) * x⁻¹ = ψ (b, a)
    rw [hψ, hψ]
    rcases hval a with rfl | rfl <;> rcases hval b with rfl | rfl <;>
      simp only [h0v, h1v, pow_zero, pow_one, one_mul, mul_one, mul_inv_cancel]
    · exact hx2
    · exact hx1
    · calc x * (k1 * k2) * x⁻¹ = (x * k1 * x⁻¹) * (x * k2 * x⁻¹) := by group
        _ = k2 * k1 := by rw [hx1, hx2]
        _ = k1 * k2 := h12.symm
  have hK : Nat.card (Multiplicative (ZMod 2) × Multiplicative (ZMod 2)) = 4 := by
    rw [Nat.card_eq_fintype_card]; rfl
  refine cyc_cover_aut (p := 17) (a := 3) hp ht hx ψ hinj (by rw [hK]; decide) htψ swap22 hxψ
    (by rw [hK]; exact hcard) (fun _ => True) (fun _ _ => trivial)
    R17 ?_ h17_fus
  intro r hr
  simp only [R17, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl
  · simp only [map_one, mul_one, pow_one]
    exact zpowers_subset_commutatorSet hp ht hx (by decide) (Subgroup.mem_zpowers t)
  · show t ^ 1 * ψ (_, _) ∈ _
    rw [hψ, h1v, pow_one, pow_one, pow_one]; exact w0
  · show t ^ 1 * ψ (_, _) ∈ _
    rw [hψ, h1v, h0v, pow_one, pow_one, pow_zero, mul_one]; exact w1
  · show t ^ 1 * ψ (_, _) ∈ _
    rw [hψ, h1v, h0v, pow_one, pow_one, pow_zero, one_mul]; exact w2

end CFSG.LeanEval.Ore
