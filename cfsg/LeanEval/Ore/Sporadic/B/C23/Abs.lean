module

public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.Tactic.Group
public import Mathlib.Data.Nat.ModEq
public import Mathlib.Tactic.NormNum.Prime
public import Mathlib.Data.Nat.Prime.Basic

/-!
# B, 23: abstract conjugation transfer for the order-23 element `w`

If `c = g w^j g⁻¹` with `23 ∤ j` and `w ^ 23 = 1`, properties of `w` (no fixed vector; the commutant is fixed by a
power map) transfer to `c`.
-/

public section

namespace CFSG.LeanEval.Ore.B23

theorem exists_inv_exp {j : ℕ} (hj : ¬ 23 ∣ j) : ∃ k : ℕ, j * k % 23 = 1 := by
  have hp : Nat.Prime 23 := by norm_num
  have hcop : Nat.Coprime j 23 := ((Nat.Prime.coprime_iff_not_dvd hp).2 hj).symm
  obtain ⟨k, hk⟩ := Nat.exists_mul_mod_eq_one_of_coprime hcop (by norm_num : 1 < 23)
  exact ⟨k, hk.2⟩

theorem pow_exp_eq {G : Type*} [Group G] {w : G} (hw : w ^ 23 = 1) {j k : ℕ} (hk : j * k % 23 = 1) :
    (w ^ j) ^ k = w := by
  rw [← pow_mul, ← Nat.div_add_mod (j * k) 23, hk, pow_add, pow_mul, hw, one_pow, one_mul, pow_one]

theorem fix_abs {G V : Type*} [Group G] (act : V → G → V) (zero : V)
    (hmul : ∀ v g h, act (act v g) h = act v (g * h)) (hone : ∀ v, act v 1 = v)
    (hz : ∀ g, act zero g = zero) {w : G} (hw : w ^ 23 = 1) (hfix : ∀ u, act u w = u → u = zero)
    {c g : G} {j : ℕ} (hj : ¬ 23 ∣ j) (hcg : c = g * w ^ j * g⁻¹) {v : V} (hv : act v c = v) :
    v = zero := by
  have hcg' : c * g = g * w ^ j := by rw [hcg]; group
  have hu : act (act v g) (w ^ j) = act v g := by
    rw [hmul, ← hcg', ← hmul, hv]
  have hpow : ∀ (m : ℕ) (u : V), act u (w ^ j) = u → act u ((w ^ j) ^ m) = u := by
    intro m
    induction m with
    | zero => intro u _; simpa using hone u
    | succ m ih => intro u hu; rw [pow_succ, ← hmul, ih u hu, hu]
  obtain ⟨k, hk⟩ := exists_inv_exp hj
  have hu2 : act (act v g) w = act v g := by
    have := hpow k _ hu
    rwa [pow_exp_eq hw hk] at this
  have h0 := hfix _ hu2
  calc v = act (act v g) g⁻¹ := by rw [hmul, mul_inv_cancel, hone]
    _ = zero := by rw [h0, hz]

theorem frob_abs {G : Type*} [Group G] {w : G} (hw : w ^ 23 = 1) (n : ℕ)
    (Hw : ∀ s : G, s * w = w * s → s ^ n = s) {c g : G} {j : ℕ} (hj : ¬ 23 ∣ j)
    (hcg : c = g * w ^ j * g⁻¹) (s : G) (hs : s * c = c * s) : s ^ n = s := by
  obtain ⟨k, hk⟩ := exists_inv_exp hj
  have h1 : (g⁻¹ * s * g) * w ^ j = w ^ j * (g⁻¹ * s * g) := by
    have h : s * (g * w ^ j * g⁻¹) = (g * w ^ j * g⁻¹) * s := by rw [← hcg]; exact hs
    calc (g⁻¹ * s * g) * w ^ j = g⁻¹ * (s * (g * w ^ j * g⁻¹)) * g := by group
      _ = g⁻¹ * ((g * w ^ j * g⁻¹) * s) * g := by rw [h]
      _ = w ^ j * (g⁻¹ * s * g) := by group
  have h2 : (g⁻¹ * s * g) * w = w * (g⁻¹ * s * g) := by
    rw [← pow_exp_eq hw hk]
    exact (Commute.pow_right (show Commute (g⁻¹ * s * g) (w ^ j) from h1) k).eq
  have h3 := Hw _ h2
  have h4 : s = g * (g⁻¹ * s * g) * g⁻¹ := by group
  calc s ^ n = (g * (g⁻¹ * s * g) * g⁻¹) ^ n := by rw [← h4]
    _ = g * (g⁻¹ * s * g) ^ n * g⁻¹ := conj_pow
    _ = g * (g⁻¹ * s * g) * g⁻¹ := by rw [h3]
    _ = s := by group

theorem trivial_of_frob {G : Type*} [Group G] {s : G} (h1 : s ^ (2 ^ 11) = s) (m : ℕ)
    (h2 : s ^ (2 ^ m) = 1) : s = 1 := by
  have h3 : s ^ (2 ^ 11 - 1) = 1 := by
    have : s * s ^ (2 ^ 11 - 1) = s := by
      rw [← pow_succ']
      rw [show 2 ^ 11 - 1 + 1 = 2 ^ 11 by norm_num]
      exact h1
    exact mul_eq_left.1 this
  have hcop : Nat.Coprime (2 ^ m) (2 ^ 11 - 1) := by
    apply Nat.Coprime.pow_left
    exact (Nat.coprime_two_left).2 (by decide)
  have := pow_gcd_eq_one.2 ⟨h2, h3⟩
  rwa [Nat.Coprime.gcd_eq_one hcop, pow_one] at this

end CFSG.LeanEval.Ore.B23
