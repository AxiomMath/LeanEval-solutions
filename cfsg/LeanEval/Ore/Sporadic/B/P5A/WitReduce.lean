module

public import LeanEval.Ore.Sporadic.Local.Cover
public import LeanEval.Ore.Sporadic.Local.L2
public import LeanEval.Ore.Sporadic.B.P5A.Words
public import Mathlib.Tactic.Group
public import Mathlib.Tactic.NormNum.Prime

/-!
# Reducing per-class witnesses to `H_P5A_outer_wit2` (generic)

* `commute_evalW`: an element commuting with `a, b, z` commutes with every word in them.
* `reduce_a`: if `n t n⁻¹ = t²`, `t⁵ = 1`, `n` commutes with `r` and `t * r` is a commutator, so is
  `t^a * r` for every `5 ∤ a`.
* `reduce_k`: if `c` centralises `t` and `c r c⁻¹ = r^k`, then `t^a * r` a commutator gives
  `t^a * r^k` a commutator.
-/

public section

namespace CFSG.LeanEval.Ore.P5A

variable {G : Type*} [Group G]

theorem commute_evalW (n a b z : G) (ha : n * a = a * n) (hb : n * b = b * n) (hz : n * z = z * n)
    (w : List Letter) : n * evalW a b z w = evalW a b z w * n := by
  have ca : Commute n a := ha
  have cb : Commute n b := hb
  have cz : Commute n z := hz
  induction w with
  | nil => simp
  | cons l w ih =>
    rw [evalW_cons]
    have hl : Commute n (let g := if l.1 = 0 then a else if l.1 = 1 then b else z
        if l.2 then g⁻¹ else g) := by
      obtain ⟨i, s⟩ := l
      by_cases h0 : i = 0 <;> by_cases h1 : i = 1 <;> cases s <;> simp [h0, h1] <;>
        first | exact ca | exact cb | exact cz | exact ca.inv_right | exact cb.inv_right |
          exact cz.inv_right
    exact (hl.mul_right (show Commute n _ from ih)).eq

theorem reduce_a (t n r : G) (ht5 : t ^ 5 = 1) (hnt : n * t * n⁻¹ = t ^ 2) (hnr : n * r = r * n)
    (hbase : t * r ∈ commutatorSet G) (a : ℕ) (ha : ¬ 5 ∣ a) : t ^ a * r ∈ commutatorSet G := by
  have key : ∀ k : ℕ, t ^ (2 ^ k) * r ∈ commutatorSet G := by
    intro k
    induction k with
    | zero => simpa using hbase
    | succ k ih =>
      have h1 : n * (t ^ (2 ^ k) * r) * n⁻¹ = t ^ (2 ^ (k + 1)) * r := by
        have hc : n * r * n⁻¹ = r := by rw [hnr]; group
        calc n * (t ^ (2 ^ k) * r) * n⁻¹ = (n * t * n⁻¹) ^ (2 ^ k) * (n * r * n⁻¹) := by
              rw [conj_pow]; group
          _ = t ^ (2 ^ (k + 1)) * r := by rw [hnt, hc, ← pow_mul, pow_succ']
      rw [← h1]; exact CFSG.LeanEval.Ore.Sporadic.Local.conj_mem_commutatorSet ih
  have hmod : ∃ k : ℕ, 2 ^ k % 5 = a % 5 := by
    have : a % 5 = 1 ∨ a % 5 = 2 ∨ a % 5 = 3 ∨ a % 5 = 4 := by omega
    rcases this with h | h | h | h
    · exact ⟨0, by simp [h]⟩
    · exact ⟨1, by simp [h]⟩
    · exact ⟨3, by simp [h]⟩
    · exact ⟨2, by simp [h]⟩
  obtain ⟨k, hk⟩ := hmod
  have : t ^ a = t ^ (2 ^ k) := by
    rw [← Nat.mod_add_div a 5, ← Nat.mod_add_div (2 ^ k) 5, hk, pow_add, pow_add, pow_mul,
      pow_mul, ht5, one_pow, one_pow]
  rw [this]; exact key k

theorem reduce_k (t r c : G) (k a : ℕ) (hct : c * t * c⁻¹ = t) (hcr : c * r * c⁻¹ = r ^ k)
    (h : t ^ a * r ∈ commutatorSet G) : t ^ a * r ^ k ∈ commutatorSet G := by
  have : c * (t ^ a * r) * c⁻¹ = t ^ a * r ^ k := by
    calc c * (t ^ a * r) * c⁻¹ = (c * t * c⁻¹) ^ a * (c * r * c⁻¹) := by rw [conj_pow]; group
      _ = t ^ a * r ^ k := by rw [hct, hcr]
  rw [← this]; exact CFSG.LeanEval.Ore.Sporadic.Local.conj_mem_commutatorSet h

/-- Rationality lifts along a central-by-`⟨t⟩` extension: if `Φ (c r c⁻¹) = Φ (r ^ k)` and
`5 ∤ o(r)`, then `c r c⁻¹ = r ^ k`. -/
theorem rat_lift {C R : Type*} [Group C] [Group R] (Φ : C →* R) (t : C) (ht5 : t ^ 5 = 1)
    (htc : ∀ c : C, t * c = c * t) (hker : ∀ x : C, Φ x = 1 → x ∈ Subgroup.zpowers t)
    (c r : C) (k : ℕ) (hr : ¬ 5 ∣ orderOf r) (hΦ : Φ (c * r * c⁻¹) = Φ (r ^ k)) :
    c * r * c⁻¹ = r ^ k := by
  set z : C := (r ^ k)⁻¹ * (c * r * c⁻¹) with hz
  have hzmem : z ∈ Subgroup.zpowers t :=
    hker _ (by rw [hz, map_mul, map_inv, hΦ, inv_mul_cancel])
  have hz5 : z ^ 5 = 1 := by
    obtain ⟨j, hj⟩ := Subgroup.mem_zpowers_iff.mp hzmem
    rw [← hj, ← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, ht5, one_zpow]
  have hcomm : Commute (r ^ k) z := by
    obtain ⟨j, hj⟩ := Subgroup.mem_zpowers_iff.mp hzmem
    rw [← hj]
    exact ((show Commute t (r ^ k) from htc _).symm).zpow_right j
  have hx : c * r * c⁻¹ = r ^ k * z := by rw [hz]; group
  set m := orderOf r with hm
  have hrm0 : r ^ m = 1 := pow_orderOf_eq_one r
  have hconj : (c * r * c⁻¹) ^ m = 1 := by rw [conj_pow, hrm0]; group
  have hzm : z ^ m = 1 := by
    have := hconj
    rw [hx, hcomm.mul_pow] at this
    have hrm : (r ^ k) ^ m = 1 := by
      rw [← pow_mul, mul_comm, pow_mul, hrm0, one_pow]
    rwa [hrm, one_mul] at this
  have hord : orderOf z ∣ Nat.gcd 5 m :=
    Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one hz5) (orderOf_dvd_of_pow_eq_one hzm)
  have hg : Nat.gcd 5 m = 1 :=
    ((Nat.Prime.coprime_iff_not_dvd (by norm_num : Nat.Prime 5)).mpr hr)
  rw [hg] at hord
  have hz1 : z = 1 := orderOf_eq_one_iff.mp (Nat.dvd_one.mp hord)
  rw [hx, hz1, mul_one]

end CFSG.LeanEval.Ore.P5A
