module

public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.GroupTheory.Subgroup.Centralizer
public import Mathlib.GroupTheory.Commutator.Basic
public import Mathlib.Tactic.Group
public import Mathlib.Tactic.Ring

/-!
# C(5B), generic group theory I: Frattini after Z*, the inverted quotient

* `exists_sq_of_odd`: an element of odd order is a square of a power of itself.
* `frattini_of_zStar`: if `N` has odd order and contains every `[g, w]`, then `G = N · C_G(w)`.
* `inverted_mod_center`: `w` inverts `N/Z` when `C_N(w) ≤ Z` (`Z` central in `N`, `N` of odd order); `N/Z` is abelian.
-/

public section

namespace CFSG.LeanEval.Ore.M.C5B

variable {G : Type*} [Group G]

/-- An element of odd order is the square of a power of itself. -/
theorem exists_sq_of_odd (x : G) (h : Odd (orderOf x)) : ∃ y ∈ Subgroup.zpowers x, y * y = x := by
  obtain ⟨k, hk⟩ := h
  refine ⟨x ^ (k + 1), Subgroup.pow_mem _ (Subgroup.mem_zpowers x) _, ?_⟩
  rw [← pow_add, show k + 1 + (k + 1) = (2 * k + 1) + 1 by ring, pow_succ, ← hk, pow_orderOf_eq_one,
    one_mul]

/-- conjugation by `w` inverting `x` inverts every power of `x` -/
theorem inv_of_mem_zpowers {w x y : G} (hx : w * x * w⁻¹ = x⁻¹) (hy : y ∈ Subgroup.zpowers x) :
    w * y * w⁻¹ = y⁻¹ := by
  obtain ⟨m, rfl⟩ := Subgroup.mem_zpowers_iff.1 hy
  have h2 : (w * x * w⁻¹) ^ m = w * x ^ m * w⁻¹ := conj_zpow
  rw [hx] at h2
  rw [← h2, inv_zpow]

/-- Frattini-type factorisation `G = N · C_G(w)` for an involution `w` and odd-order `N` containing all `[g, w]`. -/
theorem frattini_of_zStar {w : G} (hw : w⁻¹ = w) {N : Subgroup G}
    (hodd : ∀ n ∈ N, Odd (orderOf n)) (hN : ∀ g : G, g * w * g⁻¹ * w⁻¹ ∈ N) (g : G) :
    ∃ n ∈ N, ∃ c : G, c * w = w * c ∧ g = n * c := by
  have hw2 : w * w = 1 := by
    have := mul_inv_cancel w
    rwa [hw] at this
  obtain ⟨u, hu⟩ : ∃ u, u = g * w * g⁻¹ * w⁻¹ := ⟨_, rfl⟩
  have huN : u ∈ N := hu ▸ hN g
  have huw : u * w = g * w * g⁻¹ := by rw [hu]; group
  have hinv : w * u * w⁻¹ = u⁻¹ := by
    have e1 : w * u * w⁻¹ = w * g * w * g⁻¹ * (w * w) := by
      rw [hu, hw]
      group
    have e2 : u⁻¹ = w * g * w * g⁻¹ := by
      rw [hu]
      simp only [mul_inv_rev, inv_inv, hw]
      group
    rw [e1, e2, hw2, mul_one]
  obtain ⟨y, hy, hyy⟩ := exists_sq_of_odd u (hodd u huN)
  have hyN : y ∈ N := (Subgroup.zpowers_le.2 huN) hy
  have hwy : w * y * w⁻¹ = y⁻¹ := inv_of_mem_zpowers hinv hy
  have hwy' : w * y⁻¹ * w⁻¹ = y := by
    calc w * y⁻¹ * w⁻¹ = (w * y * w⁻¹)⁻¹ := by group
      _ = y := by rw [hwy, inv_inv]
  have hyw : y * w * y⁻¹ = g * w * g⁻¹ := by
    calc y * w * y⁻¹ = y * (w * y⁻¹ * w⁻¹) * w := by group
      _ = y * y * w := by rw [hwy']
      _ = u * w := by rw [hyy]
      _ = g * w * g⁻¹ := huw
  refine ⟨y, hyN, y⁻¹ * g, ?_, by group⟩
  calc y⁻¹ * g * w = y⁻¹ * (g * w * g⁻¹) * g := by group
    _ = y⁻¹ * (y * w * y⁻¹) * g := by rw [hyw]
    _ = w * (y⁻¹ * g) := by group

/-- an involution `w` with `C_N(w) ≤ Z` (`Z` central in `N`, `N` of odd order) inverts `N` modulo `Z` -/
theorem inverted_mod_center {w : G} (hw : w⁻¹ = w) {N Z : Subgroup G}
    (hodd : ∀ n ∈ N, Odd (orderOf n)) (hwN : ∀ n ∈ N, w * n * w⁻¹ ∈ N)
    (hZc : ∀ z ∈ Z, ∀ n ∈ N, z * n = n * z) (hC : ∀ n ∈ N, w * n = n * w → n ∈ Z)
    {n : G} (hn : n ∈ N) : ∃ z ∈ Z, w * n * w⁻¹ = n⁻¹ * z := by
  have hw2 : w * w = 1 := by
    have := mul_inv_cancel w
    rwa [hw] at this
  have hw3 : w⁻¹ * w⁻¹ = 1 := by rw [hw]; exact hw2
  obtain ⟨a, ha⟩ : ∃ a, a = n⁻¹ * (w * n * w⁻¹) := ⟨_, rfl⟩
  have haN : a ∈ N := ha ▸ N.mul_mem (N.inv_mem hn) (hwN n hn)
  have hwa : w * a * w⁻¹ = a⁻¹ := by
    have e1 : w * a * w⁻¹ = (w * n⁻¹ * w⁻¹) * ((w * w) * n * (w⁻¹ * w⁻¹)) := by rw [ha]; group
    have e2 : a⁻¹ = w * n⁻¹ * w⁻¹ * n := by rw [ha]; group
    rw [e1, hw2, hw3, e2]; group
  obtain ⟨b, hb, hbb⟩ := exists_sq_of_odd a (hodd a haN)
  have hbN : b ∈ N := (Subgroup.zpowers_le.2 haN) hb
  have hwb : w * b * w⁻¹ = b⁻¹ := inv_of_mem_zpowers hwa hb
  have hnb : n * b ∈ N := N.mul_mem hn hbN
  have hfix : w * (n * b) = (n * b) * w := by
    have e1 : w * n * w⁻¹ = n * a := by rw [ha]; group
    have e2 : w * (n * b) * w⁻¹ = n * b := by
      calc w * (n * b) * w⁻¹ = (w * n * w⁻¹) * (w * b * w⁻¹) := by group
        _ = n * (b * b) * b⁻¹ := by rw [e1, hwb, hbb]
        _ = n * b := by group
    calc w * (n * b) = (w * (n * b) * w⁻¹) * w := by group
      _ = (n * b) * w := by rw [e2]
  have hz : n * b ∈ Z := hC _ hnb hfix
  refine ⟨(n * b) * (n * b), Z.mul_mem hz hz, ?_⟩
  have hcomm : (n * b) * b = b * (n * b) := hZc _ hz b hbN
  have e1 : w * n * w⁻¹ = n * a := by rw [ha]; group
  rw [e1, ← hbb]
  calc n * (b * b) = (n * b) * b := by group
    _ = n⁻¹ * ((n * b) * (n * b)) := by
      calc (n * b) * b = n⁻¹ * (n * ((n * b) * b)) := by group
        _ = n⁻¹ * (n * (b * (n * b))) := by rw [hcomm]
        _ = n⁻¹ * ((n * b) * (n * b)) := by group

end CFSG.LeanEval.Ore.M.C5B
