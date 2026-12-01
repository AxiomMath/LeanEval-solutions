module

public import Mathlib.GroupTheory.Commutator.Basic
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.Tactic.Group
public import Mathlib.Algebra.Group.Commutator
public import Mathlib.Data.Nat.ModEq
public import LeanEval.Ore.Sporadic.Local.Cover

/-!
# Central-product absorption for commutators

If `n, s` commute with every element of a subgroup `K` all of whose elements are commutators of
elements of `K`, then `⁅n, s⁆ * k` is a commutator in `G` for every `k ∈ K`
(`commutator_mul_mem_commutatorSet`), and a prime-power scaling variant
(`pow_mul_mem_commutatorSet`).  Both are building blocks for the local covering arguments for the
sporadic groups (convention `⁅x, y⁆ = x y x⁻¹ y⁻¹`).
-/

public section

namespace CFSG.LeanEval.Ore

attribute [local instance] commutatorElement

variable {G : Type _} [Group G]

/-- Helper: commuting elements can be swapped in front of a product. -/
theorem swap_aux {x y : G} (h : x * y = y * x) (z : G) : x * (y * z) = y * (x * z) := by
  rw [← mul_assoc, h, mul_assoc]

/-- L1: central-product absorption. Mathlib's convention is `⁅x, y⁆ = x * y * x⁻¹ * y⁻¹`. -/
theorem commutatorElement_mul_mul_of_commute (n s a b : G)
    (hna : n * a = a * n) (hnb : n * b = b * n) (hsa : s * a = a * s) (hsb : s * b = b * s) :
    ⁅n * a, s * b⁆ = ⁅n, s⁆ * ⁅a, b⁆ := by
  have i1 : ∀ {x y : G}, x * y = y * x → x⁻¹ * y = y * x⁻¹ := fun h => (Commute.inv_left h).eq
  have hna' := i1 hna
  have hnb' := i1 hnb
  have hsa' := i1 hsa
  have hsb' := i1 hsb
  -- a, b, and their inverses commute with n, s, n⁻¹, s⁻¹
  have hai : ∀ {x : G}, x * a = a * x → x * a⁻¹ = a⁻¹ * x := fun h => (Commute.inv_right h).eq
  have hbi : ∀ {x : G}, x * b = b * x → x * b⁻¹ = b⁻¹ * x := fun h => (Commute.inv_right h).eq
  -- c = ⁅a,b⁆ commutes with n⁻¹ and s⁻¹
  have hc : ∀ {x : G}, x * a = a * x → x * b = b * x → x * ⁅a, b⁆ = ⁅a, b⁆ * x := by
    intro x hxa hxb
    exact ((Commute.mul_right (Commute.mul_right (Commute.mul_right
      (show Commute x a from hxa) (show Commute x b from hxb)) (show Commute x a⁻¹ from hai hxa))
      (show Commute x b⁻¹ from hbi hxb))).eq
  have hcn := hc hna' hnb'
  have hcs := hc hsa' hsb'
  simp only [commutatorElement_def, mul_inv_rev, mul_assoc] at *
  have step : a * (b * (a⁻¹ * (n⁻¹ * (b⁻¹ * s⁻¹)))) =
      n⁻¹ * (a * (b * (a⁻¹ * (b⁻¹ * s⁻¹)))) := by
    rw [swap_aux (hai hna').symm, swap_aux hnb'.symm, swap_aux hna'.symm]
  rw [swap_aux hsa.symm, step, hcs]

/-- If `n, s` centralise `K` and every `k ∈ K` is a commutator inside `K`, then `⁅n, s⁆ * k ∈ commutatorSet G` for all `k ∈ K`. -/
theorem commutator_mul_mem_commutatorSet (K : Subgroup G) (n s : G)
    (hn : ∀ k ∈ K, n * k = k * n) (hs : ∀ k ∈ K, s * k = k * s)
    (hK : ∀ k ∈ K, ∃ a ∈ K, ∃ b ∈ K, ⁅a, b⁆ = k) :
    ∀ k ∈ K, ⁅n, s⁆ * k ∈ commutatorSet G := by
  intro k hk
  obtain ⟨a, ha, b, hb, rfl⟩ := hK k hk
  exact mem_commutatorSet_iff.2 ⟨n * a, s * b,
    commutatorElement_mul_mul_of_commute n s a b (hn a ha) (hn b hb) (hs a ha) (hs b hb)⟩

/-- Central-product absorption for a prime-order `t` inverted-or-scaled by `n`. -/
theorem pow_mul_mem_commutatorSet (K : Subgroup G) (t n : G) (p m : ℕ) (hp : p.Prime)
    (ht : orderOf t = p) (hconj : n * t * n⁻¹ = t ^ (m + 1)) (hcop : Nat.Coprime m p)
    (htK : ∀ k ∈ K, t * k = k * t) (hnK : ∀ k ∈ K, n * k = k * n)
    (hK : ∀ k ∈ K, ∃ a ∈ K, ∃ b ∈ K, ⁅a, b⁆ = k) :
    ∀ i : ℕ, ∀ k ∈ K, t ^ i * k ∈ commutatorSet G := by
  intro i k hk
  obtain ⟨u, hu⟩ := Nat.exists_mul_mod_eq_one_of_coprime hcop hp.one_lt
  have hsK : ∀ k ∈ K, t ^ (u * i) * k = k * t ^ (u * i) := fun k hk =>
    ((Commute.pow_left (show Commute t k from htK k hk) _)).eq
  have hcomm : ⁅n, t ^ (u * i)⁆ = t ^ i := by
    have e1 : ⁅n, t ^ (u * i)⁆ = (n * t * n⁻¹) ^ (u * i) * (t ^ (u * i))⁻¹ := by
      rw [commutatorElement_def, conj_pow]
    rw [e1, hconj, ← pow_mul, ← zpow_natCast, ← zpow_natCast, ← zpow_neg, ← zpow_add]
    rw [← zpow_natCast t i, zpow_eq_zpow_iff_modEq, ht]
    have hu' : ((m : ℤ) * u) % p = 1 := by
      have := congrArg (fun x : ℕ => (x : ℤ)) hu.2
      simpa [Int.natCast_mod] using this
    have e : (((m + 1) * (u * i) : ℕ) : ℤ) + -((u * i : ℕ) : ℤ) = ((m : ℤ) * u) * i := by
      push_cast; ring
    rw [e]
    unfold Int.ModEq
    rw [Int.mul_emod, hu']
    simp [Int.emod_emod_of_dvd]
  have := commutator_mul_mem_commutatorSet K n (t ^ (u * i)) hnK hsK hK k hk
  rwa [hcomm] at this

end CFSG.LeanEval.Ore
