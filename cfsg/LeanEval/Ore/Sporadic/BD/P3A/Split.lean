module

public import LeanEval.Ore.Sporadic.Local.Absorb
public import LeanEval.Ore.Basic

/-!
# P3A: index-2 variant of the H-split (`p = 3`)

`C(t) = ⟨t⟩ · K` with `K0 ≤ K`, `α` inverting `t` and centralising `K`.  Elements `t^i k`, `k ∈ K0`
are commutators from Ore for `K0` (central-product absorption); the elements with `k ∈ K \ K0`
are supplied by the hypotheses `hout0`, `hout1` (`i = 0, 1`; `i = 2` is `α`-conjugate to `i = 1`).
Normality, index and centrelessness of `K0` are not needed by this lemma.
-/

public section

namespace CFSG.LeanEval.Ore.P3A

attribute [local instance] commutatorElement

variable {G : Type*} [Group G]

/-- The commutator set is invariant under conjugation. -/
theorem conj_mem_commutatorSet {x : G} (α : G) (hx : x ∈ commutatorSet G) :
    α * x * α⁻¹ ∈ commutatorSet G := by
  obtain ⟨a, b, rfl⟩ := mem_commutatorSet_iff.1 hx
  refine mem_commutatorSet_iff.2 ⟨α * a * α⁻¹, α * b * α⁻¹, ?_⟩
  simp only [commutatorElement_def]
  group

/-- `t^i q` is a commutator for all `i` once `q` and `t q` are, given `α` inverting `t` and
centralising `q`. -/
theorem pow_mul_mem_of_two {t α q : G} (ht : t ^ 3 = 1) (hα : α * t * α⁻¹ = t⁻¹)
    (hαq : α * q = q * α) (h0 : q ∈ commutatorSet G) (h1 : t * q ∈ commutatorSet G) :
    ∀ i : ℕ, t ^ i * q ∈ commutatorSet G := by
  intro i
  have h2 : t ^ 2 * q ∈ commutatorSet G := by
    have := conj_mem_commutatorSet α h1
    have e : α * (t * q) * α⁻¹ = t ^ 2 * q := by
      calc α * (t * q) * α⁻¹ = (α * t * α⁻¹) * (α * q * α⁻¹) := by group
        _ = t⁻¹ * q := by rw [hα, hαq]; group
        _ = t ^ 2 * q := by
          congr 1
          rw [inv_eq_of_mul_eq_one_right (show t * t ^ 2 = 1 by rw [← pow_succ']; exact ht)]
    rwa [e] at this
  have hi : t ^ i = t ^ (i % 3) := by
    conv_lhs => rw [← Nat.mod_add_div i 3, pow_add, pow_mul, ht, one_pow, mul_one]
  rw [hi]
  rcases (by omega : i % 3 = 0 ∨ i % 3 = 1 ∨ i % 3 = 2) with h | h | h <;> rw [h]
  · simpa using h0
  · simpa using h1
  · exact h2

/-- Every element of `C(t) = ⟨t⟩ K` is a commutator. -/
theorem centralizer_subset_commutatorSet_idx2 {t α : G} (ht : orderOf t = 3)
    (hα : α * t * α⁻¹ = t⁻¹) (K K0 : Subgroup G) (hK0 : K0 ≤ K)
    (htK : ∀ k ∈ K, t * k = k * t) (hαK : ∀ k ∈ K, α * k = k * α)
    (hdec : ∀ g ∈ Subgroup.centralizer ({t} : Set G), ∃ k : ℕ, ∃ q ∈ K, g = t ^ k * q)
    (hOre : ∀ k ∈ K0, ∃ a ∈ K0, ∃ b ∈ K0, ⁅a, b⁆ = k)
    (hout0 : ∀ q ∈ K, q ∉ K0 → q ∈ commutatorSet G)
    (hout1 : ∀ q ∈ K, q ∉ K0 → t * q ∈ commutatorSet G) :
    ∀ g ∈ Subgroup.centralizer ({t} : Set G), g ∈ commutatorSet G := by
  intro g hg
  have ht3 : t ^ 3 = 1 := by rw [← ht]; exact pow_orderOf_eq_one t
  obtain ⟨k, q, hq, rfl⟩ := hdec g hg
  by_cases hq0 : q ∈ K0
  · refine pow_mul_mem_commutatorSet K0 t α 3 1 Nat.prime_three ht ?_ (by norm_num)
      (fun x hx => htK x (hK0 hx)) (fun x hx => hαK x (hK0 hx)) hOre k q hq0
    rw [hα, show (1 + 1 : ℕ) = 2 by rfl]
    exact (inv_eq_of_mul_eq_one_right (show t * t ^ 2 = 1 by
      rw [← pow_succ']; exact ht3))
  · exact pow_mul_mem_of_two ht3 hα (hαK q hq) (hout0 q hq hq0)
      (hout1 q hq hq0) k

end CFSG.LeanEval.Ore.P3A
