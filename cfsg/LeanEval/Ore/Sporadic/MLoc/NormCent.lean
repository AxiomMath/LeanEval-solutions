module

public import Mathlib.GroupTheory.Commutator.Basic
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.Tactic.Group
public import CFSG.LocalAnalysis.ComponentClassification.OuterAutomorphisms

/-!
# An odd-order normaliser element of a finite group `K` acts as an inner automorphism, provided
`|Out K| ≤ 2`.
-/

public section

namespace CFSG.LeanEval.Ore.M

open CFSG.ComponentClassification.OuterAutomorphisms

/-- conjugation by `n` as an automorphism of a subgroup it normalises -/
@[expose] noncomputable def conjAut {G : Type*} [Group G] (K : Subgroup G) (n : G)
    (h : ∀ k, k ∈ K ↔ n * k * n⁻¹ ∈ K) : MulAut K where
  toFun k := ⟨n * k * n⁻¹, (h k).1 k.2⟩
  invFun k := ⟨n⁻¹ * k * n, (h _).2 (by simpa [mul_assoc] using k.2)⟩
  left_inv k := Subtype.ext (by simp [mul_assoc])
  right_inv k := Subtype.ext (by simp [mul_assoc])
  map_mul' a b := Subtype.ext (by simp [mul_assoc])

theorem conjAut_pow_apply {G : Type*} [Group G] (K : Subgroup G) (n : G)
    (h : ∀ k, k ∈ K ↔ n * k * n⁻¹ ∈ K) (m : ℕ) (k : K) :
    (((conjAut K n h) ^ m) k : G) = n ^ m * k * (n ^ m)⁻¹ := by
  induction m generalizing k with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, MulAut.mul_apply, ih]
    show n ^ m * (n * (k : G) * n⁻¹) * (n ^ m)⁻¹ = n ^ (m + 1) * k * (n ^ (m + 1))⁻¹
    rw [pow_succ]
    group

theorem exists_inner_conj {G : Type*} [Group G] (K : Subgroup G) [Finite K] (n : G)
    (h : ∀ k, k ∈ K ↔ n * k * n⁻¹ ∈ K) (hodd : Odd (orderOf n))
    (hOut : Nat.card (Outer K) ≤ 2) :
    ∃ k0 ∈ K, ∀ k ∈ K, n * k * n⁻¹ = k0 * k * k0⁻¹ := by
  set ψ := conjAut K n h with hψ
  have h1 : ψ ^ orderOf n = 1 := by
    ext k
    rw [conjAut_pow_apply, pow_orderOf_eq_one]
    simp
  have h2 : orderOf ψ ∣ orderOf n := orderOf_dvd_of_pow_eq_one h1
  have hfin : Finite (MulAut K) :=
    Finite.of_injective (fun f : MulAut K => (f : K → K)) DFunLike.coe_injective
  have hfinO : Finite (Outer K) := inferInstanceAs (Finite (MulAut K ⧸ inner K))
  set q : Outer K := QuotientGroup.mk ψ with hq
  have h3 : orderOf q ∣ orderOf ψ := orderOf_map_dvd (QuotientGroup.mk' (inner K)) ψ
  have h4 : orderOf q ∣ Nat.card (Outer K) := orderOf_dvd_natCard q
  have hpos : 0 < Nat.card (Outer K) := Nat.card_pos
  have hle : orderOf q ≤ 2 := (Nat.le_of_dvd hpos h4).trans hOut
  have hodd' : Odd (orderOf q) := Odd.of_dvd_nat hodd (h3.trans h2)
  have hq1 : orderOf q = 1 := by
    have hq0 : 0 < orderOf q := Nat.pos_of_dvd_of_pos h4 hpos
    rcases (by omega : orderOf q = 1 ∨ orderOf q = 2) with e | e
    · exact e
    · rw [e] at hodd'; exact absurd hodd' (by decide)
  have hq' : q = 1 := orderOf_eq_one_iff.1 hq1
  have hin : ψ ∈ inner K := (QuotientGroup.eq_one_iff ψ).1 hq'
  obtain ⟨k0, hk0⟩ := hin
  refine ⟨k0, k0.2, fun k hk => ?_⟩
  have := congrArg (fun f : MulAut K => ((f ⟨k, hk⟩ : K) : G)) hk0
  simpa [hψ, conjAut, MulAut.conj_apply] using this.symm

/-- an element of finite order normalising `H` (in one direction) normalises it in both -/
theorem mem_iff_conj_mem {G : Type*} [Group G] (H : Subgroup G) (n : G) (hn : 0 < orderOf n)
    (h : ∀ g ∈ H, n * g * n⁻¹ ∈ H) : ∀ g, g ∈ H ↔ n * g * n⁻¹ ∈ H := by
  have hj : ∀ j : ℕ, ∀ g ∈ H, n ^ j * g * (n ^ j)⁻¹ ∈ H := by
    intro j
    induction j with
    | zero => intro g hg; simpa using hg
    | succ j ih =>
      intro g hg
      have := ih _ (h g hg)
      have e : n ^ (j + 1) * g * (n ^ (j + 1))⁻¹ = n ^ j * (n * g * n⁻¹) * (n ^ j)⁻¹ := by
        rw [pow_succ]; group
      rw [e]; exact this
  intro g
  refine ⟨h g, fun hg => ?_⟩
  have e : g = n ^ (orderOf n - 1) * (n * g * n⁻¹) * (n ^ (orderOf n - 1))⁻¹ := by
    have : n ^ (orderOf n - 1) * n = 1 := by
      rw [← pow_succ, Nat.sub_add_cancel hn, pow_orderOf_eq_one]
    have h2 : (n ^ (orderOf n - 1))⁻¹ = n := by
      rw [inv_eq_iff_eq_inv]; exact (eq_inv_of_mul_eq_one_left this)
    rw [h2]
    generalize n ^ (orderOf n - 1) = m at this
    calc g = (m * n) * g * (n⁻¹ * n) := by rw [this]; simp
      _ = _ := by group
  rw [e]; exact hj _ _ hg

end CFSG.LeanEval.Ore.M
