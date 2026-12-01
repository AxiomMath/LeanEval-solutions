module

public import Mathlib.GroupTheory.PGroup
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.GroupTheory.GroupAction.Defs
public import Mathlib.GroupTheory.Perm.Cycle.Type
public import Mathlib.Tactic.Group

/-!
# Orbit lemma

An `r`-element normalising a finite subgroup `S` with `|S| ≢ 1 (mod r)` centralises a
nontrivial element of `S`.
-/

public section

namespace CFSG.LeanEval.Ore.M.BigPair

/-- conjugation by `a` is a bijection `S → S` when it maps the finite `S` into itself -/
theorem mem_iff_conj_mem {G : Type*} [Group G] {a : G} {S : Subgroup G} [Finite S]
    (ha : ∀ s ∈ S, a * s * a⁻¹ ∈ S) (s : G) : s ∈ S ↔ a * s * a⁻¹ ∈ S := by
  refine ⟨ha s, fun hs => ?_⟩
  let f : S → S := fun t => ⟨a * t * a⁻¹, ha t t.2⟩
  have hinj : Function.Injective f := by
    intro t u h
    have := congrArg Subtype.val h
    simp only [f] at this
    exact Subtype.ext (by simpa using this)
  obtain ⟨t, ht⟩ := Finite.injective_iff_surjective.1 hinj ⟨a * s * a⁻¹, hs⟩
  have := congrArg Subtype.val ht
  simp only [f] at this
  have : (t : G) = s := by simpa using this
  rw [← this]; exact t.2

theorem exists_ne_one_commute {G : Type*} [Group G] {a : G} {S : Subgroup G} [Finite S]
    {r j : ℕ} [hr : Fact r.Prime] (ha : orderOf a = r ^ j)
    (hS : ∀ s ∈ S, a * s * a⁻¹ ∈ S) (hmod : ¬ Nat.card S ≡ 1 [MOD r]) :
    ∃ s ∈ S, s ≠ 1 ∧ a * s = s * a := by
  have hN : ∀ c ∈ Subgroup.zpowers a, ∀ s : G, s ∈ S ↔ c * s * c⁻¹ ∈ S := by
    intro c hc s
    obtain ⟨i, rfl⟩ := Subgroup.mem_zpowers_iff.1 hc
    have key : ∀ n : ℕ, ∀ s : G, s ∈ S ↔ a ^ n * s * (a ^ n)⁻¹ ∈ S := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        intro s
        rw [ih s, mem_iff_conj_mem hS (a ^ n * s * (a ^ n)⁻¹)]
        simp only [pow_succ', mul_inv_rev, mul_assoc]
    rcases Int.eq_nat_or_neg i with ⟨n, rfl | rfl⟩
    · simpa using key n s
    · rw [zpow_neg, zpow_natCast]
      have h := key n ((a ^ n)⁻¹ * s * (a ^ n)⁻¹⁻¹)
      rw [show a ^ n * ((a ^ n)⁻¹ * s * (a ^ n)⁻¹⁻¹) * (a ^ n)⁻¹ = s by group] at h
      exact h.symm
  let A := Subgroup.zpowers a
  letI : MulAction A S :=
    { smul := fun c t => ⟨c * t * (c : G)⁻¹, (hN c c.2 t).1 t.2⟩
      one_smul := fun t => Subtype.ext (by simp [HSMul.hSMul, SMul.smul])
      mul_smul := fun c d t => Subtype.ext (by
        simp only [HSMul.hSMul, SMul.smul, Subgroup.coe_mul, mul_inv_rev, mul_assoc]) }
  have hp : IsPGroup r A := IsPGroup.of_card (n := j) (by rw [Nat.card_zpowers, ha])
  have hm := hp.card_modEq_card_fixedPoints S
  by_contra hno
  push Not at hno
  have hfix : Nat.card (MulAction.fixedPoints A S) = 1 := by
    rw [Nat.card_eq_one_iff_unique]
    have key : ∀ x : MulAction.fixedPoints A S, (x : S) = 1 := by
      intro x
      by_contra hx
      have hfx : (⟨a, Subgroup.mem_zpowers a⟩ : A) • (x : S) = x := x.2 _
      have h1 := congrArg Subtype.val hfx
      have h2 : a * (x : G) * a⁻¹ = x := h1
      exact hno _ (x : S).2 (fun h => hx (Subtype.ext h)) (by
        calc a * (x : G) = a * x * a⁻¹ * a := by group
          _ = x * a := by rw [h2])
    refine ⟨⟨fun x y => Subtype.ext ((key x).trans (key y).symm)⟩, ⟨⟨1, fun c => ?_⟩⟩⟩
    exact Subtype.ext (by show (c : G) * 1 * (c : G)⁻¹ = 1; simp)
  rw [hfix] at hm
  exact hmod hm

end CFSG.LeanEval.Ore.M.BigPair
