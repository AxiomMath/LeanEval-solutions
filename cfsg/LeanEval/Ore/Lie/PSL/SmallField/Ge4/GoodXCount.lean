module

public import LeanEval.Ore.Lie.PSL.SmallField.Ge4.GoodXExact
public import Mathlib.RingTheory.UniqueFactorizationDomain.Multiplicative
public import Mathlib.RingTheory.UniqueFactorizationDomain.Multiplicity
public import Mathlib.Data.Fintype.Card
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Module

/-!
Counting vectors with exact annihilator `f`: a nonzero functional takes any value on at most a
`1/(|K|-1)` proportion of them.
-/

public section

namespace CFSG.LeanEval.Ore

open Polynomial Classical

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

theorem isExact_pow_succ_iff (T : Module.End K V) {p : K[X]} (hp : Prime p) (j : ℕ) (x : V) :
    IsExact T (p ^ (j + 1)) x ↔ aeval T (p ^ (j + 1)) x = 0 ∧ aeval T (p ^ j) x ≠ 0 := by
  constructor
  · rintro ⟨h0, hd⟩
    refine ⟨h0, fun h => ?_⟩
    have := hd _ h
    rw [pow_dvd_pow_iff hp.ne_zero hp.not_unit] at this
    omega
  · rintro ⟨h0, h1⟩
    refine ⟨h0, fun h hh => ?_⟩
    by_cases h00 : h = 0
    · simp [h00]
    obtain ⟨k, h', hnd, rfl⟩ := WfDvdMonoid.max_power_factor' h00 hp.not_unit
    by_cases hk : j + 1 ≤ k
    · exact (pow_dvd_pow _ hk).trans (dvd_mul_right _ _)
    exfalso
    apply h1
    have hc : IsCoprime h' (p ^ (j + 1)) :=
      (hp.irreducible.coprime_iff_not_dvd.2 hnd).symm.pow_right
    obtain ⟨a, b, hab⟩ := hc
    have e : p ^ k = a * (p ^ k * h') + (b * p ^ k) * p ^ (j + 1) := by
      calc p ^ k = p ^ k * (a * h' + b * p ^ (j + 1)) := by rw [hab, mul_one]
        _ = _ := by ring
    have hk0 : aeval T (p ^ k) x = 0 := by
      rw [e, map_add, LinearMap.add_apply, aeval_mul_eq_zero_right T a hh, aeval_mul_eq_zero_right T (b * p ^ k) h0,
        add_zero]
    have : p ^ j = p ^ (j - k) * p ^ k := by rw [← pow_add]; congr 1; omega
    rw [this]
    exact aeval_mul_eq_zero_right T _ hk0


variable [Fintype V] [Fintype K]

/-- The finset of vectors with exact annihilator `f`. -/
noncomputable def Mset (T : Module.End K V) (f : K[X]) : Finset V :=
  Finset.univ.filter (IsExact T f)

theorem mem_Mset (T : Module.End K V) (f : K[X]) (x : V) : x ∈ Mset T f ↔ IsExact T f x := by
  simp [Mset]

theorem count_primePow (T : Module.End K V) {p : K[X]} (hp : Prime p) (j : ℕ)
    (ℓ : V →ₗ[K] K) (c : K) (hℓ : ∃ v, aeval T (p ^ (j + 1)) v = 0 ∧ ℓ v ≠ 0) :
    (Fintype.card K - 1) * ((Mset T (p ^ (j + 1))).filter (fun x => ℓ x = c)).card
      ≤ (Mset T (p ^ (j + 1))).card := by
  set W : Finset V := Finset.univ.filter (fun x => aeval T (p ^ (j + 1)) x = 0) with hW
  set W' : Finset V := Finset.univ.filter (fun x => aeval T (p ^ j) x = 0) with hW'
  have hM : Mset T (p ^ (j + 1)) = W \ W' := by
    ext x
    simp [mem_Mset, isExact_pow_succ_iff T hp, hW, hW']
  have hW'W : W' ⊆ W := by
    intro x hx
    simp only [hW, hW', Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    rw [pow_succ']
    exact aeval_mul_eq_zero_right T p hx
  obtain ⟨v, hv, hlv⟩ := hℓ
  set w0 : V := (ℓ v)⁻¹ • v with hw0def
  have hmemW : ∀ x, x ∈ W ↔ aeval T (p ^ (j + 1)) x = 0 := by simp [hW]
  have hw0 : w0 ∈ W := by
    rw [hmemW, hw0def, map_smul, hv, smul_zero]
  have hlw0 : ℓ w0 = 1 := by
    rw [hw0def, map_smul, smul_eq_mul, inv_mul_cancel₀ hlv]
  have hfib : ∀ a, (W.filter (fun x => ℓ x = a)).card = (W.filter (fun x => ℓ x = c)).card := by
    intro a
    refine Finset.card_bij' (fun x _ => x + (c - a) • w0) (fun x _ => x - (c - a) • w0) ?_ ?_ ?_ ?_
    · intro x hx
      simp only [Finset.mem_filter] at hx ⊢
      refine ⟨?_, ?_⟩
      · rw [hmemW, map_add, map_smul, (hmemW x).1 hx.1, (hmemW w0).1 hw0]; simp
      · rw [map_add, map_smul, hlw0, hx.2]; simp
    · intro x hx
      simp only [Finset.mem_filter] at hx ⊢
      refine ⟨?_, ?_⟩
      · rw [hmemW, map_sub, map_smul, (hmemW x).1 hx.1, (hmemW w0).1 hw0]; simp
      · rw [map_sub, map_smul, hlw0, hx.2]; simp
    · intro x _; simp
    · intro x _; simp
  have hcard : W.card = Fintype.card K * (W.filter (fun x => ℓ x = c)).card := by
    rw [Finset.card_eq_sum_card_fiberwise (f := ℓ) (t := Finset.univ)
      (fun x _ => Finset.mem_univ _)]
    simp [hfib]
  have hsub : (Mset T (p ^ (j + 1))).filter (fun x => ℓ x = c) ⊆ W.filter (fun x => ℓ x = c) := by
    intro x hx
    simp only [Finset.mem_filter, hM, Finset.mem_sdiff] at hx ⊢
    exact ⟨hx.1.1, hx.2⟩
  by_cases hne : (W \ W').Nonempty
  · obtain ⟨u, hu⟩ := hne
    rw [Finset.mem_sdiff] at hu
    have hinj : Fintype.card K * W'.card ≤ W.card := by
      have := Finset.card_le_card_of_injOn (s := (Finset.univ : Finset K) ×ˢ W') (t := W)
        (fun z : K × V => z.1 • u + z.2) ?_ ?_
      · simpa [Finset.card_product] using this
      · rintro ⟨a, w⟩ hz
        simp only [Finset.coe_product, Set.mem_prod, Finset.coe_univ, Set.mem_univ, true_and,
          Finset.mem_coe] at hz
        have h1 := (hmemW u).1 hu.1
        have h2 := (hmemW w).1 (hW'W hz)
        simp only [Finset.mem_coe]
        rw [hmemW, map_add, map_smul, h1, h2]; simp
      · rintro ⟨a, w⟩ hz ⟨b, w'⟩ hz' heq
        simp only [Finset.coe_product, Set.mem_prod, Finset.coe_univ, Set.mem_univ, true_and,
          Finset.mem_coe] at hz hz'
        simp only at heq
        have hab : a = b := by
          by_contra hne
          have e : (a - b) • u = w' - w := by linear_combination (norm := module) heq
          have h2 : aeval T (p ^ j) w = 0 := by simpa [hW'] using hz
          have h2' : aeval T (p ^ j) w' = 0 := by simpa [hW'] using hz'
          have h3 : aeval T (p ^ j) ((a - b) • u) = 0 := by
            rw [e, map_sub, h2, h2', sub_zero]
          rw [map_smul, smul_eq_zero] at h3
          rcases h3 with h3 | h3
          · exact hne (sub_eq_zero.1 h3)
          · exact hu.2 (by simpa [hW'] using h3)
        subst hab
        simp only [Prod.mk.injEq, true_and]
        simpa using heq
    have hF : W'.card ≤ (W.filter (fun x => ℓ x = c)).card := by
      by_contra hlt
      push Not at hlt
      have hq : 1 ≤ Fintype.card K := Fintype.card_pos
      nlinarith
    have hMc : (Mset T (p ^ (j + 1))).card = W.card - W'.card := by
      rw [hM, Finset.card_sdiff_of_subset hW'W]
    have hle := Finset.card_le_card hsub
    rw [hMc]
    obtain ⟨r, hr⟩ : ∃ r, Fintype.card K = r + 1 := ⟨Fintype.card K - 1, by have := Fintype.card_pos (α := K); omega⟩
    rw [hr] at hcard ⊢
    simp only [Nat.add_sub_cancel]
    have : r * (W.filter (fun x => ℓ x = c)).card + (W.filter (fun x => ℓ x = c)).card = W.card := by
      rw [hcard]; ring
    have : r * ((Mset T (p ^ (j + 1))).filter (fun x => ℓ x = c)).card ≤ r * (W.filter (fun x => ℓ x = c)).card := Nat.mul_le_mul_left _ hle
    omega
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    rw [hM, hne]
    simp

end CFSG.LeanEval.Ore
