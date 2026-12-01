module

public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.GroupTheory.SpecificGroups.Cyclic
public import Mathlib.GroupTheory.Index
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Ring

/-!
# Trace / norm surjectivity onto the σ-fixed field for `q ≥ 2` (copies of `SU3.trace_surj`, `SU3.norm_surj`
with `3 ≤ q` weakened to `2 ≤ q`)
-/

public section

namespace CFSG.LeanEval.Ore.SUn.CellOdd

open Polynomial

variable {K : Type} [Field K] [Finite K]

theorem ncard_eval_zero_le2 (p : K[X]) (hp : p ≠ 0) :
    {x : K | p.eval x = 0}.ncard ≤ p.natDegree := by
  classical
  have : {x : K | p.eval x = 0} = ↑p.roots.toFinset := by
    ext x; simp [hp]
  rw [this, Set.ncard_coe_finset]
  exact (Multiset.toFinset_card_le _).trans (card_roots' p)

section Counting

variable {q : ℕ} (σ : K →+* K) (hσ : ∀ x, σ x = x ^ q) (hσσ : ∀ x, σ (σ x) = x)
  (hK : Nat.card K = q ^ 2) (hq : 2 ≤ q)

include hσ hq in
theorem fix_ncard_le2 : {x : K | σ x = x}.ncard ≤ q := by
  have hdeg : ((X : K[X]) ^ q - X).natDegree = q := by
    rw [natDegree_sub_eq_left_of_natDegree_lt] <;> simp; omega
  have hne : ((X : K[X]) ^ q - X) ≠ 0 := by
    intro h; rw [h] at hdeg; simp at hdeg; omega
  have : {x : K | σ x = x} = {x : K | ((X : K[X]) ^ q - X).eval x = 0} := by
    ext x; simp [hσ, sub_eq_zero]
  rw [this]
  exact (ncard_eval_zero_le2 _ hne).trans hdeg.le

/-- the trace2 map -/
@[expose] def trace2 : K →+ K := AddMonoidHom.id K + (σ : K →+* K).toAddMonoidHom

theorem trace_apply2 (x : K) : trace2 σ x = x + σ x := rfl

include hσ hq in
theorem ker_trace_ncard_le2 : ((trace2 σ).ker : Set K).ncard ≤ q := by
  have hdeg : ((X : K[X]) ^ q + X).natDegree = q := by
    rw [natDegree_add_eq_left_of_natDegree_lt] <;> simp; omega
  have hne : ((X : K[X]) ^ q + X) ≠ 0 := by
    intro h; rw [h] at hdeg; simp at hdeg; omega
  have : ((trace2 σ).ker : Set K) ⊆ {x : K | ((X : K[X]) ^ q + X).eval x = 0} := by
    intro x hx
    have : x + σ x = 0 := hx
    simp [hσ] at this ⊢
    linear_combination this
  exact (Set.ncard_le_ncard this).trans ((ncard_eval_zero_le2 _ hne).trans hdeg.le)

include hσ hK hq in
theorem card_range_trace2 : q ≤ Nat.card (trace2 σ).range := by
  have h1 := AddSubgroup.card_mul_index (trace2 σ).ker
  rw [AddSubgroup.index_ker, hK] at h1
  have h2 : Nat.card (trace2 σ).ker ≤ q := by
    have := ker_trace_ncard_le2 σ hσ hq
    rwa [← Nat.card_coe_set_eq] at this
  have h3 : q * q ≤ q * Nat.card (trace2 σ).range := by
    calc q * q = q ^ 2 := by ring
      _ = _ := h1.symm
      _ ≤ _ := Nat.mul_le_mul_right _ h2
  exact Nat.le_of_mul_le_mul_left h3 (by omega)

include hσ hσσ hK hq in
theorem trace_surj2 : ∀ s : K, σ s = s → ∃ b, b + σ b = s := by
  intro s hs
  by_contra hcon
  push Not at hcon
  have hrange : q ≤ ((trace2 σ).range : Set K).ncard := by
    rw [← Nat.card_coe_set_eq]; exact card_range_trace2 σ hσ hK hq
  have hsub : insert s ((trace2 σ).range : Set K) ⊆ {x : K | σ x = x} := by
    intro x hx
    rcases hx with rfl | ⟨y, rfl⟩
    · exact hs
    · show σ (trace2 σ y) = trace2 σ y
      simp [trace_apply2, map_add, hσσ, add_comm]
  have hns : s ∉ ((trace2 σ).range : Set K) := by
    rintro ⟨y, hy⟩
    exact hcon y hy
  have h1 := Set.ncard_le_ncard hsub (Set.toFinite _)
  rw [Set.ncard_insert_of_notMem hns (Set.toFinite _)] at h1
  have := fix_ncard_le2 σ hσ hq
  omega

include hσ hK hq in
theorem norm_surj2 : ∀ s : K, σ s = s → ∃ a, a * σ a = s := by
  classical
  intro s hs
  by_cases h0 : s = 0
  · exact ⟨0, by simp [h0]⟩
  have hu : (Units.mk0 s h0) ^ (q - 1) = 1 := by
    apply Units.ext
    have : s ^ q = s := by rw [← hσ, hs]
    have hq1 : q = (q - 1) + 1 := by omega
    simp only [Units.val_pow_eq_pow_val, Units.val_mk0, Units.val_one]
    apply mul_left_cancel₀ h0
    rw [← pow_succ', ← hq1, this, mul_one]
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Kˣ)
  have hcard : Nat.card Kˣ = q ^ 2 - 1 := by rw [Nat.card_units, hK]
  have hord : orderOf g = q ^ 2 - 1 := by
    rw [← hcard]; exact orderOf_eq_card_of_forall_mem_zpowers hg
  obtain ⟨k, hk⟩ := (mem_powers_iff_mem_zpowers).2 (hg (Units.mk0 s h0))
  have hk' : g ^ k = Units.mk0 s h0 := hk
  have hfac : (q + 1) * (q - 1) = q ^ 2 - 1 := by
    obtain ⟨r, rfl⟩ : ∃ r, q = r + 1 := ⟨q - 1, by omega⟩
    have : (r + 1) ^ 2 = (r + 1 + 1) * (r + 1 - 1) + 1 := by
      simp only [Nat.add_sub_cancel]; ring
    omega
  have hdvd : (q + 1) * (q - 1) ∣ k * (q - 1) := by
    rw [hfac, ← hord, orderOf_dvd_iff_pow_eq_one, pow_mul, hk']
    exact hu
  have hdvd2 : (q + 1) ∣ k := by
    have hq1 : 0 < q - 1 := by omega
    exact Nat.dvd_of_mul_dvd_mul_right hq1 hdvd
  obtain ⟨m, rfl⟩ := hdvd2
  refine ⟨((g ^ m : Kˣ) : K), ?_⟩
  rw [hσ, ← pow_succ']
  have : ((g ^ m : Kˣ) : K) ^ (q + 1) = (((g ^ m) ^ (q + 1) : Kˣ) : K) := by simp
  rw [this, ← pow_mul, mul_comm, hk']
  simp


end Counting

end CFSG.LeanEval.Ore.SUn.CellOdd
