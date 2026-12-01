module

public import Mathlib

/-!
# PSU_3: finite-field facts

Counting lemmas on `𝔽_{q²}` (`ncard_eval_zero_le`, `fix_ncard_le`), existence of `σ`, and the trace map `K → 𝔽_q` being surjective, with an element of zero trace and `≠ 0` (`exists_trace_zero_ne`).
-/

public section

namespace CFSG.LeanEval.Ore.SU3

open Polynomial

variable {K : Type} [Field K] [Finite K]

theorem ncard_eval_zero_le (p : K[X]) (hp : p ≠ 0) :
    {x : K | p.eval x = 0}.ncard ≤ p.natDegree := by
  classical
  have : {x : K | p.eval x = 0} = ↑p.roots.toFinset := by
    ext x; simp [hp]
  rw [this, Set.ncard_coe_finset]
  exact (Multiset.toFinset_card_le _).trans (card_roots' p)

/-- The `q`-Frobenius as a ring involution. -/
theorem exists_sigma {q : ℕ} (hK : Nat.card K = q ^ 2) :
    ∃ σ : K →+* K, (∀ x, σ x = x ^ q) ∧ ∀ x, σ (σ x) = x := by
  classical
  haveI := Fintype.ofFinite K
  obtain ⟨p, hpf⟩ := CharP.exists K
  haveI : CharP K p := hpf
  haveI : Fact p.Prime := ⟨CharP.char_is_prime K p⟩
  obtain ⟨n, hp, hn⟩ := FiniteField.card K p
  rw [Nat.card_eq_fintype_card] at hK
  have hdvd : q ∣ p ^ (n : ℕ) := ⟨q, by rw [← hn, hK]; ring⟩
  obtain ⟨j, -, hj⟩ := (Nat.dvd_prime_pow hp).1 hdvd
  refine ⟨iterateFrobenius K p j, fun x => ?_, fun x => ?_⟩
  · rw [iterateFrobenius_def, hj]
  · rw [iterateFrobenius_def, iterateFrobenius_def, ← pow_mul, ← hj, ← sq, ← hK]
    exact FiniteField.pow_card x

section Counting

variable {q : ℕ} (σ : K →+* K) (hσ : ∀ x, σ x = x ^ q) (hσσ : ∀ x, σ (σ x) = x)
  (hK : Nat.card K = q ^ 2) (hq : 3 ≤ q)

include hσ hq in
theorem fix_ncard_le : {x : K | σ x = x}.ncard ≤ q := by
  have hdeg : ((X : K[X]) ^ q - X).natDegree = q := by
    rw [natDegree_sub_eq_left_of_natDegree_lt] <;> simp; omega
  have hne : ((X : K[X]) ^ q - X) ≠ 0 := by
    intro h; rw [h] at hdeg; simp at hdeg; omega
  have : {x : K | σ x = x} = {x : K | ((X : K[X]) ^ q - X).eval x = 0} := by
    ext x; simp [hσ, sub_eq_zero]
  rw [this]
  exact (ncard_eval_zero_le _ hne).trans hdeg.le

/-- the trace map -/
@[expose] def trace : K →+ K := AddMonoidHom.id K + (σ : K →+* K).toAddMonoidHom

theorem trace_apply (x : K) : trace σ x = x + σ x := rfl

include hσ hq in
theorem ker_trace_ncard_le : ((trace σ).ker : Set K).ncard ≤ q := by
  have hdeg : ((X : K[X]) ^ q + X).natDegree = q := by
    rw [natDegree_add_eq_left_of_natDegree_lt] <;> simp; omega
  have hne : ((X : K[X]) ^ q + X) ≠ 0 := by
    intro h; rw [h] at hdeg; simp at hdeg; omega
  have : ((trace σ).ker : Set K) ⊆ {x : K | ((X : K[X]) ^ q + X).eval x = 0} := by
    intro x hx
    have : x + σ x = 0 := hx
    simp [hσ] at this ⊢
    linear_combination this
  exact (Set.ncard_le_ncard this).trans ((ncard_eval_zero_le _ hne).trans hdeg.le)

include hσ hK hq in
theorem card_range_trace : q ≤ Nat.card (trace σ).range := by
  have h1 := AddSubgroup.card_mul_index (trace σ).ker
  rw [AddSubgroup.index_ker, hK] at h1
  have h2 : Nat.card (trace σ).ker ≤ q := by
    have := ker_trace_ncard_le σ hσ hq
    rwa [← Nat.card_coe_set_eq] at this
  have h3 : q * q ≤ q * Nat.card (trace σ).range := by
    calc q * q = q ^ 2 := by ring
      _ = _ := h1.symm
      _ ≤ _ := Nat.mul_le_mul_right _ h2
  exact Nat.le_of_mul_le_mul_left h3 (by omega)

include hσ hσσ hK hq in
theorem trace_surj : ∀ s : K, σ s = s → ∃ b, b + σ b = s := by
  intro s hs
  by_contra hcon
  push Not at hcon
  have hrange : q ≤ ((trace σ).range : Set K).ncard := by
    rw [← Nat.card_coe_set_eq]; exact card_range_trace σ hσ hK hq
  have hsub : insert s ((trace σ).range : Set K) ⊆ {x : K | σ x = x} := by
    intro x hx
    rcases hx with rfl | ⟨y, rfl⟩
    · exact hs
    · show σ (trace σ y) = trace σ y
      simp [trace_apply, map_add, hσσ, add_comm]
  have hns : s ∉ ((trace σ).range : Set K) := by
    rintro ⟨y, hy⟩
    exact hcon y hy
  have h1 := Set.ncard_le_ncard hsub (Set.toFinite _)
  rw [Set.ncard_insert_of_notMem hns (Set.toFinite _)] at h1
  have := fix_ncard_le σ hσ hq
  omega

include hσ hσσ hK hq in
theorem exists_trace_zero_ne : ∃ k : K, k ≠ 0 ∧ k + σ k = 0 := by
  have hker : 1 < Nat.card (trace σ).ker := by
    have h1 := AddSubgroup.card_mul_index (trace σ).ker
    rw [AddSubgroup.index_ker, hK] at h1
    have hr : Nat.card (trace σ).range ≤ q := by
      have hsub : ((trace σ).range : Set K) ⊆ {x : K | σ x = x} := by
        rintro x ⟨y, rfl⟩
        show σ (trace σ y) = trace σ y
        simp [trace_apply, map_add, hσσ, add_comm]
      rw [show Nat.card (trace σ).range = ((trace σ).range : Set K).ncard from
        Nat.card_coe_set_eq _]
      exact (Set.ncard_le_ncard hsub (Set.toFinite _)).trans (fix_ncard_le σ hσ hq)
    by_contra hle
    have : Nat.card (trace σ).ker ≤ 1 := by omega
    have : Nat.card (trace σ).ker * Nat.card (trace σ).range ≤ 1 * q :=
      Nat.mul_le_mul this hr
    nlinarith
  haveI := Finite.one_lt_card_iff_nontrivial.1 hker
  obtain ⟨⟨k, hk⟩, hk0⟩ := exists_ne (0 : (trace σ).ker)
  refine ⟨k, fun h => hk0 (Subtype.ext h), ?_⟩
  exact hk

include hσ hK hq in
theorem norm_surj : ∀ s : K, σ s = s → ∃ a, a * σ a = s := by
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

include hσ hK hq in
theorem exists_regular : ∃ l : K, l ≠ 0 ∧ l * σ l ≠ 1 ∧ σ l ≠ l ^ 2 := by
  classical
  by_contra hcon
  push Not at hcon
  have hsub : {x : K | x ≠ 0} ⊆ {x : K | x ^ (q + 1) = 1} ∪ {x : K | x ^ (q - 2) = 1} := by
    intro x hx
    have hx0 : x ≠ 0 := hx
    by_cases h1 : x * σ x = 1
    · left; rw [hσ] at h1; show x ^ (q + 1) = 1; rw [pow_succ']; exact h1
    · right
      have h2 := hcon x hx0 h1
      rw [hσ] at h2
      show x ^ (q - 2) = 1
      have : x ^ (q - 2) * x ^ 2 = 1 * x ^ 2 := by
        rw [← pow_add, one_mul, show q - 2 + 2 = q by omega]; exact h2
      exact mul_right_cancel₀ (pow_ne_zero 2 hx0) this
  have c1 : {x : K | x ^ (q + 1) = 1}.ncard ≤ q + 1 := by
    have : {x : K | x ^ (q + 1) = 1} = ((nthRoots (q + 1) (1 : K)).toFinset : Set K) := by
      ext x; rw [Finset.mem_coe, Multiset.mem_toFinset, mem_nthRoots (by omega)]; rfl
    rw [this, Set.ncard_coe_finset]
    exact (Multiset.toFinset_card_le _).trans (card_nthRoots _ _)
  have c2 : {x : K | x ^ (q - 2) = 1}.ncard ≤ q - 2 := by
    have : {x : K | x ^ (q - 2) = 1} = ((nthRoots (q - 2) (1 : K)).toFinset : Set K) := by
      ext x; rw [Finset.mem_coe, Multiset.mem_toFinset, mem_nthRoots (by omega)]; rfl
    rw [this, Set.ncard_coe_finset]
    exact (Multiset.toFinset_card_le _).trans (card_nthRoots _ _)
  have c3 : {x : K | x ≠ 0}.ncard = q ^ 2 - 1 := by
    have : {x : K | x ≠ 0} = ({0} : Set K)ᶜ := by ext; simp
    rw [this, Set.ncard_compl, Set.ncard_singleton]
    rw [hK]
  have := (Set.ncard_le_ncard hsub (Set.toFinite _)).trans
    ((Set.ncard_union_le _ _).trans (add_le_add c1 c2))
  rw [c3] at this
  have h9 : 9 ≤ q ^ 2 := by nlinarith
  have : q ^ 2 ≤ 2 * q := by omega
  nlinarith

include hσ hK hq in
theorem poly_zero (α β γ : K) (h : ∀ a : K, α * (a * σ a) + β * σ a + γ * a = 0) :
    α = 0 ∧ β = 0 ∧ γ = 0 := by
  classical
  haveI := Fintype.ofFinite K
  set p : K[X] := C α * X ^ (q + 1) + C β * X ^ q + C γ * X with hp
  have hdeg : p.natDegree ≤ q + 1 := by
    rw [hp]; compute_degree <;> omega
  have hcard : Fintype.card K = q ^ 2 := by rw [← Nat.card_eq_fintype_card, hK]
  have hz : p = 0 := by
    refine eq_zero_of_natDegree_lt_card_of_eval_eq_zero p (f := id) Function.injective_id
      (fun a => ?_) (by rw [hcard]; nlinarith)
    simp only [hp, id, eval_add, eval_mul, eval_C, eval_pow, eval_X]
    have := h a
    rw [hσ] at this
    linear_combination this
  have c1 := congrArg (fun r : K[X] => r.coeff (q + 1)) hz
  have c2 := congrArg (fun r : K[X] => r.coeff q) hz
  have c3 := congrArg (fun r : K[X] => r.coeff 1) hz
  simp only [hp, coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_zero] at c1 c2 c3
  have n1 : q + 1 ≠ q := by omega
  have n2 : q + 1 ≠ 1 := by omega
  have n3 : q ≠ 1 := by omega
  have n4 : (1 : ℕ) ≠ q + 1 := by omega
  have n5 : (1 : ℕ) ≠ q := by omega
  have n6 : q ≠ 0 := by omega
  have n7 : q + 1 ≠ 0 := by omega
  simp [n1, n2, n3, n4, n5, n6, n7, n1.symm, n2.symm, n3.symm] at c1 c2 c3
  exact ⟨c1, c2, c3⟩

end Counting

end CFSG.LeanEval.Ore.SU3
