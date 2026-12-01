module

public import LeanEval.AbsoluteProfiniteRigidity.NSExtra.MS.Forms.FamilySUBasic
public import CFSG.Timmesfeld.Orders.ClassicalLinear
public import CFSG.ClassicalGroups.Unitary.Finite

/-!
# Forms families: `PSU_n(q)`, `n ≥ 5`, is large (`LargeSimple`)

`BLUEPRINT-MSForms.md` §4 (`LargeSimple`).

Elementary arithmetic bounds (`suLarge_*`) on the order formula
`|SU_n(q)| = q^{n(n-1)/2} ∏_{i=2}^n (q^i - (-1)^i)` (Kleidman–Liebeck, ch. 2), and the
conclusion `statedSU_largeSimple`: for `n ≥ 5`, `PSU_n(q)` is simple with minimal index
`> n` and order `> q^{2n}`, as required by the scheme properness arguments (cf. Landazuri–Seitz
and Liebeck–Shalev for the minimal-degree bounds).
-/

@[expose] public section

namespace NikolovSegal.MS.Forms

open Matrix CFSG.Open NikolovSegal.KeyThm.T1.ClassNum

section arith

/-- Numerical inequality `q^(2+...+m) (2^m + 2) ≤ 2^(m+1) ∏_{i=2}^m (q^i - 1)` for `q ≥ 2`. -/
lemma suLarge_prod_ge (q : ℕ) (hq : 2 ≤ q) :
    ∀ m : ℕ, 1 ≤ m → q ^ (∑ i ∈ Finset.Icc 2 m, i) * (2 ^ m + 2) ≤
      2 ^ (m + 1) * ∏ i ∈ Finset.Icc 2 m, (q ^ i - 1) := by
  intro m hm
  induction m, hm using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    rw [Finset.sum_Icc_succ_top (by omega), Finset.prod_Icc_succ_top (by omega)]
    have hQ : 2 * 2 ^ m ≤ q ^ (m + 1) := by
      rw [← pow_succ']; exact Nat.pow_le_pow_left hq _
    have hT : 2 ≤ 2 ^ m := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) hm
    have e1 : (2:ℕ) ^ (m + 1) = 2 * 2 ^ m := by ring
    have e2 : (2:ℕ) ^ (m + 1 + 1) = 4 * 2 ^ m := by ring
    rw [pow_add, e2, e1]
    rw [e1] at ih
    generalize ∑ i ∈ Finset.Icc 2 m, i = S at *
    generalize ∏ i ∈ Finset.Icc 2 m, (q ^ i - 1) = P at *
    generalize 2 ^ m = T at *
    have h1 : q ^ (m + 1) * (2 * T + 2) ≤ 2 * (T + 2) * (q ^ (m + 1) - 1) := by
      obtain ⟨R, hR⟩ : ∃ R, q ^ (m + 1) = R + 1 := ⟨q ^ (m + 1) - 1, by omega⟩
      rw [hR]; simp only [Nat.add_sub_cancel]; rw [hR] at hQ; nlinarith
    calc q ^ S * q ^ (m + 1) * (2 * T + 2)
        = q ^ S * (q ^ (m + 1) * (2 * T + 2)) := by ring
      _ ≤ q ^ S * (2 * (T + 2) * (q ^ (m + 1) - 1)) := Nat.mul_le_mul_left _ h1
      _ = 2 * (q ^ S * (T + 2)) * (q ^ (m + 1) - 1) := by ring
      _ ≤ 2 * (2 * T * P) * (q ^ (m + 1) - 1) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ ih)
      _ = 4 * T * (P * (q ^ (m + 1) - 1)) := by ring

/-- Exponent identity `∑_{i<n} i + ∑_{i=2}^n i + 1 = n²`. -/
lemma suLarge_exp (n : ℕ) (hn : 1 ≤ n) :
    (∑ i ∈ Finset.range n, i) + (∑ i ∈ Finset.Icc 2 n, i) + 1 = n ^ 2 := by
  induction n, hn using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    rw [Finset.sum_range_succ, Finset.sum_Icc_succ_top (by omega)]
    nlinarith

/-- `q^i - 1 ≤ (q^i - (-1)^i).toNat`. -/
lemma suLarge_toNat (q i : ℕ) (hq : 1 ≤ q) : q ^ i - 1 ≤ (((q : ℕ) : ℤ) ^ i - (-1) ^ i).toNat := by
  have h1 : (1 : ℤ) ≤ (q : ℤ) ^ i := one_le_pow₀ (by exact_mod_cast hq)
  have h2 : ((-1 : ℤ)) ^ i ≤ 1 := by
    rcases neg_one_pow_eq_or ℤ i with h | h <;> rw [h] <;> norm_num
  have : (((q ^ i - 1 : ℕ)) : ℤ) ≤ ((q : ℤ) ^ i - (-1) ^ i) := by
    push_cast [Nat.cast_sub (Nat.one_le_pow _ _ hq)]; linarith
  have := Int.toNat_le_toNat this
  simpa using this

/-- Lower bound `q^(n²-1) ≤ 2 · q^(n(n-1)/2) ∏_{i=2}^n (q^i - (-1)^i)` for `q ≥ 2` (order of `SU_n(q)` up to the factor `2`). -/
lemma suLarge_A_ge (q n : ℕ) (hq : 2 ≤ q) (hn : 1 ≤ n) :
    q ^ (n ^ 2 - 1) ≤
      2 * (q ^ (n * (n - 1) / 2) * ∏ i ∈ Finset.Icc 2 n, (((q : ℕ) : ℤ) ^ i - (-1) ^ i).toNat) := by
  have h1 := suLarge_prod_ge q hq n hn
  have h2 : q ^ (∑ i ∈ Finset.Icc 2 n, i) ≤ 2 * ∏ i ∈ Finset.Icc 2 n, (q ^ i - 1) := by
    have : 2 ^ n * q ^ (∑ i ∈ Finset.Icc 2 n, i) ≤ 2 ^ n * (2 * ∏ i ∈ Finset.Icc 2 n, (q ^ i - 1)) := by
      calc 2 ^ n * q ^ (∑ i ∈ Finset.Icc 2 n, i) ≤ q ^ (∑ i ∈ Finset.Icc 2 n, i) * (2 ^ n + 2) := by
            nlinarith [Nat.zero_le (q ^ (∑ i ∈ Finset.Icc 2 n, i))]
        _ ≤ _ := h1
        _ = _ := by ring
    exact Nat.le_of_mul_le_mul_left this (by positivity)
  have h3 : ∏ i ∈ Finset.Icc 2 n, (q ^ i - 1) ≤
      ∏ i ∈ Finset.Icc 2 n, (((q : ℕ) : ℤ) ^ i - (-1) ^ i).toNat :=
    Finset.prod_le_prod' fun i _ => suLarge_toNat q i (by omega)
  have h4 := suLarge_exp n hn
  rw [← Finset.sum_range_id] at *
  have : n ^ 2 - 1 = (∑ i ∈ Finset.range n, i) + (∑ i ∈ Finset.Icc 2 n, i) := by omega
  rw [Finset.sum_range_id] at this
  rw [this, pow_add, Finset.sum_range_id]
  calc q ^ (n * (n - 1) / 2) * q ^ (∑ i ∈ Finset.Icc 2 n, i)
      ≤ q ^ (n * (n - 1) / 2) * (2 * ∏ i ∈ Finset.Icc 2 n, (q ^ i - 1)) := Nat.mul_le_mul_left _ h2
    _ ≤ q ^ (n * (n - 1) / 2) * (2 * ∏ i ∈ Finset.Icc 2 n, (((q : ℕ) : ℤ) ^ i - (-1) ^ i).toNat) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h3)
    _ = _ := by ring

/-- `2n + 1 ≤ 2^(n-1)` for `n ≥ 5`. -/
lemma suLarge_two_mul_le (n : ℕ) (hn : 5 ≤ n) : 2 * n + 1 ≤ 2 ^ (n - 1) := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    simp only [Nat.add_sub_cancel] at ih ⊢
    rw [pow_succ]; omega

/-- `n ≤ 2^(n-2)` for `n ≥ 4`. -/
lemma suLarge_le_two_pow (n : ℕ) (hn : 4 ≤ n) : n ≤ 2 ^ (n - 2) := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
    simp only [Nat.add_sub_cancel, show k + 2 + 1 - 2 = k + 1 by omega] at ih ⊢
    rw [pow_succ]; omega

/-- If `N = A / g` with `g ≤ n`, `n ≥ 5`, `q^(n²-1) ≤ 2A`, then `q^(4n) < N` and `n! < N`. -/
lemma suLarge_N_gt (q n g N A : ℕ) (hq : 2 ≤ q) (hn : 5 ≤ n) (hg : 0 < g) (hgn : g ≤ n)
    (hN : N = A / g) (hA : q ^ (n ^ 2 - 1) ≤ 2 * A) : q ^ (4 * n) < N ∧ n.factorial < N := by
  have hlt : A < (N + 1) * g := by
    have := Nat.div_add_mod A g
    have := Nat.mod_lt A hg
    rw [hN]; nlinarith
  have hkey : q ^ (n ^ 2 - 1) < 2 * n * (N + 1) := by
    calc q ^ (n ^ 2 - 1) ≤ 2 * A := hA
      _ < 2 * ((N + 1) * g) := by omega
      _ ≤ 2 * ((N + 1) * n) := by gcongr
      _ = 2 * n * (N + 1) := by ring
  have hn2 : 5 * n ≤ n ^ 2 := by nlinarith
  constructor
  · by_contra hc
    push Not at hc
    have hY : 2 * n + 1 ≤ q ^ (4 * n) := by
      calc 2 * n + 1 ≤ 2 ^ (n - 1) := suLarge_two_mul_le n hn
        _ ≤ 2 ^ (4 * n) := Nat.pow_le_pow_right (by norm_num) (by omega)
        _ ≤ q ^ (4 * n) := Nat.pow_le_pow_left hq _
    have h1 : 2 * n * (N + 1) ≤ 2 ^ (n - 1) * q ^ (4 * n) := by
      have : 2 * n * (N + 1) ≤ (2 * n + 1) * q ^ (4 * n) := by nlinarith
      exact this.trans (Nat.mul_le_mul_right _ (suLarge_two_mul_le n hn))
    have h2 : 2 ^ (n - 1) * q ^ (4 * n) ≤ q ^ (n ^ 2 - 1) := by
      have : n ^ 2 - 1 = (n - 1) + 4 * n + (n ^ 2 - 5 * n) := by omega
      rw [this, pow_add, pow_add]
      have : 2 ^ (n - 1) ≤ q ^ (n - 1) := Nat.pow_le_pow_left hq _
      have h3 : 1 ≤ q ^ (n ^ 2 - 5 * n) := Nat.one_le_pow _ _ (by omega)
      calc 2 ^ (n - 1) * q ^ (4 * n) ≤ q ^ (n - 1) * q ^ (4 * n) * 1 := by
            rw [mul_one]; exact Nat.mul_le_mul_right _ this
        _ ≤ _ := Nat.mul_le_mul_left _ h3
    omega
  · by_contra hc
    push Not at hc
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 5 := ⟨n - 5, by omega⟩
    have hf : (m + 5).factorial ≤ (m + 5) ^ (m + 5) := Nat.factorial_le_pow _
    have h0 : 1 ≤ (m + 5) ^ (m + 5) := Nat.one_le_pow _ _ (by omega)
    have h1 : 2 * (m + 5) * (N + 1) ≤ 4 * (m + 5) ^ (m + 5 + 1) := by
      rw [pow_succ]; nlinarith
    have h2 : (m + 5) ^ (m + 5 + 1) ≤ 2 ^ ((m + 3) * (m + 6)) := by
      calc (m + 5) ^ (m + 5 + 1) ≤ (2 ^ (m + 3)) ^ (m + 5 + 1) :=
            Nat.pow_le_pow_left (by simpa using suLarge_le_two_pow (m + 5) (by omega)) _
        _ = _ := by rw [← pow_mul]
    have h3 : 4 * 2 ^ ((m + 3) * (m + 6)) ≤ q ^ ((m + 5) ^ 2 - 1) := by
      calc 4 * 2 ^ ((m + 3) * (m + 6)) = 2 ^ ((m + 3) * (m + 6) + 2) := by ring
        _ ≤ 2 ^ ((m + 5) ^ 2 - 1) := Nat.pow_le_pow_right (by norm_num) (by
            have : (m + 5) ^ 2 = m ^ 2 + 10 * m + 25 := by ring
            have : (m + 3) * (m + 6) = m ^ 2 + 9 * m + 18 := by ring
            omega)
        _ ≤ _ := Nat.pow_le_pow_left hq _
    nlinarith

end arith

section main

variable (n p f : ℕ) (K : Type) [Field K] [Fact p.Prime] [CharP K p]

/-- A simple group with no proper subgroup of index `≤ k` once `|S| > k!`. -/
lemma suLarge_minIndex {S : Type*} [Group S] [Finite S] [IsSimpleGroup S] (k : ℕ)
    (hk : k.factorial < Nat.card S) (H : Subgroup S) (hH : H ≠ ⊤) : k < H.index := by
  by_contra hc
  push Not at hc
  have hnc : H.normalCore ≠ ⊤ := by
    intro h
    exact hH (top_le_iff.1 (h ▸ H.normalCore_le))
  have hbot : H.normalCore = ⊥ :=
    (IsSimpleGroup.eq_bot_or_eq_top_of_normal _).resolve_right hnc
  rw [Subgroup.normalCore_eq_ker] at hbot
  have hinj : Function.Injective (MulAction.toPermHom S (S ⧸ H)) :=
    (MonoidHom.ker_eq_bot_iff _).1 hbot
  have := Nat.card_le_card_of_injective _ hinj
  rw [Nat.card_perm, ← Subgroup.index_eq_card] at this
  have := Nat.factorial_le hc
  omega

end main

variable (n p f : ℕ) (K : Type) [Field K] [Fact p.Prime] [CharP K p]

/-- `PSU_n(q)`, `n ≥ 5`: proper subgroups have index `> n`, and `|S| > |K|^(2n) = q^(4n)`. -/
theorem statedSU_largeSimple [Fintype K] (hK : Fintype.card K = (p ^ f) ^ 2) (hf : 1 ≤ f)
    (hn : 5 ≤ n) (hsimple : IsSimpleGroup (StatedProj (StatedSU n (p ^ f) K))) :
    LargeSimple (StatedSU n (p ^ f) K) := by
  classical
  have hp : p.Prime := Fact.out
  have hKn : Nat.card K = (p ^ f) ^ 2 := by rw [Nat.card_eq_fintype_card, hK]
  have hq : 2 ≤ p ^ f := by
    have := Nat.one_lt_pow (by omega : f ≠ 0) hp.one_lt
    omega
  have hcard := CFSG.Timmesfeld.ClassicalOrders.card_statedProj_statedSU hp hf hKn (by omega : 2 ≤ n)
  have hg : 0 < Nat.gcd n (p ^ f + 1) := Nat.gcd_pos_of_pos_left _ (by omega)
  have hgn : Nat.gcd n (p ^ f + 1) ≤ n := Nat.gcd_le_left _ (by omega)
  obtain ⟨h1, h2⟩ := suLarge_N_gt (p ^ f) n _ _ _ hq hn hg hgn hcard (by
    have := suLarge_A_ge (p ^ f) n hq (by omega)
    exact this)
  have hperf : Group.IsPerfect (StatedProj (StatedSU n (p ^ f) K)) := by
    haveI : Group.IsPerfect (StatedSU n (p ^ f) K) :=
      CFSG.ClassicalGroups.Unitary.isPerfect_statedSU hKn (by omega) (by simp; omega)
    exact Group.IsPerfect.ofSurjective (f := QuotientGroup.mk' _) (QuotientGroup.mk'_surjective _)
  haveI := hsimple
  refine ⟨hsimple, ?_, ?_, ?_⟩
  · intro hc
    have h1 : commutator (StatedProj (StatedSU n (p ^ f) K)) = ⊥ :=
      (commutator_eq_bot_iff_center_eq_top _).2
        (Subgroup.eq_top_iff' _ |>.2 fun g => Subgroup.mem_center_iff.2 fun h => hc.is_comm.comm h g)
    have h2 := hperf.commutator_eq_top
    rw [h1] at h2
    exact absurd h2 bot_ne_top
  · intro H hH
    simpa using suLarge_minIndex n (by simpa using h2) H hH
  · simpa [hK, ← pow_mul, mul_comm, mul_left_comm] using
      (show (p ^ f) ^ (4 * n) < _ from h1)

end NikolovSegal.MS.Forms
