module

public import LeanEval.DirichletWeyl.WeylBoundDraft.POS.Equiv.HeckeAdjoint.Weil.Kappa

set_option maxSynthPendingDepth 3

/-!
# Phase leaf L5: good Euclid words (BLUEPRINT-POS-PHASE §4, L5)

`GoodChain N w`: `w = T^{k₀} S T^{k₁} S ⋯ S T^{kₙ}` whose every `S`-suffix has lower-left entry
prime to `2N`.

**Result of the numerics.**  For `N` a power of two (`2N = 2^j`, "coprime to `2N`" = odd) a
good chain exists for every
`g` with `c` odd (`exists_goodChain_pow_two`, proved below, using the odd Euclid algorithm).  For
`N` with an odd prime factor
(already `N = 3`, `2N = 6`, e.g. `c = 5`, `a ≡ 2 (5)`) **no good chain exists**: a breadth-first
search over all
chains `c_{j+1} = k_j c_j - c_{j-1}` with every `c_j` a unit mod `2N` (no restriction on
`|c_{j+1}|/|c_j|`, `|c_j| ≤ 10⁴`)
does not reach `|c_j| = 1`, for 94 of 169 classes with `c ≤ 30`, `N = 3` (`N = 5, 15, 105`
likewise), while with the modulus `N`
alone (odd chains dropped) or `2` alone every class works.  So mitigation (i) of the blueprint
fails; see the task note.
-/

@[expose] public section

noncomputable section
namespace DirichletWeylBound.POS.Equiv
open scoped MatrixGroups

namespace Weil

lemma wordMat_append (u v : List Letter) : wordMat (u ++ v) = wordMat u * wordMat v := by
  induction u with
  | nil => simp [wordMat]
  | cons l u ih => simp [wordMat, ih, mul_assoc]

lemma wordMat_replicate_tL (n : ℕ) : wordMat (List.replicate n .tL) = ModularGroup.T ^ n := by
  induction n with
  | zero => simp [wordMat]
  | succ n ih => simp [List.replicate_succ, wordMat, Letter.mat, ih, pow_succ']

lemma wordMat_replicate_tiL (n : ℕ) : wordMat (List.replicate n .tiL) =
    ModularGroup.T ^ (-(n : ℤ)) := by
  induction n with
  | zero => simp [wordMat]
  | succ n ih =>
    simp only [List.replicate_succ, wordMat, Letter.mat, ih]
    rw [← zpow_neg_one, ← zpow_add]; congr 1; push_cast; ring

lemma wordMat_tpow (k : ℤ) : wordMat (tpow k) = ModularGroup.T ^ k := by
  unfold tpow
  split_ifs with h
  · rw [wordMat_replicate_tL, ← zpow_natCast, Int.toNat_of_nonneg h]
  · rw [wordMat_replicate_tiL, Int.toNat_of_nonneg (by omega)]; simp

/-- `T^k S h` has lower-left entry `h₀₀` and upper-left entry `k h₀₀ - h₁₀`. -/
lemma TS_entries (k : ℤ) (h : SL(2, ℤ)) :
    ((ModularGroup.T ^ k * ModularGroup.S * h : SL(2, ℤ)) 1 0 = h 0 0) ∧
    ((ModularGroup.T ^ k * ModularGroup.S * h : SL(2, ℤ)) 0 0 = k * h 0 0 - h 1 0) := by
  simp [Matrix.SpecialLinearGroup.coe_mul, ModularGroup.coe_T_zpow,
    ModularGroup.coe_S, Matrix.mul_apply, Fin.sum_univ_two]
  ring

/-- Good chains: all `S`-suffixes have lower-left entry prime to `2N`. -/
inductive GoodChain (N : ℕ) : List Letter → Prop
  | last (k m : ℤ) : GoodChain N (tpow k ++ .sL :: tpow m)
  | cons (k : ℤ) (w₁ : List Letter) : GoodChain N w₁ →
      ((wordMat (tpow k ++ .sL :: w₁)) 1 0).natAbs.Coprime (2 * N) →
      GoodChain N (tpow k ++ .sL :: w₁)

lemma lowerLeft_last (k m : ℤ) : (wordMat (tpow k ++ .sL :: tpow m)) 1 0 = 1 := by
  have : wordMat (tpow k ++ .sL :: tpow m) = ModularGroup.T ^ k * ModularGroup.S *
      ModularGroup.T ^ m := by
    rw [wordMat_append]; simp [wordMat, Letter.mat, wordMat_tpow, mul_assoc]
  rw [this, (TS_entries k _).1]
  simp [ModularGroup.coe_T_zpow]

lemma GoodChain.coprime {N : ℕ} {w : List Letter} (h : GoodChain N w) :
    ((wordMat w) 1 0).natAbs.Coprime (2 * N) := by
  cases h with
  | last k m => rw [lowerLeft_last]; simp
  | cons k w₁ _ hc => exact hc

/-- Matrices with lower-left entry `1` are `T^a S T^d`. -/
lemma exists_last (g : SL(2, ℤ)) (hc : g 1 0 = 1) :
    ∃ k m : ℤ, wordMat (tpow k ++ .sL :: tpow m) = g := by
  refine ⟨g 0 0, g 1 1, ?_⟩
  have hd := g.det_coe
  rw [Matrix.det_fin_two, hc] at hd
  have : wordMat (tpow (g 0 0) ++ .sL :: tpow (g 1 1)) =
      ModularGroup.T ^ (g 0 0) * ModularGroup.S * ModularGroup.T ^ (g 1 1) := by
    rw [wordMat_append]; simp [wordMat, Letter.mat, wordMat_tpow, mul_assoc]
  rw [this]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.SpecialLinearGroup.coe_mul, ModularGroup.coe_T_zpow,
      ModularGroup.coe_S, Matrix.mul_apply, Fin.sum_univ_two, hc]; linarith

/-- One Euclid step: `g = T^k S g₁` with `g₁ 0 0 = c`, `g₁ 1 0 = k c - a`. -/
lemma exists_step (g : SL(2, ℤ)) (k : ℤ) :
    ∃ g₁ : SL(2, ℤ), g = ModularGroup.T ^ k * ModularGroup.S * g₁ ∧ g₁ 0 0 = g 1 0 ∧
      g₁ 1 0 = k * g 1 0 - g 0 0 := by
  refine ⟨ModularGroup.S⁻¹ * ModularGroup.T ^ (-k) * g, ?_, ?_⟩
  · group
  · set g₁ := ModularGroup.S⁻¹ * ModularGroup.T ^ (-k) * g with hg₁
    have hg : g = ModularGroup.T ^ k * ModularGroup.S * g₁ := by rw [hg₁]; group
    have h := TS_entries k g₁
    rw [← hg] at h
    refine ⟨h.1.symm, ?_⟩
    rw [h.1]; linarith [h.2]

/-- Odd representative of `-a` modulo `c`, smaller than `|c|`. -/
lemma exists_odd_rep (a c : ℤ) (hc : Odd c) (hc1 : 1 < |c|) (hcop : IsCoprime a c) :
    ∃ k : ℤ, Odd (k * c - a) ∧ 0 < |k * c - a| ∧ |k * c - a| < |c| := by
  set m := |c| with hm
  have hm0 : 0 < m := by omega
  obtain ⟨e, he, hec⟩ : ∃ e : ℤ, (e = 1 ∨ e = -1) ∧ c = e * m := by
    rcases abs_cases c with ⟨h, _⟩ | ⟨h, _⟩
    · exact ⟨1, Or.inl rfl, by rw [hm, h]; ring⟩
    · exact ⟨-1, Or.inr rfl, by rw [hm, h]; ring⟩
  have hmodd : Odd m := by
    rcases abs_cases c with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [hm, h]
    · exact hc
    · exact hc.neg
  set r := (-a) % m with hr
  set q := (-a) / m with hq
  have hdiv : -a = r + m * q := by rw [hr, hq]; exact (Int.emod_add_mul_ediv _ _).symm.trans (by
                                     ring)
  have hr0 : 0 ≤ r := Int.emod_nonneg _ (by omega)
  have hrlt : r < m := Int.emod_lt_of_pos _ hm0
  have hrne : r ≠ 0 := by
    intro h0
    have hda : m ∣ a := ⟨-q, by linarith⟩
    have hdc : m ∣ c := (abs_dvd c c).2 dvd_rfl
    have hu := hcop.isUnit_of_dvd' hda hdc
    rw [Int.isUnit_iff] at hu
    omega
  by_cases hro : Odd r
  · have hk : (-e * q) * c - a = r := by
      rcases he with rfl | rfl <;> rw [hec] <;> linear_combination hdiv
    refine ⟨-e * q, ?_, ?_, ?_⟩ <;> rw [hk]
    · exact hro
    · rw [abs_of_nonneg hr0]; omega
    · rw [abs_of_nonneg hr0]; omega
  · have hk : (-e * (q + 1)) * c - a = r - m := by
      rcases he with rfl | rfl <;> rw [hec] <;> linear_combination hdiv
    have hre : Even r := Int.not_odd_iff_even.1 hro
    refine ⟨-e * (q + 1), ?_, ?_, ?_⟩ <;> rw [hk]
    · exact hre.sub_odd hmodd
    · rw [abs_of_neg (by omega)]; omega
    · rw [abs_of_neg (by omega)]; omega

/-- For `N = 2^j` (so that "prime to `2N`" means odd): good chains exist (odd Euclid algorithm). -/
theorem exists_goodChain_pow_two {N : ℕ} [NeZero N] (hN : ∀ p : ℕ, p.Prime → p ∣ N → p = 2)
    (g : SL(2, ℤ)) (hc : (g 1 0).natAbs.Coprime (2 * N)) :
    ∃ w, wordMat w = g ∧ GoodChain N w := by
  have hodd : ∀ x : ℤ, Odd x → x.natAbs.Coprime (2 * N) := by
    intro x hx
    apply Nat.coprime_of_dvd
    intro p hp hpx hp2
    have h2 : p = 2 := by
      rcases (Nat.Prime.dvd_mul hp).1 hp2 with h | h
      · exact (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1 h
      · exact hN p hp h
    subst h2
    have : (2 : ℤ) ∣ x := by omega
    exact (Int.not_even_iff_odd.2 hx) (even_iff_two_dvd.2 this)
  have hodd' : ∀ x : ℤ, x.natAbs.Coprime (2 * N) → Odd x := by
    intro x hx
    by_contra hne
    have h2 : (2 : ℤ) ∣ x := even_iff_two_dvd.1 (Int.not_odd_iff_even.1 hne)
    have h3 : 2 ∣ x.natAbs := by omega
    have := Nat.Coprime.coprime_dvd_left h3 hx
    have := Nat.Coprime.coprime_dvd_right (dvd_mul_right 2 N) this
    simp at this
  suffices H : ∀ n : ℕ, ∀ g : SL(2, ℤ), (g 1 0).natAbs = n → Odd (g 1 0) →
      ∃ w, wordMat w = g ∧ GoodChain N w from H _ g rfl (hodd' _ hc)
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro g hn hco
    have hdet := g.det_coe
    rw [Matrix.det_fin_two] at hdet
    have hcop : IsCoprime (g 0 0) (g 1 0) := ⟨g 1 1, -(g 0 1), by linarith⟩
    by_cases h1 : g 1 0 = 1
    · obtain ⟨k, m, hkm⟩ := exists_last g h1
      exact ⟨_, hkm, GoodChain.last k m⟩
    by_cases hm1 : g 1 0 = -1
    · obtain ⟨g₁, hg, h00, h10⟩ := exists_step g (-(g 0 0) - 1)
      have hl : g₁ 1 0 = 1 := by rw [h10, hm1]; ring
      obtain ⟨k, m, hkm⟩ := exists_last g₁ hl
      refine ⟨tpow (-(g 0 0) - 1) ++ .sL :: (tpow k ++ .sL :: tpow m), ?_, GoodChain.cons _ _
        (GoodChain.last k m) ?_⟩
      · rw [wordMat_append]
        simp only [wordMat, Letter.mat, wordMat_tpow, hkm]
        rw [← mul_assoc _ ModularGroup.S, ← hg]
      · have : (wordMat (tpow (-(g 0 0) - 1) ++ .sL :: (tpow k ++ .sL :: tpow m))) = g := by
          rw [wordMat_append]
          simp only [wordMat, Letter.mat, wordMat_tpow, hkm]
          rw [← mul_assoc _ ModularGroup.S, ← hg]
        rw [this]; exact hodd _ hco
    · have hc1 : 1 < |g 1 0| := by
        have : g 1 0 ≠ 0 := by rintro h0; rw [h0] at hco; simp at hco
        rw [lt_abs]; omega
      obtain ⟨k, hko, hpos, hlt⟩ := exists_odd_rep (g 0 0) (g 1 0) hco hc1 hcop
      obtain ⟨g₁, hg, h00, h10⟩ := exists_step g k
      have hn1 : (g₁ 1 0).natAbs < n := by
        rw [h10, ← hn]
        have e1 := Int.abs_eq_natAbs (g 1 0)
        have e2 := Int.abs_eq_natAbs (k * g 1 0 - g 0 0)
        omega
      obtain ⟨w₁, hw₁, hgc⟩ := ih _ hn1 g₁ rfl (by rw [h10]; exact hko)
      have hw : wordMat (tpow k ++ .sL :: w₁) = g := by
        rw [wordMat_append]
        simp only [wordMat, Letter.mat, wordMat_tpow, hw₁]
        rw [← mul_assoc _ ModularGroup.S, ← hg]
      exact ⟨_, hw, GoodChain.cons _ _ hgc (by rw [hw]; exact hodd _ hco)⟩

end Weil
end DirichletWeylBound.POS.Equiv
