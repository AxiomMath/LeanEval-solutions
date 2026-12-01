module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Data.Nat.Log
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

set_option maxSynthPendingDepth 3

@[expose] public section

namespace DirichletWeylBound
namespace WeightedDyadic

/-- Finite Abel summation in terms of partial sums starting at `L`. -/
theorem sum_weighted_eq {L N : ℕ} (hLN : L ≤ N) (w : ℕ → ℝ) (z : ℕ → ℂ) :
    (∑ n ∈ Finset.Icc L N, (w n : ℂ) * z n) =
      (w N : ℂ) * (∑ n ∈ Finset.Icc L N, z n) +
      ∑ k ∈ Finset.Ico L N, ((w k - w (k+1) : ℝ) : ℂ) *
        (∑ n ∈ Finset.Icc L k, z n) := by
  induction N, hLN using Nat.le_induction with
  | base => simp
  | succ N hLN ih =>
    rw [Finset.sum_Icc_succ_top (by omega),
      Finset.sum_Icc_succ_top (by omega), Finset.sum_Ico_succ_top hLN, ih]
    push_cast
    ring

/-- Nonnegative decreasing weights preserve a uniform partial-sum bound,
with the first weight as the exact factor. -/
theorem norm_sum_weighted_le {L N : ℕ} (hLN : L ≤ N) (B : ℝ) (_hB : 0 ≤ B)
    (w : ℕ → ℝ) (z : ℕ → ℂ)
    (hw : ∀ n ∈ Finset.Icc L N, 0 ≤ w n)
    (hanti : AntitoneOn w (Set.Icc L N))
    (hz : ∀ K ∈ Finset.Icc L N, ‖∑ n ∈ Finset.Icc L K, z n‖ ≤ B) :
    ‖∑ n ∈ Finset.Icc L N, (w n : ℂ) * z n‖ ≤ B * w L := by
  have hN : N ∈ Finset.Icc L N := Finset.mem_Icc.mpr ⟨hLN,le_rfl⟩
  have hdiff (k : ℕ) (hk : k ∈ Finset.Ico L N) : 0 ≤ w k - w (k+1) := by
    obtain ⟨hkL,hkN⟩ := Finset.mem_Ico.mp hk
    exact sub_nonneg.mpr (hanti ⟨hkL,by omega⟩ ⟨by omega,by omega⟩ (by omega))
  have htel : (∑ k ∈ Finset.Ico L N, (w k - w (k+1))) = w L - w N := by
    have h := Finset.sum_Ico_sub w hLN
    rw [Finset.sum_sub_distrib] at h ⊢
    linarith
  rw [sum_weighted_eq hLN w z]
  calc
    ‖(w N : ℂ) * (∑ n ∈ Finset.Icc L N, z n) +
        ∑ k ∈ Finset.Ico L N, ((w k - w (k+1) : ℝ) : ℂ) *
          (∑ n ∈ Finset.Icc L k, z n)‖ ≤
        w N * B + ∑ k ∈ Finset.Ico L N, (w k - w (k+1)) * B := by
      apply (norm_add_le _ _).trans
      apply add_le_add
      · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hw N hN)]
        exact mul_le_mul_of_nonneg_left (hz N hN) (hw N hN)
      · apply norm_sum_le_of_le
        intro k hk
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hdiff k hk)]
        exact mul_le_mul_of_nonneg_left
          (hz k (Finset.mem_Icc.mpr ⟨(Finset.mem_Ico.mp hk).1,(Finset.mem_Ico.mp hk).2.le⟩))
          (hdiff k hk)
    _ = B * w L := by rw [← Finset.sum_mul, htel]; ring

/-- Specialization of finite Abel weighting to the critical-line weight. -/
theorem norm_sum_inverse_sqrt_le {M N : ℕ} (hM : 1 ≤ M) (hMN : M < N)
    (B : ℝ) (hB : 0 ≤ B) (z : ℕ → ℂ)
    (hz : ∀ K ∈ Finset.Icc (M+1) N, ‖∑ n ∈ Finset.Icc (M+1) K, z n‖ ≤ B) :
    ‖∑ n ∈ Finset.Icc (M+1) N, (((n : ℝ) ^ (-(1/2 : ℝ)) : ℝ) : ℂ) * z n‖ ≤
      B * (M : ℝ) ^ (-(1/2 : ℝ)) := by
  have hw (n : ℕ) (_hn : n ∈ Finset.Icc (M+1) N) :
      0 ≤ (n : ℝ) ^ (-(1/2 : ℝ)) := Real.rpow_nonneg (Nat.cast_nonneg n) _
  have hanti : AntitoneOn (fun n : ℕ => (n : ℝ) ^ (-(1/2 : ℝ))) (Set.Icc (M+1) N) := by
    intro a ha b _ hab
    have haL := ha.1
    exact Real.rpow_le_rpow_of_nonpos (by exact_mod_cast (show 0 < a by omega))
      (by exact_mod_cast hab) (by norm_num)
  apply (norm_sum_weighted_le (by omega) B hB _ z hw hanti hz).trans
  apply mul_le_mul_of_nonneg_left _ hB
  exact Real.rpow_le_rpow_of_nonpos (by exact_mod_cast (show 0 < M by omega))
    (by exact_mod_cast Nat.le_succ M) (by norm_num)

/-- Split a natural interval immediately after `K`. -/
lemma sum_Icc_split {K N : ℕ} (hK : 1 ≤ K) (hKN : K ≤ N) (f : ℕ → ℂ) :
    (∑ n ∈ Finset.Icc 1 N, f n) =
      (∑ n ∈ Finset.Icc 1 K, f n) + ∑ n ∈ Finset.Icc (K+1) N, f n := by
  simpa only [Finset.Ico_add_one_right_eq_Icc] using
    (Finset.sum_Ico_consecutive f (show 1 ≤ K+1 by omega) (show K+1 ≤ N+1 by omega)).symm

/-- At most `J` dyadic blocks, together with the first term, occur below `2^J`. -/
theorem norm_sum_le_of_le_two_pow (f : ℕ → ℂ) (B : ℝ) (hB : 0 ≤ B)
    (hfirst : ‖f 1‖ ≤ B)
    (hblocks : ∀ j K : ℕ, 2^j ≤ K → K ≤ 2^(j+1) →
      ‖∑ n ∈ Finset.Icc (2^j+1) K, f n‖ ≤ B) :
    ∀ J N : ℕ, 1 ≤ N → N ≤ 2^J →
      ‖∑ n ∈ Finset.Icc 1 N, f n‖ ≤ ((J : ℝ)+1) * B := by
  intro J
  induction J with
  | zero =>
    intro N hN hN2
    have : N = 1 := by simpa using Nat.le_antisymm hN2 hN
    subst N
    simpa using hfirst
  | succ J ih =>
    intro N hN hN2
    by_cases hsmall : N ≤ 2^J
    · apply (ih N hN hsmall).trans
      have : (J : ℝ)+1 ≤ ((J+1 : ℕ) : ℝ)+1 := by simp
      exact mul_le_mul_of_nonneg_right this hB
    · have hpow : 1 ≤ 2^J := Nat.one_le_pow J 2 (by omega)
      rw [sum_Icc_split hpow (by omega) f]
      apply (norm_add_le _ _).trans
      apply (add_le_add (ih (2^J) hpow le_rfl) (hblocks J N (by omega) hN2)).trans_eq
      push_cast
      ring

/-- A uniform bound for each truncated dyadic block gives a logarithmic count.
The `+2` includes the initial term and a possibly truncated final block. -/
theorem norm_sum_le_log2 (f : ℕ → ℂ) (B : ℝ) (hB : 0 ≤ B)
    (hfirst : ‖f 1‖ ≤ B)
    (hblocks : ∀ j K : ℕ, 2^j ≤ K → K ≤ 2^(j+1) →
      ‖∑ n ∈ Finset.Icc (2^j+1) K, f n‖ ≤ B)
    (N : ℕ) (hN : 1 ≤ N) :
    ‖∑ n ∈ Finset.Icc 1 N, f n‖ ≤ ((N.log2 : ℝ)+2) * B := by
  have hupper : N < 2^(N.log2+1) :=
    (Nat.log2_lt (by omega)).mp (by omega)
  convert norm_sum_le_of_le_two_pow f B hB hfirst hblocks (N.log2+1) N hN hupper.le using 1
  push_cast
  ring

/-- Real logarithmic version of the dyadic assembly estimate, with an absolute
explicit constant. -/
theorem norm_sum_le_log (f : ℕ → ℂ) (B : ℝ) (hB : 0 ≤ B)
    (hfirst : ‖f 1‖ ≤ B)
    (hblocks : ∀ j K : ℕ, 2^j ≤ K → K ≤ 2^(j+1) →
      ‖∑ n ∈ Finset.Icc (2^j+1) K, f n‖ ≤ B)
    (N : ℕ) (hN : 1 ≤ N) :
    ‖∑ n ∈ Finset.Icc 1 N, f n‖ ≤
      (2 + 1 / Real.log 2) * B * (1 + Real.log (N : ℝ)) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogN : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast hN)
  have hlower : (2 : ℝ)^N.log2 ≤ (N : ℝ) := by
    exact_mod_cast Nat.log2_self_le (by omega : N ≠ 0)
  have hmul : (N.log2 : ℝ) * Real.log 2 ≤ Real.log (N : ℝ) := by
    simpa using Real.log_le_log (pow_pos (by norm_num : (0 : ℝ)<2) _) hlower
  have hcount : (N.log2 : ℝ)+2 ≤ (2 + 1 / Real.log 2) * (1 + Real.log (N : ℝ)) := by
    have hdiv := (le_div_iff₀ hlog2).mpr hmul
    have hinv : 0 ≤ 1 / Real.log 2 := le_of_lt (one_div_pos.mpr hlog2)
    simp only [div_eq_mul_inv, one_mul] at hdiv hinv ⊢
    nlinarith
  apply (norm_sum_le_log2 f B hB hfirst hblocks N hN).trans
  calc
    ((N.log2 : ℝ)+2)*B ≤ ((2 + 1 / Real.log 2) * (1 + Real.log (N : ℝ)))*B :=
      mul_le_mul_of_nonneg_right hcount hB
    _ = _ := by ring

/-- Direct weighted dyadic assembly: square-root-sized partial sums on every
dyadic block imply a logarithmic bound for the critical-line weighted sum. -/
theorem norm_inverse_sqrt_sum_le_log (z : ℕ → ℂ) (B : ℝ) (hB : 0 ≤ B)
    (hfirst : ‖z 1‖ ≤ B)
    (hblocks : ∀ j K : ℕ, 2^j ≤ K → K ≤ 2^(j+1) →
      ‖∑ n ∈ Finset.Icc (2^j+1) K, z n‖ ≤ B * ((2^j : ℕ) : ℝ)^(1/2 : ℝ))
    (N : ℕ) (hN : 1 ≤ N) :
    ‖∑ n ∈ Finset.Icc 1 N, (((n : ℝ)^(-(1/2 : ℝ)) : ℝ) : ℂ) * z n‖ ≤
      (2 + 1 / Real.log 2) * B * (1 + Real.log (N : ℝ)) := by
  apply norm_sum_le_log _ B hB (by simpa using hfirst) _ N hN
  intro j K hlow hupp
  by_cases hEq : K = 2^j
  · subst K
    simpa using hB
  have hp : 1 ≤ 2^j := Nat.one_le_pow j 2 (by omega)
  have hpR : (0 : ℝ) < ((2^j : ℕ) : ℝ) := by exact_mod_cast (show 0 < 2^j by omega)
  have hpart : ∀ L ∈ Finset.Icc (2^j+1) K,
      ‖∑ n ∈ Finset.Icc (2^j+1) L, z n‖ ≤ B * ((2^j : ℕ) : ℝ)^(1/2 : ℝ) := by
    intro L hL
    obtain ⟨hL1,hL2⟩ := Finset.mem_Icc.mp hL
    exact hblocks j L (by omega) (hL2.trans hupp)
  apply (norm_sum_inverse_sqrt_le hp (by omega) _ (by positivity) z hpart).trans_eq
  rw [mul_assoc, ← Real.rpow_add hpR]
  norm_num

end WeightedDyadic
end DirichletWeylBound
