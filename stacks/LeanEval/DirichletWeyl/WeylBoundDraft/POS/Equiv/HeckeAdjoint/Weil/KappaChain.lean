module

public import LeanEval.DirichletWeyl.WeylBoundDraft.POS.Equiv.HeckeAdjoint.Weil.GoodChain
public import LeanEval.DirichletWeyl.WeylBoundDraft.POS.Equiv.HeckeAdjoint.Weil.GaussTotal
public import LeanEval.DirichletWeyl.WeylBoundDraft.POS.Equiv.HeckeAdjoint.Weil.PhaseNorm
public import Mathlib.NumberTheory.LegendreSymbol.ZModChar

set_option maxSynthPendingDepth 3

/-!
# Phase leaf L6-K: `κ` along a good chain (BLUEPRINT-POS-PHASE §4, L6 "kapEps")

For `w = T^{k₀} S T^{k₁} S ⋯ S T^{kₙ}` with every `S`-suffix lower-left entry `c_j` prime to `2N`:
`κ(w) = (8 N² √2)^(#S - 1) · exp(iπ/4 · ∑_j χ₄(c_j c_{j+1}))` (`kappaW_goodChain`).
In particular `κ(w) ≠ 0` and `κ(w)/|κ(w)|` is an explicit 8th root of unity.
-/

@[expose] public section

noncomputable section
namespace DirichletWeylBound.POS.Equiv
open scoped MatrixGroups
open TernaryThetaRectangularDiscriminant TernaryThetaAffineCoordinates TernaryThetaAffineSourceSpace
  TernaryThetaRectangularVectorPhase

namespace Weil

variable {N : ℕ} [NeZero N]

lemma I_zpow_eq_mod (m : ℤ) : Complex.I ^ m = Complex.I ^ (m % 4).toNat := by
  have h4 : Complex.I ^ (4 : ℤ) = 1 := by norm_num [zpow_ofNat, Complex.I_pow_four]
  have hr : ((m % 4).toNat : ℤ) = m % 4 := Int.toNat_of_nonneg (Int.emod_nonneg _ (by norm_num))
  conv_lhs => rw [← Int.mul_ediv_add_emod m 4]
  rw [zpow_add₀ Complex.I_ne_zero, zpow_mul, h4, one_zpow, one_mul, ← zpow_natCast, hr]

/-- `1 + i^m = √2 · e^{iπ χ₄(m)/4}` for odd `m`. -/
lemma one_add_I_zpow_odd (m : ℤ) (hm : Odd m) :
    1 + Complex.I ^ m =
      (Real.sqrt 2 : ℂ) * Complex.exp (Complex.I * (Real.pi / 4) * (ZMod.χ₄ (m : ZMod 4) : ℂ)) := by
  have h2 : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  have hmod : m % 4 = 1 ∨ m % 4 = 3 := by obtain ⟨k, hk⟩ := hm; omega
  rw [I_zpow_eq_mod]
  rcases hmod with h | h
  · have hχ : ZMod.χ₄ (m : ZMod 4) = 1 := ZMod.χ₄_int_one_mod_four h
    rw [h, hχ]
    rw [show Complex.I * (Real.pi / 4 : ℂ) * ((1:ℤ):ℂ) = ((Real.pi / 4 : ℝ) : ℂ) * Complex.I by
      push_cast; ring, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_pi_div_four, Real.sin_pi_div_four]
    push_cast
    simp only [pow_one]
    linear_combination (-(1:ℂ) / 2 - Complex.I / 2) * h2
  · have hχ : ZMod.χ₄ (m : ZMod 4) = -1 := ZMod.χ₄_int_three_mod_four h
    rw [h, hχ]
    rw [show Complex.I * (Real.pi / 4 : ℂ) * ((-1:ℤ):ℂ) = ((-(Real.pi / 4) : ℝ) : ℂ) * Complex.I by
      push_cast; ring, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_neg, Real.sin_neg, Real.cos_pi_div_four, Real.sin_pi_div_four]
    push_cast
    have : Complex.I ^ 3 = -Complex.I := by rw [pow_succ, Complex.I_sq]; ring
    rw [this]
    linear_combination (-(1:ℂ) / 2 + Complex.I / 2) * h2

lemma chi4_mul_inv (a b d : ℤ) (hbd : (4 : ℤ) ∣ b * d - 1) :
    ZMod.χ₄ ((a * d : ℤ) : ZMod 4) = ZMod.χ₄ ((a * b : ℤ) : ZMod 4) := by
  have h : ((b * d : ℤ) : ZMod 4) = 1 := by
    have := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 4).2 hbd
    push_cast at this ⊢
    linear_combination this
  have key : ∀ x y z : ZMod 4, y * z = 1 → ZMod.χ₄ (x * z) = ZMod.χ₄ (x * y) := by decide
  have := key (a : ZMod 4) (b : ZMod 4) (d : ZMod 4) (by exact_mod_cast h)
  simpa using this

/-- Coprimality of `c * C1` to `2N` from the inverse relation. -/
lemma isCoprime_of_inv {c c1 C1 : ℤ} (hc : c.natAbs.Coprime (2 * N))
    (h : (kernelLevel N : ℤ) ∣ c1 * C1 - 1) : IsCoprime (c * C1) (2 * (N : ℤ)) := by
  have h2N : (2 * (N : ℤ)) ∣ (kernelLevel N : ℤ) := ⟨16 * N, by unfold kernelLevel; push_cast; ring⟩
  have hC : IsCoprime C1 (2 * (N : ℤ)) := by
    obtain ⟨k, hk⟩ := h2N.trans h
    exact ⟨c1, -k, by linarith⟩
  refine IsCoprime.mul_left ?_ hC
  rw [Int.isCoprime_iff_gcd_eq_one, Int.gcd_eq_natAbs]
  have : (2 * (N : ℤ)).natAbs = 2 * N := by omega
  rw [this]; exact hc

/-- **(G2)** one step of the closed form. -/
theorem kappaW_cons_closed (k : ℤ) (w1 : List Letter)
    (hc : ((wordMat w1) 0 0).natAbs.Coprime (2 * N))
    (hc1 : ((wordMat w1) 1 0).natAbs.Coprime (2 * N)) :
    kappaW N (tpow k ++ Letter.sL :: w1) =
      kappaW N w1 * (8 * (N : ℂ) ^ 2 * (Real.sqrt 2 : ℂ) *
        Complex.exp (Complex.I * (Real.pi / 4) *
          (ZMod.χ₄ (((wordMat w1) 0 0 * (wordMat w1) 1 0 : ℤ) : ZMod 4) : ℂ))) := by
  obtain ⟨C1, hC1⟩ := exists_cInv_of_coprime (N := N) _ hc1
  rw [kappaW_cons k w1 C1 hC1]
  have hcop := isCoprime_of_inv hc hC1
  rw [gauss_total _ hcop, ← I_zpow_eq_mod]
  have hodd : Odd ((wordMat w1) 0 0 * C1) := by
    have h2 : IsCoprime ((wordMat w1) 0 0 * C1) 2 := by
      refine hcop.of_isCoprime_of_dvd_right ⟨N, rfl⟩
    rcases Int.even_or_odd ((wordMat w1) 0 0 * C1) with he | ho
    · exfalso
      have := (even_iff_two_dvd.1 he)
      have := h2.isUnit_of_dvd' this (dvd_refl 2)
      rw [Int.isUnit_iff] at this; omega
    · exact ho
  have h4 : (4 : ℤ) ∣ (wordMat w1) 1 0 * C1 - 1 :=
    (Dvd.intro (8 * (N : ℤ) ^ 2) (by unfold kernelLevel; push_cast; ring)).trans hC1
  rw [one_add_I_zpow_odd _ hodd, chi4_mul_inv _ _ _ h4]
  ring

/-! ### The lower-left sequence and `κ` along a good chain -/

/-- The lower-left entries `c_j` of the successive `S`-suffixes of a word. -/
def lowerLefts : List Letter → List ℤ
  | [] => []
  | .sL :: w => (wordMat (.sL :: w)) 1 0 :: lowerLefts w
  | _ :: w => lowerLefts w

/-- `∑_j χ₄(c_j c_{j+1})` over consecutive entries of a list. -/
def chiPairs : List ℤ → ℤ
  | a :: b :: t => ZMod.χ₄ ((a * b : ℤ) : ZMod 4) + chiPairs (b :: t)
  | _ => 0

lemma tpow_mem {k : ℤ} {l : Letter} (h : l ∈ tpow k) : l ≠ .sL := by
  unfold tpow at h
  split_ifs at h <;> (rcases List.mem_replicate.1 h with ⟨_, rfl⟩; simp)

lemma lowerLefts_tpow_append (k : ℤ) (v : List Letter) : lowerLefts (tpow k ++ v) =
    lowerLefts v := by
  have : ∀ (l : Letter), l ≠ .sL → ∀ n : ℕ, lowerLefts (List.replicate n l ++ v) =
      lowerLefts v := by
    intro l hl n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [List.replicate_succ, List.cons_append]
      cases l with
      | sL => exact absurd rfl hl
      | tL => exact ih
      | tiL => exact ih
  unfold tpow
  split_ifs
  · exact this _ (by simp) _
  · exact this _ (by simp) _

lemma lowerLefts_tpow (m : ℤ) : lowerLefts (tpow m) = [] := by
  simpa [lowerLefts] using lowerLefts_tpow_append m []

lemma count_tpow_append (k : ℤ) (v : List Letter) :
    (tpow k ++ v).count .sL = v.count .sL := by
  rw [List.count_append, List.count_eq_zero.2 (fun h => tpow_mem h rfl), zero_add]

lemma wordMat_tpow_sL_entry (k : ℤ) (w1 : List Letter) :
    (wordMat (tpow k ++ .sL :: w1)) 1 0 = (wordMat w1) 0 0 := by
  have : wordMat (tpow k ++ .sL :: w1) =
      ModularGroup.T ^ k * ModularGroup.S * wordMat w1 := by
    rw [wordMat_append]; simp [wordMat, Letter.mat, wordMat_tpow, mul_assoc]
  rw [this]; exact (TS_entries k _).1

lemma lowerLefts_tpow_sL (k : ℤ) (w1 : List Letter) :
    lowerLefts (tpow k ++ .sL :: w1) = (wordMat w1) 0 0 :: lowerLefts w1 := by
  rw [lowerLefts_tpow_append, lowerLefts]
  have := wordMat_tpow_sL_entry 0 w1
  simp only [tpow, le_refl, ite_true, Int.toNat_zero, List.replicate_zero, List.nil_append] at this
  rw [this]

lemma goodChain_head {w : List Letter} (hw : GoodChain N w) :
    (∃ rest, lowerLefts w = (wordMat w) 1 0 :: rest) ∧ 1 ≤ w.count .sL := by
  cases hw with
  | last k m =>
    refine ⟨⟨[], ?_⟩, ?_⟩
    · rw [lowerLefts_tpow_sL, lowerLeft_last]
      have : wordMat (tpow m) 0 0 = 1 := by
        rw [wordMat_tpow]; simp [ModularGroup.coe_T_zpow]
      rw [this, lowerLefts_tpow]
    · rw [count_tpow_append]; simp [List.count_eq_zero.2 (fun h => tpow_mem h rfl)]
  | cons k w1 _ _ =>
    refine ⟨⟨lowerLefts w1, ?_⟩, ?_⟩
    · rw [lowerLefts_tpow_sL, wordMat_tpow_sL_entry]
    · rw [count_tpow_append]; simp

lemma wordRho_tpow_single (m : ℤ) :
    wordRho N (tpow m) (Pi.single 0 1) = Pi.single 0 1 := by
  have h1 : ∀ n : ℕ, wordRho N (List.replicate n Letter.tL) (Pi.single 0 1) = Pi.single 0 1 := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [List.replicate_succ]
      change T N (wordRho N (List.replicate n Letter.tL) (Pi.single 0 1)) = _
      rw [ih]; ext r
      change tph N r * (Pi.single 0 1 : Residues (width N) (period N) → ℂ) r = _
      by_cases hr : r = 0
      · subst hr; simp [tph_zero]
      · simp [hr]
  have h2 : ∀ n : ℕ, wordRho N (List.replicate n Letter.tiL) (Pi.single 0 1) = Pi.single 0 1 := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [List.replicate_succ]
      change Tinv N (wordRho N (List.replicate n Letter.tiL) (Pi.single 0 1)) = _
      rw [ih]; ext r
      change (tph N r)⁻¹ * (Pi.single 0 1 : Residues (width N) (period N) → ℂ) r = _
      by_cases hr : r = 0
      · subst hr; simp [tph_zero]
      · simp [hr]
  unfold tpow
  split_ifs
  · exact h1 _
  · exact h2 _

/-- Base case: `κ(T^k S T^m) = 1`. -/
lemma kappaW_last (k m : ℤ) : kappaW N (tpow k ++ .sL :: tpow m) = 1 := by
  unfold kappaW
  rw [wordRho_append, wordRho_tpow_apply_zero]
  change S N (wordRho N (tpow m) (Pi.single 0 1)) 0 = 1
  rw [S_apply_zero, wordRho_tpow_single]
  simp

/-- **(G2) Closed form of `κ` along a good chain**:
`κ(w) = (8 N² √2)^(#S - 1) · exp(iπ/4 · ∑_j χ₄(c_j c_{j+1}))`. -/
theorem kappaW_goodChain {w : List Letter} (hw : GoodChain N w) :
    kappaW N w = (8 * (N : ℂ) ^ 2 * (Real.sqrt 2 : ℂ)) ^ (w.count .sL - 1) *
      Complex.exp (Complex.I * (Real.pi / 4) * ((chiPairs (lowerLefts w) : ℤ) : ℂ)) := by
  induction hw with
  | last k m =>
    rw [kappaW_last, count_tpow_append]
    simp [lowerLefts_tpow_sL, lowerLefts_tpow, chiPairs,
      List.count_eq_zero.2 (fun h => tpow_mem h rfl)]
  | cons k w1 hw1 hc ih =>
    rw [wordMat_tpow_sL_entry] at hc
    rw [kappaW_cons_closed k w1 hc hw1.coprime, ih]
    obtain ⟨⟨rest, hrest⟩, hpos⟩ := goodChain_head hw1
    rw [lowerLefts_tpow_sL, hrest, count_tpow_append, List.count_cons_self]
    have e : chiPairs ((wordMat w1) 0 0 :: (wordMat w1) 1 0 :: rest) =
        ZMod.χ₄ (((wordMat w1) 0 0 * (wordMat w1) 1 0 : ℤ) : ZMod 4) +
          chiPairs ((wordMat w1) 1 0 :: rest) := rfl
    rw [hrest] at ih
    rw [e]
    obtain ⟨n, hn⟩ : ∃ n, w1.count .sL = n + 1 := ⟨_, (Nat.succ_pred_eq_of_pos hpos).symm⟩
    rw [hn] at ih ⊢
    simp only [Nat.add_sub_cancel, pow_succ]
    push_cast
    rw [mul_add, Complex.exp_add]
    ring

/-- `κ(w) ≠ 0` for a good chain. -/
theorem kappaW_goodChain_ne_zero {w : List Letter} (hw : GoodChain N w) : kappaW N w ≠ 0 := by
  rw [kappaW_goodChain hw]
  refine mul_ne_zero (pow_ne_zero _ ?_) (Complex.exp_ne_zero _)
  have : (N : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne N
  have h2 : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.2 (by norm_num : (0:ℝ) < 2)).ne'
  exact mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ this)) h2

/-- For a good chain `κ(w) = |κ(w)| ζ` with `ζ` an explicit 8th root of unity. -/
theorem kappaW_goodChain_root_of_unity {w : List Letter} (hw : GoodChain N w) :
    ∃ ζ : ℂ, ζ ^ 8 = 1 ∧ kappaW N w = (‖kappaW N w‖ : ℂ) * ζ := by
  refine ⟨Complex.exp (Complex.I * (Real.pi / 4) * ((chiPairs (lowerLefts w) : ℤ) : ℂ)), ?_, ?_⟩
  · rw [← Complex.exp_nat_mul, Complex.exp_eq_one_iff]
    exact ⟨chiPairs (lowerLefts w), by push_cast; ring⟩
  · have hN : (N : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne N
    have hpos : (0 : ℝ) ≤ 8 * (N : ℝ) ^ 2 * Real.sqrt 2 := by positivity
    have hn : ‖kappaW N w‖ = (8 * (N : ℝ) ^ 2 * Real.sqrt 2) ^ (w.count .sL - 1) := by
      rw [kappaW_goodChain hw, norm_mul, norm_pow, Complex.norm_exp]
      have : ‖(8 * (N : ℂ) ^ 2 * (Real.sqrt 2 : ℂ))‖ = 8 * (N : ℝ) ^ 2 * Real.sqrt 2 := by
        have : (8 * (N : ℂ) ^ 2 * (Real.sqrt 2 : ℂ)) = ((8 * (N : ℝ) ^ 2 *
            Real.sqrt 2 : ℝ) : ℂ) := by
          push_cast; ring
        rw [this, Complex.norm_real, Real.norm_of_nonneg hpos]
      rw [this]
      simp
    rw [hn, kappaW_goodChain hw]
    push_cast
    ring

end Weil
end DirichletWeylBound.POS.Equiv
