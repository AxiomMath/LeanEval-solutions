module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import LeanEval.DirichletWeyl.WeylBoundDraft.VanDerCorput

set_option maxSynthPendingDepth 3

@[expose] public section

namespace DirichletWeylBound.VanDerCorputOptimization

local notation "conj" => starRingEnd ℂ

lemma inverse_sqrt_succ_le (n : ℕ) :
    1 / Real.sqrt (n+1 : ℝ) ≤ 2 * (Real.sqrt (n+1 : ℝ) - Real.sqrt (n : ℝ)) := by
  have hs : 0 < Real.sqrt (n+1 : ℝ) := Real.sqrt_pos.mpr (by positivity)
  have hsq := Real.sq_sqrt (show 0 ≤ (n : ℝ)+1 by positivity)
  have hsq0 := Real.sq_sqrt (Nat.cast_nonneg n)
  apply (div_le_iff₀ hs).mpr
  nlinarith [sq_nonneg (Real.sqrt (n+1 : ℝ) - Real.sqrt (n : ℝ))]

lemma sum_inverse_sqrt_le (H : ℕ) :
    (∑ h ∈ Finset.Icc 1 H, 1 / Real.sqrt (h : ℝ)) ≤ 2 * Real.sqrt (H : ℝ) := by
  induction H with
  | zero => simp
  | succ H ih =>
    rw [Finset.sum_Icc_succ_top (by omega)]
    have h := inverse_sqrt_succ_le H
    push_cast
    linarith

lemma sum_sqrt_le (H : ℕ) :
    (∑ h ∈ Finset.Icc 1 H, Real.sqrt (h : ℝ)) ≤ (H : ℝ) * Real.sqrt (H : ℝ) := by
  calc
    _ ≤ ∑ _h ∈ Finset.Icc 1 H, Real.sqrt (H : ℝ) := by
      exact Finset.sum_le_sum fun h hh => Real.sqrt_le_sqrt (by exact_mod_cast (Finset.mem_Icc.mp hh).2)
    _ = _ := by simp

lemma norm_sum_le_length (M : ℕ) (z : ℕ → ℂ)
    (hz : ∀ n ∈ Finset.Icc 1 M, ‖z n‖ ≤ 1) :
    ‖∑ n ∈ Finset.Icc 1 M, z n‖ ≤ M := by
  calc
    _ ≤ ∑ _n ∈ Finset.Icc 1 M, (1 : ℝ) := by exact norm_sum_le_of_le _ hz
    _ = _ := by simp

/-- The finite differencing inequality after summing square-root correlation bounds. -/
theorem fixed_parameter_bound (M H : ℕ) (hH : 1 ≤ H) (hHM : H ≤ M)
    (C a b : ℝ) (hC : 0 ≤ C) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (z : ℕ → ℂ) (hz : ∀ n ∈ Finset.Icc 1 M, ‖z n‖ ≤ 1)
    (hcorr : ∀ h : ℕ, 1 ≤ h → h < M →
      ‖∑ n ∈ Finset.Icc 1 (M-h), z (n+h) * conj (z n)‖ ≤
        C * (a * Real.sqrt (h : ℝ) + b / Real.sqrt (h : ℝ))) :
    ‖∑ n ∈ Finset.Icc 1 M, z n‖ ^ 2 ≤
      2 * (M : ℝ)^2 / H + 4*C*M*a*Real.sqrt (H : ℝ) +
        8*C*M*b/Real.sqrt (H : ℝ) := by
  have hHp : (0 : ℝ) < H := by exact_mod_cast (show 0 < H by omega)
  have hs : 0 < Real.sqrt (H : ℝ) := Real.sqrt_pos.mpr hHp
  have hsq := Real.sq_sqrt hHp.le
  have hdiag : (∑ n ∈ Finset.Icc 1 M, ‖z n‖^2) ≤ (M : ℝ) := by
    calc
      _ ≤ ∑ _n ∈ Finset.Icc 1 M, (1 : ℝ) := by
        apply Finset.sum_le_sum
        intro n hn
        nlinarith [norm_nonneg (z n), hz n hn]
      _ = _ := by simp
  have hsum1 : (∑ h ∈ Finset.Icc 1 (H-1), Real.sqrt (h : ℝ)) ≤
      (H : ℝ)*Real.sqrt (H : ℝ) := by
    apply (Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.Icc_subset_Icc le_rfl (Nat.sub_le H 1)) (fun _ _ _ => Real.sqrt_nonneg _)).trans
    exact sum_sqrt_le H
  have hsum2 : (∑ h ∈ Finset.Icc 1 (H-1), 1 / Real.sqrt (h : ℝ)) ≤
      2*Real.sqrt (H : ℝ) := by
    apply (Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.Icc_subset_Icc le_rfl (Nat.sub_le H 1)) (fun _ _ _ => by positivity)).trans
    exact sum_inverse_sqrt_le H
  have hmass : (∑ h ∈ Finset.Icc 1 (H-1),
      ‖∑ n ∈ Finset.Icc 1 (M-h), z (n+h) * conj (z n)‖) ≤
      C * (a * ((H : ℝ)*Real.sqrt (H : ℝ)) + b * (2*Real.sqrt (H : ℝ))) := by
    calc
      _ ≤ ∑ h ∈ Finset.Icc 1 (H-1),
          C * (a * Real.sqrt (h : ℝ) + b / Real.sqrt (h : ℝ)) := by
        apply Finset.sum_le_sum
        intro h hh
        obtain ⟨h1,h2⟩ := Finset.mem_Icc.mp hh
        exact hcorr h h1 (by omega)
      _ = C * (a * (∑ h ∈ Finset.Icc 1 (H-1), Real.sqrt (h : ℝ)) +
          b * (∑ h ∈ Finset.Icc 1 (H-1), 1 / Real.sqrt (h : ℝ))) := by
        simp only [div_eq_mul_inv, one_mul, ← Finset.mul_sum, Finset.sum_add_distrib]
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (add_le_add (mul_le_mul_of_nonneg_left hsum1 ha) (mul_le_mul_of_nonneg_left hsum2 hb)) hC
  have hv := VanDerCorput.finite_van_der_corput M H hH hHM z
  apply hv.trans
  apply (mul_le_mul_of_nonneg_left (add_le_add hdiag
    (mul_le_mul_of_nonneg_left hmass (by norm_num))) (by positivity : 0 ≤ 2*(M:ℝ)/H)).trans_eq
  field_simp
  linear_combination (8 * (M : ℝ) * C * b) * hsq

/-- A floor parameter comparable to the real optimizer. -/
lemma exists_parameter {m r : ℝ} (hm : 0 < m) (hr : 1 ≤ r) (hlarge : r^2 < m) :
    ∃ H : ℕ, 1 ≤ H ∧ (H : ℝ) ≤ m ∧
      (H : ℝ)*r^2 ≤ m ∧ m ≤ 2*(H : ℝ)*r^2 := by
  have hrp : 0 < r := lt_of_lt_of_le zero_lt_one hr
  have hr2 : 0 < r^2 := sq_pos_of_pos hrp
  have hx : 1 ≤ m/r^2 := (one_le_div hr2).mpr hlarge.le
  let H : ℕ := ⌊m/r^2⌋₊
  have hH : 1 ≤ H := Nat.floor_pos.mpr hx
  have hHf : (H : ℝ) ≤ m/r^2 := Nat.floor_le (by positivity)
  have hH1 : (1 : ℝ) ≤ H := by exact_mod_cast hH
  have hnear : m/r^2 < (H : ℝ)+1 := Nat.lt_floor_add_one _
  have hcomp : m/r^2 ≤ 2*(H : ℝ) := by linarith
  refine ⟨H,hH,?_,(le_div_iff₀ hr2).mp hHf,?_⟩
  · apply hHf.trans
    exact div_le_self hm.le (by nlinarith)
  · exact (div_le_iff₀ hr2).mp hcomp

/-- Pure real optimization at a parameter within a factor two of `m/r²`. -/
lemma optimize_fixed_bound {m r H C S : ℝ} (hm : 0 < m) (hr : 1 ≤ r)
    (hH : 0 < H) (hC : 1 ≤ C) (hS : 0 ≤ S)
    (hupper : H*r^2 ≤ m) (hlower : m ≤ 2*H*r^2)
    (hbound : S^2 ≤ 2*m^2/H + 4*C*m*(r^3/Real.sqrt m)*Real.sqrt H +
      8*C*m*(m*Real.sqrt m/r^3)/Real.sqrt H) :
    S ≤ 4*(C+1)*(r*Real.sqrt m + m/r) := by
  have hrp : 0 < r := lt_of_lt_of_le zero_lt_one hr
  have hv : 0 < Real.sqrt m := Real.sqrt_pos.mpr hm
  have hs : 0 < Real.sqrt H := Real.sqrt_pos.mpr hH
  have hv2 := Real.sq_sqrt hm.le
  have hs2 := Real.sq_sqrt hH.le
  have hsu : r*Real.sqrt H ≤ Real.sqrt m := by
    apply (sq_le_sq₀ (by positivity) hv.le).mp
    rw [mul_pow, hs2, hv2]
    nlinarith [hupper]
  have hsl : Real.sqrt m ≤ 2*r*Real.sqrt H := by
    apply (sq_le_sq₀ hv.le (by positivity)).mp
    rw [mul_pow, mul_pow, hs2, hv2]
    nlinarith [mul_nonneg hH.le (sq_nonneg r)]
  have h1 : 2*m^2/H ≤ 4*m*r^2 := by
    apply (div_le_iff₀ hH).mpr
    nlinarith [mul_le_mul_of_nonneg_left hlower hm.le]
  have ha : r^3/Real.sqrt m*Real.sqrt H ≤ r^2 := by
    rw [div_mul_eq_mul_div]
    apply (div_le_iff₀ hv).mpr
    nlinarith [mul_le_mul_of_nonneg_left hsu (sq_nonneg r)]
  have h2 : 4*C*m*(r^3/Real.sqrt m)*Real.sqrt H ≤ 4*C*m*r^2 := by
    calc
      _ = 4*C*m*(r^3/Real.sqrt m*Real.sqrt H) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left ha (by positivity)
  have hb : (m*Real.sqrt m/r^3)/Real.sqrt H ≤ 2*m/r^2 := by
    apply (div_le_iff₀ hs).mpr
    apply (div_le_iff₀ (pow_pos hrp 3)).mpr
    calc
      m*Real.sqrt m ≤ m*(2*r*Real.sqrt H) := mul_le_mul_of_nonneg_left hsl hm.le
      _ = 2*m/r^2*Real.sqrt H*r^3 := by field_simp
  have h3 : 8*C*m*(m*Real.sqrt m/r^3)/Real.sqrt H ≤ 16*C*m^2/r^2 := by
    calc
      _ = 8*C*m*((m*Real.sqrt m/r^3)/Real.sqrt H) := by ring
      _ ≤ 8*C*m*(2*m/r^2) := mul_le_mul_of_nonneg_left hb (by positivity)
      _ = _ := by ring
  let X := r*Real.sqrt m
  let Y := m/r
  have hX : 0 ≤ X := by dsimp [X]; positivity
  have hY : 0 ≤ Y := by dsimp [Y]; positivity
  have hX2 : X^2 = m*r^2 := by dsimp [X]; rw [mul_pow,hv2]; ring
  have hY2 : Y^2 = m^2/r^2 := by dsimp [Y]; rw [div_pow]
  have hsum : S^2 ≤ (4+4*C)*X^2 + 16*C*Y^2 := by
    apply (hbound.trans (add_le_add (add_le_add h1 h2) h3)).trans_eq
    rw [hX2,hY2]
    ring
  have hc0 : 0 ≤ 16*(C+1) := by linarith
  have hsq : S^2 ≤ (4*(C+1)*(X+Y))^2 := by
    calc
      S^2 ≤ (4+4*C)*X^2 + 16*C*Y^2 := hsum
      _ ≤ (16*(C+1))*X^2 + (16*(C+1))*Y^2 :=
        add_le_add (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg X))
          (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg Y))
      _ = (16*(C+1))*(X^2+Y^2) := by ring
      _ ≤ (16*(C+1))*(X+Y)^2 := mul_le_mul_of_nonneg_left
        (by nlinarith [mul_nonneg hX hY]) hc0
      _ ≤ (4*(C+1))^2*(X+Y)^2 := mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg _)
      _ = _ := by ring
  exact (sq_le_sq₀ hS (by positivity)).mp hsq

/-- Optimization in terms of a positive sixth-root parameter. -/
theorem root_parameter_bound (M : ℕ) (hM : 1 ≤ M) (r C : ℝ) (hr : 1 ≤ r)
    (hC : 1 ≤ C) (z : ℕ → ℂ) (hz : ∀ n ∈ Finset.Icc 1 M, ‖z n‖ ≤ 1)
    (hcorr : ∀ h : ℕ, 1 ≤ h → h < M →
      ‖∑ n ∈ Finset.Icc 1 (M-h), z (n+h) * conj (z n)‖ ≤
        C * ((r^3/Real.sqrt (M : ℝ))*Real.sqrt (h : ℝ) +
          ((M : ℝ)*Real.sqrt (M : ℝ)/r^3)/Real.sqrt (h : ℝ))) :
    ‖∑ n ∈ Finset.Icc 1 M, z n‖ ≤ 4*(C+1)*(r*Real.sqrt (M : ℝ)+(M : ℝ)/r) := by
  have hm : (0 : ℝ) < M := by exact_mod_cast (show 0 < M by omega)
  have hrp : 0 < r := lt_of_lt_of_le zero_lt_one hr
  by_cases hsmall : (M : ℝ) ≤ r^2
  · have hroot : Real.sqrt (M : ℝ) ≤ r := by
      apply (sq_le_sq₀ (Real.sqrt_nonneg _) hrp.le).mp
      rwa [Real.sq_sqrt hm.le]
    have hMroot : (M : ℝ) ≤ r*Real.sqrt (M : ℝ) := by
      nlinarith [Real.sq_sqrt hm.le, mul_le_mul_of_nonneg_right hroot (Real.sqrt_nonneg (M:ℝ))]
    apply (norm_sum_le_length M z hz).trans
    apply hMroot.trans
    have hy : 0 ≤ (M:ℝ)/r := by positivity
    have hx : 0 ≤ r*Real.sqrt (M:ℝ) := by positivity
    nlinarith
  · obtain ⟨H,hH,hHM,hu,hl⟩ := exists_parameter hm hr (lt_of_not_ge hsmall)
    have hHMn : H ≤ M := by exact_mod_cast hHM
    have hHp : (0 : ℝ) < H := by exact_mod_cast (show 0 < H by omega)
    apply optimize_fixed_bound hm hr hHp hC (norm_nonneg _) hu hl
    exact fixed_parameter_bound M H hH hHMn C _ _ (by linarith) (by positivity) (by positivity) z hz hcorr

/-- Real-power formulation of the optimized differencing bound. The correlation
estimates are explicit hypotheses, not conclusions of this theorem. -/
theorem norm_sum_le_third_derivative (M : ℕ) (hM : 1 ≤ M) (t C : ℝ)
    (ht : 2 ≤ t) (hC : 1 ≤ C) (z : ℕ → ℂ)
    (hz : ∀ n ∈ Finset.Icc 1 M, ‖z n‖ ≤ 1)
    (hcorr : ∀ h : ℕ, 1 ≤ h → h < M →
      ‖∑ n ∈ Finset.Icc 1 (M-h), z (n+h) * conj (z n)‖ ≤
        C * ((t*(h : ℝ)/M)^(1/2 : ℝ) + ((M : ℝ)^3/(t*h))^(1/2 : ℝ))) :
    ‖∑ n ∈ Finset.Icc 1 M, z n‖ ≤
      (4*(C+1))*(t^(1/6 : ℝ)*(M : ℝ)^(1/2 : ℝ) + t^(-(1/6 : ℝ))*M) := by
  have ht0 : 0 < t := by linarith
  have hm0 : (0 : ℝ) < M := by exact_mod_cast (show 0 < M by omega)
  let r : ℝ := t^(1/6 : ℝ)
  have hr : 1 ≤ r := Real.one_le_rpow (by linarith) (by norm_num)
  have hr3 : r^3 = Real.sqrt t := by
    dsimp [r]
    rw [← Real.rpow_mul_natCast ht0.le, Real.sqrt_eq_rpow]
    norm_num
  have hmcube : Real.sqrt ((M : ℝ)^3) = (M : ℝ)*Real.sqrt (M : ℝ) := by
    have he : (M : ℝ)^3 = (M : ℝ)^2*M := by ring
    rw [he, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hm0.le]
  have hnorm (h : ℕ) :
      (t*(h : ℝ)/M)^(1/2 : ℝ) + ((M : ℝ)^3/(t*h))^(1/2 : ℝ) =
        (r^3/Real.sqrt (M : ℝ))*Real.sqrt (h : ℝ) +
          ((M : ℝ)*Real.sqrt (M : ℝ)/r^3)/Real.sqrt (h : ℝ) := by
    rw [← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow,
      Real.sqrt_div (by positivity), Real.sqrt_mul ht0.le,
      Real.sqrt_div (by positivity), Real.sqrt_mul ht0.le, hmcube, ← hr3]
    ring
  have h := root_parameter_bound M hM r C hr hC z hz (by
    intro h hh hM'
    rw [← hnorm]
    exact hcorr h hh hM')
  apply h.trans_eq
  rw [Real.rpow_neg ht0.le, Real.sqrt_eq_rpow]
  dsimp [r]
  ring

/-- The optimized constant depends only on the constant in the correlations. -/
theorem exists_third_derivative_constant (C : ℝ) (hC : 1 ≤ C) :
    ∃ D : ℝ, 0 < D ∧ ∀ (M : ℕ), 1 ≤ M → ∀ (t : ℝ), 2 ≤ t →
      ∀ z : ℕ → ℂ, (∀ n ∈ Finset.Icc 1 M, ‖z n‖ ≤ 1) →
      (∀ h : ℕ, 1 ≤ h → h < M →
        ‖∑ n ∈ Finset.Icc 1 (M-h), z (n+h) * conj (z n)‖ ≤
          C * ((t*(h : ℝ)/M)^(1/2 : ℝ) + ((M : ℝ)^3/(t*h))^(1/2 : ℝ))) →
      ‖∑ n ∈ Finset.Icc 1 M, z n‖ ≤
        D*(t^(1/6 : ℝ)*(M : ℝ)^(1/2 : ℝ) + t^(-(1/6 : ℝ))*M) := by
  refine ⟨4*(C+1),by linarith,?_⟩
  intro M hM t ht z hz hcorr
  exact norm_sum_le_third_derivative M hM t C ht hC z hz hcorr

end DirichletWeylBound.VanDerCorputOptimization
