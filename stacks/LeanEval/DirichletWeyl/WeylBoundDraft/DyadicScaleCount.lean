module
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Positivity.Finset

set_option maxSynthPendingDepth 3

@[expose] public section
noncomputable section
namespace DirichletWeylBound.DyadicScaleCount

/-- A genuine dyadic scale bound gives a bound on its integer index. -/
theorem index_le {q L : ℝ} (hq : 1 ≤ q) (k : ℕ) (hk : (2:ℝ)^k ≤ q^L) :
    (k:ℝ) ≤ L*Real.log q/Real.log 2 := by
  have hq0 : 0 < q := zero_lt_one.trans_le hq
  have hlog := Real.log_le_log (pow_pos (by norm_num : (0:ℝ)<2) k) hk
  rw [Real.log_pow,Real.log_rpow hq0] at hlog
  exact (le_div_iff₀ (Real.log_pos (by norm_num : (1:ℝ)<2))).mpr hlog

/-- A finite box of polynomially bounded dyadic scales costs only q^epsilon. -/
theorem exists_card_bound (n : ℕ) {L : ℝ} (hL : 0 ≤ L) {ε : ℝ} (hε : 0 < ε) :
    ∃ K : ℝ, 0 < K ∧ ∀ q : ℝ, 1 ≤ q → ∀ S : Finset (Fin n → ℕ),
      (∀ k ∈ S, ∀ i, (2:ℝ)^(k i) ≤ q^L) → (S.card:ℝ) ≤ K*q^ε := by
  let θ := ε/((n:ℝ)+1)
  have hθ : 0 < θ := div_pos hε (by positivity)
  let A := L/Real.log 2
  have hA : 0 ≤ A := div_nonneg hL (Real.log_pos (by norm_num : (1:ℝ)<2)).le
  refine ⟨(1+A/θ)^n,by positivity,?_⟩
  intro q hq S hS
  have hq0 : 0 < q := zero_lt_one.trans_le hq
  have hlog : 0 ≤ Real.log q := Real.log_nonneg hq
  let N := ⌊A*Real.log q⌋₊+1
  have hsub : S ⊆ Fintype.piFinset (fun _ : Fin n => Finset.range N) := by
    intro k hk
    apply Fintype.mem_piFinset.mpr
    intro i
    apply Finset.mem_range.mpr
    apply Nat.lt_succ_of_le
    apply Nat.le_floor
    simpa only [A,div_mul_eq_mul_div] using index_le hq (k i) (hS k hk i)
  have hcard : S.card ≤ N^n := by
    simpa using Finset.card_le_card hsub
  have hN : (N:ℝ) ≤ 1+A*Real.log q := by
    have hf := Nat.floor_le (mul_nonneg hA hlog)
    dsimp [N]
    push_cast
    linarith
  have hqθ : 1 ≤ q^θ := Real.one_le_rpow hq hθ.le
  have hN' : (N:ℝ) ≤ (1+A/θ)*q^θ := by
    calc
      _ ≤ 1+A*Real.log q := hN
      _ ≤ q^θ+A*(q^θ/θ) := add_le_add hqθ
        (mul_le_mul_of_nonneg_left (Real.log_le_rpow_div hq0.le hθ) hA)
      _ = _ := by ring
  have hexp : θ*(n:ℝ) ≤ ε := by
    have he : θ*((n:ℝ)+1)=ε := by dsimp [θ]; field_simp
    nlinarith
  calc
    (S.card:ℝ) ≤ (N:ℝ)^n := by exact_mod_cast hcard
    _ ≤ ((1+A/θ)*q^θ)^n := pow_le_pow_left₀ (Nat.cast_nonneg N) hN' n
    _ = (1+A/θ)^n*q^(θ*(n:ℝ)) := by rw [mul_pow,← Real.rpow_mul_natCast hq0.le]
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hq hexp) (by positivity)

end DirichletWeylBound.DyadicScaleCount
