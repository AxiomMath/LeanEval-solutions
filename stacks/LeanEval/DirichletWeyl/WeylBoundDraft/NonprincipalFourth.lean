module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AFEPrimitiveFourth
public import LeanEval.DirichletWeyl.WeylBoundDraft.SmoothAFEPolynomial
public import LeanEval.DirichletWeyl.WeylBoundDraft.AFETruncation
public import LeanEval.DirichletWeyl.WeylBoundDraft.FourthMomentLift

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section

namespace DirichletWeylBound.NonprincipalFourth

local instance nonprincipalFintype (q : ℕ) [NeZero q] :
    Fintype {χ : DirichletCharacter ℂ q // χ.IsPrimitive ∧ χ ≠ 1} := Fintype.ofFinite _

open Complex MeasureTheory AFESeries CompletedKernel AFEPrimitiveFourth
open DirichletPolynomialConvolution ShiftedPolynomialFourth SmoothAFEPolynomial

/-- The fixed Gaussian envelope and its first height moment are integrable. -/
theorem continuous_envelope (m : ℕ) : Continuous (AFEWeight.envelope m) := by
  unfold AFEWeight.envelope
  fun_prop

theorem integrable_envelope_height (m : ℕ) :
    Integrable (fun v => AFEWeight.envelope m v * (1 + |v|)) := by
  convert AFEWeight.integrable_envelope (m + 1) using 1
  funext v
  simp only [AFEWeight.envelope, pow_succ]
  ring

/-- The actual two-series AFE bounds the primitive nonprincipal fourth moment by finite polynomials. -/
theorem moment_le_of_domination {q : ℕ} [NeZero q] (N : ℕ) (a : ℕ → ℂ)
    (T : ℝ) (hT : 0 ≤ T) (D E A : ℝ) (hD : 0 ≤ D) (_hE : 0 ≤ E) (hA : 0 < A)
    (hAmass : ∫ v, AFEWeight.envelope 0 v ≤ A)
    (hdom : ∀ (χ : DirichletCharacter ℂ q) t, t ∈ Set.Icc (-T) T →
      ‖smoothPolynomial χ t N‖ ≤ D * ∫ v, AFEWeight.envelope 0 v * ‖polynomial N a χ (t + v)‖)
    (htail : ∀ (χ : DirichletCharacter ℂ q) t, t ∈ Set.Icc (-T) T →
      ‖weightedSeries χ t - smoothPolynomial χ t N‖ ≤ E) :
    (∑ χ : {χ : DirichletCharacter ℂ q // χ.IsPrimitive ∧ χ ≠ 1},
      ∫ t in -T..T, ‖χ.1.LFunction (centralPoint t)‖ ^ 4) ≤
      54 * D ^ 4 * A ^ 3 * (∑ χ : DirichletCharacter ℂ q,
        ∫ v, AFEWeight.envelope 0 v * (∫ t in -T..T, ‖polynomial N a χ (t + v)‖ ^ 4)) +
      864 * (q : ℝ) * T * E ^ 4 := by
  classical
  let J := fun (χ : DirichletCharacter ℂ q) t =>
    ∫ v, AFEWeight.envelope 0 v * ‖polynomial N a χ (t + v)‖ ^ 4
  have hJ0 (χ : DirichletCharacter ℂ q) t : 0 ≤ J χ t :=
    integral_nonneg fun v => mul_nonneg (AFEWeight.envelope_nonneg 0 v) (by positivity)
  have hJi (χ : DirichletCharacter ℂ q) : IntervalIntegrable (J χ) volume (-T) T := by
    apply (intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith : -T ≤ T)).mpr
    exact (integrable_weighted_polynomial_prod N a χ (AFEWeight.envelope 0)
      (continuous_envelope 0) (AFEWeight.integrable_envelope 0) (AFEWeight.envelope_nonneg 0)
      (volume.restrict (Set.Ioc (-T) T)) 4).integral_prod_left
  have hfour (χ : DirichletCharacter ℂ q) t (ht : t ∈ Set.Icc (-T) T) :
      ‖smoothPolynomial χ t N‖ ^ 4 ≤ D ^ 4 * A ^ 3 * J χ t :=
    fourth_le_of_weighted_norm N a χ t (AFEWeight.envelope 0) (continuous_envelope 0)
      (AFEWeight.integrable_envelope 0) (AFEWeight.envelope_nonneg 0) A D hA hD hAmass
      (smoothPolynomial χ t N) (hdom χ t ht)
  let e : {χ : DirichletCharacter ℂ q // χ.IsPrimitive ∧ χ ≠ 1} → DirichletCharacter ℂ q :=
    fun χ => χ.1⁻¹
  have he : Function.Injective e := fun x y h => Subtype.ext (inv_injective h)
  have hf := family_fourth_transfer (fun χ : DirichletCharacter ℂ q => χ.IsPrimitive ∧ χ ≠ 1)
    e he T hT J hJ0 hJi (27 * D ^ 4 * A ^ 3) (432 * E ^ 4) (by positivity) (by positivity)
    (fun χ t => χ.1.LFunction (centralPoint t)) (by
      intro χ t ht
      have htn : -t ∈ Set.Icc (-T) T := ⟨by linarith [ht.2], by linarith [ht.1]⟩
      have hL := norm_LFunction_le_truncated χ.1 χ.2.1 χ.2.2 t N E
        (htail χ.1 t ht) (htail χ.1⁻¹ (-t) htn)
      have hL4 := (pow_le_pow_left₀ (norm_nonneg _) hL 4).trans
        (fourth_add_three_le ‖smoothPolynomial χ.1 t N‖ ‖smoothPolynomial χ.1⁻¹ (-t) N‖ (2 * E))
      have hp := add_le_add (hfour χ.1 t ht) (hfour χ.1⁻¹ (-t) htn)
      have hb : 27 * (‖smoothPolynomial χ.1 t N‖ ^ 4 + ‖smoothPolynomial χ.1⁻¹ (-t) N‖ ^ 4 + (2 * E) ^ 4) ≤
          27 * (D ^ 4 * A ^ 3 * J χ.1 t + D ^ 4 * A ^ 3 * J χ.1⁻¹ (-t) + (2 * E) ^ 4) :=
        mul_le_mul_of_nonneg_left (add_le_add hp le_rfl) (by norm_num)
      exact hL4.trans (hb.trans_eq (by dsimp [e]; ring)))
  have hjint (χ : DirichletCharacter ℂ q) : (∫ t in -T..T, J χ t) =
      ∫ v, AFEWeight.envelope 0 v * (∫ t in -T..T, ‖polynomial N a χ (t + v)‖ ^ 4) := by
    rw [intervalIntegral.integral_of_le (by linarith : -T ≤ T)]
    unfold J
    rw [integral_integral_swap (integrable_weighted_polynomial_prod N a χ (AFEWeight.envelope 0)
      (continuous_envelope 0) (AFEWeight.integrable_envelope 0) (AFEWeight.envelope_nonneg 0)
      (volume.restrict (Set.Ioc (-T) T)) 4)]
    simp_rw [integral_const_mul, intervalIntegral.integral_of_le (by linarith : -T ≤ T)]
  simp_rw [hjint] at hf
  have hf0 : (∑ χ : {χ : DirichletCharacter ℂ q // χ.IsPrimitive ∧ χ ≠ 1},
      ∫ t in -T..T, ‖χ.1.LFunction (centralPoint t)‖ ^ 4) ≤
      2 * (27 * D ^ 4 * A ^ 3) * (∑ χ : DirichletCharacter ℂ q,
        ∫ v, AFEWeight.envelope 0 v * (∫ t in -T..T, ‖polynomial N a χ (t + v)‖ ^ 4)) +
      (Fintype.card (DirichletCharacter ℂ q) : ℝ) * (2 * T * (432 * E ^ 4)) := by
    convert hf using 1
    apply Finset.sum_congr
    · ext χ; simp
    · intro χ _; rfl
  have hcard : (Fintype.card (DirichletCharacter ℂ q) : ℝ) ≤ q := by
    exact_mod_cast FourthMomentLift.card_characters_le q
  have hf' : (∑ χ : {χ : DirichletCharacter ℂ q // χ.IsPrimitive ∧ χ ≠ 1},
      ∫ t in -T..T, ‖χ.1.LFunction (centralPoint t)‖ ^ 4) ≤
      54 * D ^ 4 * A ^ 3 * (∑ χ : DirichletCharacter ℂ q,
        ∫ v, AFEWeight.envelope 0 v * (∫ t in -T..T, ‖polynomial N a χ (t + v)‖ ^ 4)) +
      864 * (q : ℝ) * T * E ^ 4 := by
    nlinarith only [hf0, mul_le_mul_of_nonneg_right hcard (show 0 ≤ 2 * T * (432 * E ^ 4) by positivity)]
  convert hf' using 1

/-- The actual hybrid fourth moment of primitive nonprincipal Dirichlet L-functions. -/
theorem nonprincipalPrimitiveFourthBound : FourthMomentLift.NonprincipalPrimitiveFourthBound := by
  intro ε hε
  let θ := AFETruncation.lossParameter ε
  have hθ : 0 < θ := AFETruncation.lossParameter_pos hε
  have hθmax : θ ≤ 1 / 4 := AFETruncation.lossParameter_le_quarter ε
  obtain ⟨Cs, hCs, hsmooth⟩ := exists_smoothPolynomial_domination θ hθ (by linarith)
  obtain ⟨Cp, hCp, hpoly⟩ := exists_weighted_shifted_fourth θ hθ
  obtain ⟨E, hE, htail⟩ := AFETruncation.exists_uniform_weightedSeries_tail hθ hθmax
  let w := AFEWeight.envelope 0
  let A := 1 + ∫ v, w v
  let M := ∫ v, w v * (1 + |v|)
  have hw0 : ∀ v, 0 ≤ w v := AFEWeight.envelope_nonneg 0
  have hA : 0 < A := by
    have : 0 ≤ ∫ v, w v := integral_nonneg hw0
    dsimp [A]; linarith
  have hAmass : ∫ v, w v ≤ A := by dsimp [A]; linarith
  have hM : 0 ≤ M := integral_nonneg fun v => mul_nonneg (hw0 v) (by positivity)
  let K := 54 * Cs ^ 4 * A ^ 3 * Cp * M
  have hK : 0 ≤ K := by dsimp [K]; positivity
  refine ⟨(K * (5 * (2 : ℝ) ^ θ) + 864 * E ^ 4) * (2 : ℝ) ^ (1 + ε), by positivity, ?_⟩
  intro q inst T hT
  have hq : (1 : ℝ) ≤ q := by exact_mod_cast (Nat.one_le_iff_ne_zero.mpr (NeZero.ne q))
  have hq0 : (0 : ℝ) ≤ q := by positivity
  have hT0 : 0 ≤ T := by linarith
  let Q : ℝ := 2 * q * T
  have hQ : 1 ≤ Q := by dsimp [Q]; nlinarith
  have hQ0 : 0 < Q := by linarith
  have hqTQ : (q : ℝ) * T ≤ Q := by dsimp [Q]; nlinarith
  let N := AFETruncation.truncationLength θ Q
  have hN : 1 ≤ N := AFETruncation.truncationLength_pos hθ hQ
  let D := Cs * Q ^ (θ / 2)
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hconductor (t : ℝ) (ht : t ∈ Set.Icc (-T) T) : (q : ℝ) * (1 + |t|) ≤ Q := by
    have ht' : |t| ≤ T := abs_le.mpr ht
    dsimp [Q]
    nlinarith [mul_le_mul_of_nonneg_left ht' hq0]
  have hdom (χ : DirichletCharacter ℂ q) t (ht : t ∈ Set.Icc (-T) T) :
      ‖smoothPolynomial χ t N‖ ≤ D * ∫ v, w v * ‖polynomial N (coefficient θ) χ (t + v)‖ := by
    have hc : Cs * (q : ℝ) ^ (θ / 2) * (1 + |t|) ^ (θ / 2) ≤ D := by
      rw [mul_assoc, ← Real.mul_rpow hq0 (by positivity)]
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (by positivity) (hconductor t ht) (by positivity)) hCs.le
    exact (hsmooth q χ t N).trans (mul_le_mul_of_nonneg_right hc
      (integral_nonneg fun v => mul_nonneg (hw0 v) (norm_nonneg _)))
  have htbound (χ : DirichletCharacter ℂ q) t (ht : t ∈ Set.Icc (-T) T) :
      ‖weightedSeries χ t - smoothPolynomial χ t N‖ ≤ E :=
    htail q χ t Q hQ (hconductor t ht)
  have hm := moment_le_of_domination N (coefficient θ) T hT0 D E A hD hE.le hA hAmass hdom htbound
  have hp := hpoly q N hN T hT (coefficient θ)
    (fun n hn => norm_coefficient_le hθ.le (Finset.mem_Icc.mp hn).1)
    w (continuous_envelope 0) (AFEWeight.integrable_envelope 0) hw0 (integrable_envelope_height 0)
  have hDp : D ^ 4 = Cs ^ 4 * Q ^ (2 * θ) := by
    dsimp [D]
    rw [mul_pow, ← Real.rpow_mul_natCast hQ0.le]
    congr 1
    congr 1
    norm_num
    ring
  have hmain : 54 * D ^ 4 * A ^ 3 * (∑ χ : DirichletCharacter ℂ q,
      ∫ v, w v * (∫ t in -T..T, ‖polynomial N (coefficient θ) χ (t + v)‖ ^ 4)) ≤
      K * (Q ^ (2 * θ) * (Q + (N : ℝ) ^ 2) * (N : ℝ) ^ θ) := by
    calc
      _ ≤ 54 * D ^ 4 * A ^ 3 * (Cp * ((q : ℝ) * T + (N : ℝ) ^ 2) * (N : ℝ) ^ θ * M) :=
        mul_le_mul_of_nonneg_left hp (by positivity)
      _ ≤ 54 * D ^ 4 * A ^ 3 * (Cp * (Q + (N : ℝ) ^ 2) * (N : ℝ) ^ θ * M) := by
        gcongr
      _ = _ := by rw [hDp]; dsimp [K]; ring
  have hfactor : Q ^ (2 * θ) * (Q + (N : ℝ) ^ 2) * (N : ℝ) ^ θ ≤
      (5 * (2 : ℝ) ^ θ) * Q ^ (1 + ε) := AFETruncation.finite_moment_factor_le_epsilon hε hQ
  have hpow : Q ≤ Q ^ (1 + ε) := by
    calc
      Q = Q ^ (1 : ℝ) := (Real.rpow_one Q).symm
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hQ (by linarith)
  have htailterm : 864 * (q : ℝ) * T * E ^ 4 ≤ 864 * E ^ 4 * Q ^ (1 + ε) := by
    have hh := mul_le_mul_of_nonneg_left (hqTQ.trans hpow) (show 0 ≤ 864 * E ^ 4 by positivity)
    exact (le_of_eq (by ring)).trans hh
  have htotal : (∑ χ : {χ : DirichletCharacter ℂ q // χ.IsPrimitive ∧ χ ≠ 1},
      ∫ t in -T..T, ‖χ.1.LFunction (centralPoint t)‖ ^ 4) ≤
      (K * (5 * (2 : ℝ) ^ θ) + 864 * E ^ 4) * Q ^ (1 + ε) := by
    have hh := mul_le_mul_of_nonneg_left hfactor hK
    dsimp only [w] at hmain
    exact hm.trans ((add_le_add (hmain.trans hh) htailterm).trans_eq (by ring))
  calc
    _ ≤ _ := htotal
    _ = _ := by
      dsimp [Q]
      rw [show 2 * (q : ℝ) * T = 2 * ((q : ℝ) * T) by ring,
        Real.mul_rpow (by norm_num) (by positivity)]
      ring

end DirichletWeylBound.NonprincipalFourth
