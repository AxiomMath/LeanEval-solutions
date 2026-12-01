module

public import LeanEval.DirichletWeyl.WeylBoundDraft.SmoothZetaPolynomial
public import LeanEval.DirichletWeyl.WeylBoundDraft.AFETruncation
public import LeanEval.DirichletWeyl.WeylBoundDraft.AFEPrimitiveFourth
public import LeanEval.DirichletWeyl.WeylBoundDraft.FourthMomentLift

set_option maxSynthPendingDepth 3

@[expose] public section

namespace DirichletWeylBound.ZetaFourthMoment

open Complex MeasureTheory AFETruncation
open DirichletPolynomialConvolution ShiftedPolynomialFourth

noncomputable def majorant (δ : ℝ) (N : ℕ) (t : ℝ) : ℝ :=
  ∫ v : ℝ, AFEWeight.envelope 4 v *
    ‖polynomial N (SmoothAFEPolynomial.coefficient δ) (1 : DirichletCharacter ℂ 1) (t + v)‖ ^ 4

theorem majorant_nonneg (δ : ℝ) (N : ℕ) (t : ℝ) : 0 ≤ majorant δ N t :=
  integral_nonneg fun v => mul_nonneg (AFEWeight.envelope_nonneg 4 v) (by positivity)

theorem integrable_majorant (δ : ℝ) (N : ℕ) (T : ℝ) (hT : 0 ≤ T) :
    IntervalIntegrable (majorant δ N) volume (-T) T := by
  have hi := integrable_weighted_polynomial_prod N (SmoothAFEPolynomial.coefficient δ)
    (1 : DirichletCharacter ℂ 1) (AFEWeight.envelope 4)
    (by unfold AFEWeight.envelope; fun_prop) (AFEWeight.integrable_envelope 4)
    (AFEWeight.envelope_nonneg 4) (volume.restrict (Set.Ioc (-T) T)) 4
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith : -T ≤ T)]
  exact hi.integral_prod_left

/-- The envelope-four polynomial fourth moment has the classical length/conductor bound. -/
theorem exists_majorant_moment (δ : ℝ) (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 1 ≤ N → ∀ T : ℝ, 1 ≤ T →
      (∫ t in -T..T, majorant δ N t) ≤ C * (T + (N : ℝ) ^ 2) * (N : ℝ) ^ δ := by
  obtain ⟨C, hC, hm⟩ := exists_weighted_shifted_fourth δ hδ
  let M : ℝ := |∫ v : ℝ, AFEWeight.envelope 4 v * (1 + |v|)| + 1
  have hM : 0 < M := by dsimp [M]; positivity
  refine ⟨C * M, mul_pos hC hM, ?_⟩
  intro N hN T hT
  have hw : Continuous (AFEWeight.envelope 4) := by unfold AFEWeight.envelope; fun_prop
  have hw1 : Integrable (fun v => AFEWeight.envelope 4 v * (1 + |v|)) := by
    convert AFEWeight.integrable_envelope 5 using 1
    ext v
    unfold AFEWeight.envelope
    ring
  have h := hm 1 N hN T hT (SmoothAFEPolynomial.coefficient δ)
    (fun n hn => SmoothAFEPolynomial.norm_coefficient_le hδ.le (Finset.mem_Icc.mp hn).1)
    (AFEWeight.envelope 4) hw (AFEWeight.integrable_envelope 4)
    (AFEWeight.envelope_nonneg 4) hw1
  have hi := integrable_weighted_polynomial_prod N (SmoothAFEPolynomial.coefficient δ)
    (1 : DirichletCharacter ℂ 1) (AFEWeight.envelope 4) hw
    (AFEWeight.integrable_envelope 4) (AFEWeight.envelope_nonneg 4)
    (volume.restrict (Set.Ioc (-T) T)) 4
  have heq : (∫ t in -T..T, majorant δ N t) = ∫ v : ℝ,
      AFEWeight.envelope 4 v * ∫ t in -T..T,
        ‖polynomial N (SmoothAFEPolynomial.coefficient δ)
          (1 : DirichletCharacter ℂ 1) (t + v)‖ ^ 4 := by
    rw [intervalIntegral.integral_of_le (by linarith : -T ≤ T)]
    unfold majorant
    rw [integral_integral_swap hi]
    simp_rw [integral_const_mul, intervalIntegral.integral_of_le (by linarith : -T ≤ T)]
  rw [heq]
  have h' := h
  simp only [Fintype.sum_unique, Nat.cast_one, one_mul] at h'
  calc
    _ ≤ C * (T + (N : ℝ) ^ 2) * (N : ℝ) ^ δ *
        (∫ v : ℝ, AFEWeight.envelope 4 v * (1 + |v|)) := h'
    _ ≤ C * (T + (N : ℝ) ^ 2) * (N : ℝ) ^ δ * M := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      dsimp [M]
      linarith [le_abs_self (∫ v : ℝ, AFEWeight.envelope 4 v * (1 + |v|))]
    _ = _ := by ring

/-- A common cutoff gives a bounded error for the genuine pole-cancelled zeta series. -/
theorem exists_uniform_tail {θ : ℝ} (hθ : 0 < θ) (hθmax : θ ≤ 1 / 4) :
    ∃ E : ℝ, 0 < E ∧ ∀ t Q : ℝ, 1 ≤ Q → 1 + |t| ≤ Q →
      ‖ZetaAFESeries.weightedSeries t -
        ZetaAFESeries.smoothPolynomial t (truncationLength θ Q)‖ ≤ E := by
  obtain ⟨E, hE, hb⟩ := ZetaAFESeries.exists_weightedSeries_tail
    (truncationShift θ) (truncationShift_pos θ)
  refine ⟨E, hE, ?_⟩
  intro t Q hQ ht
  calc
    _ ≤ E * (1 + |t|) ^ truncationShift θ *
        (truncationLength θ Q : ℝ) ^ ((1 / 2 : ℝ) - 2 * truncationShift θ) :=
      hb t _ (truncationLength_pos hθ hQ)
    _ ≤ E * Q ^ truncationShift θ *
        (truncationLength θ Q : ℝ) ^ ((1 / 2 : ℝ) - 2 * truncationShift θ) :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ht _) hE.le)
        (Real.rpow_nonneg (Nat.cast_nonneg _) _)
    _ = E * (Q ^ truncationShift θ *
        (truncationLength θ Q : ℝ) ^ ((1 / 2 : ℝ) - 2 * truncationShift θ)) := mul_assoc _ _ _
    _ ≤ E * 1 := mul_le_mul_of_nonneg_left (chosen_tail_factor_le_one hθ hθmax hQ) hE.le
    _ = E := mul_one _

/-- The small positive line yields a fourth-power majorant uniformly below a fixed height. -/
theorem exists_smooth_fourth_bound (δ : ℝ) (hδ : 0 < δ) (hδ' : δ ≤ 1 / 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ (t Q : ℝ) (N : ℕ), 1 ≤ Q → 1 + |t| ≤ Q →
      ‖ZetaAFESeries.smoothPolynomial t N‖ ^ 4 ≤ C * Q ^ (2 * δ) * majorant δ N t := by
  obtain ⟨C, hC, hb⟩ := SmoothZetaPolynomial.exists_smoothPolynomial_domination δ hδ hδ'
  let A : ℝ := |∫ v : ℝ, AFEWeight.envelope 4 v| + 1
  have hA : 0 < A := by dsimp [A]; positivity
  refine ⟨C ^ 4 * A ^ 3, by positivity, ?_⟩
  intro t Q N hQ ht
  have hz : ‖ZetaAFESeries.smoothPolynomial t N‖ ≤ (C * Q ^ (δ / 2)) *
      ∫ v : ℝ, AFEWeight.envelope 4 v *
        ‖polynomial N (SmoothAFEPolynomial.coefficient δ) (1 : DirichletCharacter ℂ 1) (t + v)‖ := by
    apply (hb t N).trans
    apply mul_le_mul_of_nonneg_right _ (integral_nonneg fun v =>
      mul_nonneg (AFEWeight.envelope_nonneg 4 v) (norm_nonneg _))
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (by positivity) ht (by linarith)) hC.le
  have h := fourth_le_of_weighted_norm N (SmoothAFEPolynomial.coefficient δ)
    (1 : DirichletCharacter ℂ 1) t (AFEWeight.envelope 4)
    (by unfold AFEWeight.envelope; fun_prop) (AFEWeight.integrable_envelope 4)
    (AFEWeight.envelope_nonneg 4) A (C * Q ^ (δ / 2)) hA (by positivity)
    (by dsimp [A]; linarith [le_abs_self (∫ v : ℝ, AFEWeight.envelope 4 v)]) _ hz
  have hp : (Q ^ (δ / 2)) ^ 4 = Q ^ (2 * δ) := by
    rw [← Real.rpow_mul_natCast (by linarith : 0 ≤ Q)]
    congr 1
    ring
  simpa only [mul_pow, hp, majorant, mul_assoc, mul_left_comm, mul_comm] using h

/-- Average the genuine two-series zeta identity under integrable finite-piece majorants. -/
theorem integral_fourth_le (δ T : ℝ) (hT : 0 ≤ T) (N : ℕ) (B E : ℝ)
    (hB : 0 ≤ B) (_hE : 0 ≤ E)
    (hsmooth : ∀ t ∈ Set.Icc (-T) T,
      ‖ZetaAFESeries.smoothPolynomial t N‖ ^ 4 ≤ B * majorant δ N t)
    (htail : ∀ t ∈ Set.Icc (-T) T,
      ‖ZetaAFESeries.weightedSeries t - ZetaAFESeries.smoothPolynomial t N‖ ≤ E) :
    (∫ t in -T..T, ‖riemannZeta (CompletedKernel.centralPoint t)‖ ^ 4) ≤
      54 * B * (∫ t in -T..T, majorant δ N t) + 54 * T * (2 * E) ^ 4 := by
  classical
  let : Unique {x : Unit // True} :=
    { default := ⟨(), trivial⟩
      uniq := fun x => Subtype.ext (Subsingleton.elim _ _) }
  have hpoint (t : ℝ) (ht : t ∈ Set.Icc (-T) T) :
      ‖riemannZeta (CompletedKernel.centralPoint t)‖ ^ 4 ≤
        (27 * B) * (majorant δ N t + majorant δ N (-t)) + 27 * (2 * E) ^ 4 := by
    have hnt : -t ∈ Set.Icc (-T) T := ⟨by linarith [ht.2], by linarith [ht.1]⟩
    have hpiece (u : ℝ) (hu : u ∈ Set.Icc (-T) T) :
        ‖ZetaAFESeries.weightedSeries u‖ ≤ ‖ZetaAFESeries.smoothPolynomial u N‖ + E := by
      have h := norm_add_le (ZetaAFESeries.weightedSeries u - ZetaAFESeries.smoothPolynomial u N)
        (ZetaAFESeries.smoothPolynomial u N)
      rw [sub_add_cancel] at h
      linarith [htail u hu]
    have hz : ‖riemannZeta (CompletedKernel.centralPoint t)‖ ≤
        ‖ZetaAFESeries.smoothPolynomial t N‖ + ‖ZetaAFESeries.smoothPolynomial (-t) N‖ + 2 * E := by
      linarith [ZetaAFESeries.norm_zeta_le_two_series t, hpiece t ht, hpiece (-t) hnt]
    have hp := (pow_le_pow_left₀ (norm_nonneg _) hz 4).trans
      (AFEPrimitiveFourth.fourth_add_three_le
        ‖ZetaAFESeries.smoothPolynomial t N‖ ‖ZetaAFESeries.smoothPolynomial (-t) N‖ (2 * E))
    nlinarith [hsmooth t ht, hsmooth (-t) hnt]
  have h := AFEPrimitiveFourth.family_fourth_transfer (α := Unit) (fun _ => True)
    Subtype.val Subtype.val_injective T hT (fun _ => majorant δ N)
    (fun _ => majorant_nonneg δ N) (fun _ => integrable_majorant δ N T hT)
    (27 * B) (27 * (2 * E) ^ 4) (by positivity) (by positivity)
    (fun _ t => riemannZeta (CompletedKernel.centralPoint t)) (fun _ => hpoint)
  simp only [Fintype.sum_unique, Fintype.card_unique, Nat.cast_one, one_mul] at h
  exact h.trans_eq (by ring)

/-- The classical zeta fourth moment, proved from the genuine pole-cancelled AFE. -/
theorem zetaFourthBound : FourthMomentLift.ZetaFourthBound := by
  intro ε hε
  let θ := lossParameter ε
  have hθ : 0 < θ := lossParameter_pos hε
  have hθmax : θ ≤ 1 / 4 := lossParameter_le_quarter ε
  obtain ⟨C, hC, hsmooth⟩ := exists_smooth_fourth_bound θ hθ (by linarith)
  obtain ⟨M, hM, hmoment⟩ := exists_majorant_moment θ hθ
  obtain ⟨E, hE, htail⟩ := exists_uniform_tail hθ hθmax
  refine ⟨54 * C * M * (5 * (2 : ℝ) ^ θ) * (2 : ℝ) ^ (1 + ε) + 54 * (2 * E) ^ 4,
    by positivity, ?_⟩
  intro T hT
  let Q : ℝ := 2 * T
  let N : ℕ := truncationLength θ Q
  have hQ : 1 ≤ Q := by dsimp [Q]; linarith
  have hN : 1 ≤ N := truncationLength_pos hθ hQ
  have htQ (t : ℝ) (ht : t ∈ Set.Icc (-T) T) : 1 + |t| ≤ Q := by
    have hab : |t| ≤ T := abs_le.mpr ht
    dsimp [Q]
    linarith
  have hs (t : ℝ) (ht : t ∈ Set.Icc (-T) T) :
      ‖ZetaAFESeries.smoothPolynomial t N‖ ^ 4 ≤ C * Q ^ (2 * θ) * majorant θ N t :=
    hsmooth t Q N hQ (htQ t ht)
  have he (t : ℝ) (ht : t ∈ Set.Icc (-T) T) :
      ‖ZetaAFESeries.weightedSeries t - ZetaAFESeries.smoothPolynomial t N‖ ≤ E :=
    htail t Q hQ (htQ t ht)
  have havg := integral_fourth_le θ T (by linarith) N (C * Q ^ (2 * θ)) E
    (by positivity) hE.le hs he
  have hm : (∫ t in -T..T, majorant θ N t) ≤ M * (Q + (N : ℝ) ^ 2) * (N : ℝ) ^ θ := by
    apply (hmoment N hN T hT).trans
    apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg (Nat.cast_nonneg _) _)
    apply mul_le_mul_of_nonneg_left _ hM.le
    dsimp [Q]
    linarith
  have hfactor : Q ^ (2 * θ) * (Q + (N : ℝ) ^ 2) * (N : ℝ) ^ θ ≤
      (5 * (2 : ℝ) ^ θ) * Q ^ (1 + ε) := finite_moment_factor_le_epsilon hε hQ
  have hTpow : T ≤ T ^ (1 + ε) := by
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le hT (show (1 : ℝ) ≤ 1 + ε by linarith)
  change (∫ t in -T..T, ‖riemannZeta (CompletedKernel.centralPoint t)‖ ^ 4) ≤ _
  calc
    _ ≤ 54 * (C * Q ^ (2 * θ)) * (∫ t in -T..T, majorant θ N t) +
        54 * T * (2 * E) ^ 4 := havg
    _ ≤ 54 * (C * Q ^ (2 * θ)) * (M * (Q + (N : ℝ) ^ 2) * (N : ℝ) ^ θ) +
        54 * T * (2 * E) ^ 4 := by
      exact add_le_add (mul_le_mul_of_nonneg_left hm
        (show 0 ≤ 54 * (C * Q ^ (2 * θ)) by positivity)) le_rfl
    _ = (54 * C * M) * (Q ^ (2 * θ) * (Q + (N : ℝ) ^ 2) * (N : ℝ) ^ θ) +
        54 * T * (2 * E) ^ 4 := by ring
    _ ≤ (54 * C * M) * ((5 * (2 : ℝ) ^ θ) * Q ^ (1 + ε)) +
        54 * T * (2 * E) ^ 4 := by
      exact add_le_add (mul_le_mul_of_nonneg_left hfactor
        (show 0 ≤ 54 * C * M by positivity)) le_rfl
    _ ≤ (54 * C * M) * ((5 * (2 : ℝ) ^ θ) * Q ^ (1 + ε)) +
        54 * T ^ (1 + ε) * (2 * E) ^ 4 := by
      gcongr
    _ = _ := by
      dsimp [Q]
      rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) (by linarith : 0 ≤ T)]
      ring

end DirichletWeylBound.ZetaFourthMoment
