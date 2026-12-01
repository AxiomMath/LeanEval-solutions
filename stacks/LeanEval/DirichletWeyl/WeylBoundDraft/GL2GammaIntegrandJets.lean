module

public import LeanEval.DirichletWeyl.WeylBoundDraft.GL2GammaSpectralLogJets

set_option maxSynthPendingDepth 3

@[expose] public section

namespace DirichletWeylBound.GL2GammaDerivative

open Complex Finset

noncomputable def logJetConstant (n : ℕ) : ℝ :=
  (32*4^n*((n+1).factorial : ℝ))*2^(n+1)

lemma logJetConstant_pos (n : ℕ) : 0 < logJetConstant n := by
  unfold logJetConstant
  positivity

lemma contDiff_spectralLog {q : ℕ} (χ : DirichletCharacter ℂ q)
    (n : ℕ) {s : ℂ} (hs : -(1/2 : ℝ) < s.re) : ContDiff ℝ n (spectralLog χ s) := by
  rw [contDiff_iff_contDiffAt]
  intro t
  have hp := contDiffAt_spectral_difference χ n t hs
  have hm : ContDiffAt ℝ n (fun u : ℝ => difference χ (AFEWeight.criticalPoint (-u)) s) t :=
    (contDiffAt_spectral_difference χ n (-t) hs).comp t (by fun_prop)
  change ContDiffAt ℝ n (fun u : ℝ => I *
    (difference χ (AFEWeight.criticalPoint u) s - difference χ (AFEWeight.criticalPoint (-u)) s)) t
  exact contDiffAt_const.mul (hp.sub hm)

/-- Smoothness of the actual integrand follows from its exact logarithmic derivative identity. -/
lemma contDiff_scaledIntegrand {q : ℕ} (χ : DirichletCharacter ℂ q)
    (n j k : ℕ) (y : ℝ) {s : ℂ} (hs : -(1/2 : ℝ) < s.re) :
    ContDiff ℝ n (fun t : ℝ => GL2AFEWeightDerivative.multiplier k s *
      GL2AFEWeight.integrand χ j t y s) := by
  let f : ℝ → ℂ := fun t => GL2AFEWeightDerivative.multiplier k s * GL2AFEWeight.integrand χ j t y s
  have hf : Differentiable ℝ f := fun t => (hasDerivAt_scaledIntegrand_real χ j k t y hs).differentiableAt
  have he : deriv f = fun t => (j : ℂ) * (f t * spectralLog χ s t) := by
    funext t
    rw [deriv_scaledIntegrand_eq_spectralLog χ j k t y hs]
    ring
  change ContDiff ℝ n f
  induction n with
  | zero => exact contDiff_zero.mpr hf.continuous
  | succ n ih =>
    rw [Nat.cast_add_one, contDiff_succ_iff_deriv]
    refine ⟨hf, by simp, ?_⟩
    rw [he]
    exact contDiff_const.mul (ih.mul (contDiff_spectralLog χ n hs))

/-- Full relative spectral jet saving for the original GL₂ Mellin integrand on its central region. -/
theorem exists_scaledIntegrand_jet_bound (n j k : ℕ) : ∃ C : ℝ, 0 < C ∧
    ∀ (q : ℕ) (χ : DirichletCharacter ℂ q) (t y : ℝ) (s : ℂ),
      4 ≤ |t| → -(1/4 : ℝ) ≤ s.re → |s.im| ≤ |t|/4 →
      ‖iteratedDeriv n (fun u : ℝ => GL2AFEWeightDerivative.multiplier k s *
        GL2AFEWeight.integrand χ j u y s) t‖ ≤
      C*(1+‖s‖)^n/|t|^n *
        ‖GL2AFEWeightDerivative.multiplier k s * GL2AFEWeight.integrand χ j t y s‖ := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero =>
      refine ⟨1, by norm_num, ?_⟩
      intros
      simp
    | succ n =>
      have hprev : ∀ m : ℕ, m ≤ n → ∃ C : ℝ, 0 < C ∧
          ∀ (q : ℕ) (χ : DirichletCharacter ℂ q) (t y : ℝ) (s : ℂ),
          4 ≤ |t| → -(1/4 : ℝ) ≤ s.re → |s.im| ≤ |t|/4 →
          ‖iteratedDeriv m (fun u : ℝ => GL2AFEWeightDerivative.multiplier k s *
            GL2AFEWeight.integrand χ j u y s) t‖ ≤
          C*(1+‖s‖)^m/|t|^m *
            ‖GL2AFEWeightDerivative.multiplier k s * GL2AFEWeight.integrand χ j t y s‖ :=
        fun m hm => ih m (by omega)
      choose C hC hbound using hprev
      let coeff (i : ℕ) : ℝ := (n.choose i : ℝ)*(j : ℝ)*C (n-i) (Nat.sub_le n i)*logJetConstant i
      have hcoeff (i : ℕ) : 0 ≤ coeff i := by
        have hc := hC (n-i) (Nat.sub_le n i)
        have hk := logJetConstant_pos i
        dsimp [coeff]
        positivity
      let D : ℝ := 1 + ∑ i ∈ range (n+1), coeff i
      have hD : 0 < D := by
        have hh := sum_nonneg (fun i (_hi : i ∈ range (n+1)) => hcoeff i)
        dsimp [D]
        linarith
      refine ⟨D,hD,?_⟩
      intro q χ t y s ht hs hsi
      let f : ℝ → ℂ := fun u => GL2AFEWeightDerivative.multiplier k s * GL2AFEWeight.integrand χ j u y s
      have hsh : -(1/2 : ℝ) < s.re := by linarith
      have hf : ContDiffAt ℝ n f t := (contDiff_scaledIntegrand χ n j k y hsh).contDiffAt
      have hL : ContDiffAt ℝ n (spectralLog χ s) t := (contDiff_spectralLog χ n hsh).contDiffAt
      have he : deriv f = fun u => (j : ℂ)*(spectralLog χ s u * f u) := by
        funext u
        rw [deriv_scaledIntegrand_eq_spectralLog χ j k u y hsh]
        ring
      have ht0 : 0 < |t| := by linarith
      have hb : 1 ≤ 1+‖s‖ := by linarith [norm_nonneg s]
      have hterm (i : ℕ) (hi : i ∈ range (n+1)) :
          (j : ℝ)*(n.choose i : ℝ)*‖iteratedDeriv i (spectralLog χ s) t‖*
            ‖iteratedDeriv (n-i) f t‖ ≤
          coeff i * ((1+‖s‖)^(n+1)/|t|^(n+1)*‖f t‖) := by
        have hi0 : i ≤ n := by simpa only [mem_range, Nat.lt_succ_iff] using hi
        have hl : ‖iteratedDeriv i (spectralLog χ s) t‖ ≤ logJetConstant i*‖s‖/|t|^(i+1) :=
          norm_iteratedDeriv_spectralLog χ i ht hs hsi
        have hp : ‖iteratedDeriv (n-i) f t‖ ≤ C (n-i) (Nat.sub_le n i)*(1+‖s‖)^(n-i)/|t|^(n-i)*‖f t‖ :=
          hbound (n-i) (Nat.sub_le n i) q χ t y s ht hs hsi
        have hc := hC (n-i) (Nat.sub_le n i)
        have hk := logJetConstant_pos i
        have hpow : ‖s‖*(1+‖s‖)^(n-i) ≤ (1+‖s‖)^(n+1) := by
          calc
            _ ≤ (1+‖s‖)*(1+‖s‖)^n := mul_le_mul (by linarith)
              (pow_le_pow_right₀ hb (Nat.sub_le n i)) (by positivity) (by positivity)
            _ = _ := by rw [pow_succ]; ring
        have hexp : |t|^(i+1)*|t|^(n-i) = |t|^(n+1) := by
          rw [← pow_add]
          congr 1
          omega
        calc
          _ ≤ (j : ℝ)*(n.choose i : ℝ)*(logJetConstant i*‖s‖/|t|^(i+1))*
              (C (n-i) (Nat.sub_le n i)*(1+‖s‖)^(n-i)/|t|^(n-i)*‖f t‖) := by gcongr
          _ = coeff i * ((‖s‖*(1+‖s‖)^(n-i))/(|t|^(i+1)*|t|^(n-i))*‖f t‖) := by
            dsimp [coeff]
            simp only [div_eq_mul_inv, mul_inv_rev]
            ring
          _ = coeff i * ((‖s‖*(1+‖s‖)^(n-i))/|t|^(n+1)*‖f t‖) := by rw [hexp]
          _ ≤ _ := by gcongr
      change ‖iteratedDeriv (n+1) f t‖ ≤ D*(1+‖s‖)^(n+1)/|t|^(n+1)*‖f t‖
      rw [iteratedDeriv_succ', he, iteratedDeriv_const_mul_field, iteratedDeriv_fun_mul hL hf,
        norm_mul, Complex.norm_natCast]
      calc
        _ ≤ (j : ℝ)*∑ i ∈ range (n+1),
            ‖(n.choose i : ℂ)*iteratedDeriv i (spectralLog χ s) t*iteratedDeriv (n-i) f t‖ := by
          gcongr
          exact norm_sum_le _ _
        _ = ∑ i ∈ range (n+1), (j : ℝ)*(n.choose i : ℝ)*‖iteratedDeriv i (spectralLog χ s) t‖*
            ‖iteratedDeriv (n-i) f t‖ := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro i hi
          simp only [norm_mul, Complex.norm_natCast]
          ring
        _ ≤ ∑ i ∈ range (n+1), coeff i*((1+‖s‖)^(n+1)/|t|^(n+1)*‖f t‖) :=
          Finset.sum_le_sum hterm
        _ = (∑ i ∈ range (n+1), coeff i)*((1+‖s‖)^(n+1)/|t|^(n+1)*‖f t‖) := (Finset.sum_mul _ _ _).symm
        _ ≤ D*((1+‖s‖)^(n+1)/|t|^(n+1)*‖f t‖) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          dsimp [D]
          linarith
        _ = _ := by ring

end DirichletWeylBound.GL2GammaDerivative
