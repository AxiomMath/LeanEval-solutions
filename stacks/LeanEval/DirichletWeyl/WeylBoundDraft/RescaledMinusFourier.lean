module

public import LeanEval.DirichletWeyl.WeylBoundDraft.RescaledMinusJets
public import LeanEval.DirichletWeyl.WeylBoundDraft.DyadicFourierRescale
public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.RescaledMinusFourier

open Complex MeasureTheory Set Filter CoupledPoissonWeight RescaledMinusJets
open scoped Topology ContDiff FourierTransform

/-- L1 bounds on all spatial derivatives preserve every parameter exponent. -/
theorem exists_integral_jet_bound (k : ℕ) (A : ℝ) (hA : 0 < A) : ∃ C : ℝ, 0 < C ∧
    ∀ (q : ℕ) (χ : DirichletCharacter ℂ q) (T Y₁ Y₂ X : ℝ),
    1 ≤ T → 0 < Y₁ → 0 < Y₂ → 1 ≤ X →
      (∫ u : Space, ‖iteratedFDeriv ℝ k (unitKernel χ T Y₁ Y₂ X) u‖) ≤
        C*T^3*(1+X*T)^k*(1+X/T)^(-A) := by
  obtain ⟨C,hC,hb⟩ := exists_unitKernel_jet_decay k A hA
  let V : ℝ := (volume (tsupport DyadicRescale.profile)).toReal
  have hV : 0 ≤ V := ENNReal.toReal_nonneg
  refine ⟨(V+1)*C,by positivity,?_⟩
  intro q χ T Y₁ Y₂ X hT hY₁ hY₂ hX
  have hT0 : 0 < T := by linarith
  have hX0 : 0 < X := by linarith
  let f := unitSchwartz χ hT hY₁ hY₂ hX
  have hi : Integrable (fun u : Space => ‖iteratedFDeriv ℝ k (unitKernel χ T Y₁ Y₂ X) u‖) := by
    change Integrable (fun u : Space => ‖iteratedFDeriv ℝ k (f : Space → ℂ) u‖)
    simpa using SchwartzMap.integrable_pow_mul_iteratedFDeriv volume f 0 k
  have hK : IsCompact (tsupport DyadicRescale.profile) := DyadicRescale.compact_profile
  calc
    _ = ∫ u in tsupport DyadicRescale.profile, ‖iteratedFDeriv ℝ k (unitKernel χ T Y₁ Y₂ X) u‖ :=
      (setIntegral_eq_integral_of_forall_compl_eq_zero (fun u hu => by
        rw [unitKernel_deriv_zero χ T Y₁ Y₂ X k hu,norm_zero])).symm
    _ ≤ ∫ _u : Space in tsupport DyadicRescale.profile, C*T^3*(1+X*T)^k*(1+X/T)^(-A) := by
      apply setIntegral_mono_on hi.integrableOn (integrableOn_const hK.measure_lt_top.ne) hK.measurableSet
      intro u _
      exact hb q χ T Y₁ Y₂ X hT hY₁ hY₂ hX u
    _ = V*(C*T^3*(1+X*T)^k*(1+X/T)^(-A)) := by rw [setIntegral_const,smul_eq_mul]; rfl
    _ ≤ _ := by nlinarith [mul_nonneg (show 0 ≤ C*T^3*(1+X*T)^k*(1+X/T)^(-A) by positivity) zero_le_one]

/-- Arbitrary polynomial Fourier decay, with its exact derivative scale. -/
theorem exists_fourier_power_bound (n : ℕ) (A : ℝ) (hA : 0 < A) : ∃ C : ℝ, 0 < C ∧
    ∀ (q : ℕ) (χ : DirichletCharacter ℂ q) (T Y₁ Y₂ X : ℝ),
    1 ≤ T → 0 < Y₁ → 0 < Y₂ → 1 ≤ X → ∀ ξ : Space,
      ‖ξ‖^n * ‖𝓕 (unitKernel χ T Y₁ Y₂ X) ξ‖ ≤
        C*T^3*(1+X*T)^n*(1+X/T)^(-A) := by
  choose C hC hb using (fun k => exists_integral_jet_bound k A hA)
  let D : ℝ := ∑ i ∈ Finset.range (n+1), C i
  have hD : 0 < D := by
    apply Finset.sum_pos
    · intro i _; exact hC i
    · exact ⟨0,Finset.mem_range.mpr (by omega)⟩
  refine ⟨2^n*D,by positivity,?_⟩
  intro q χ T Y₁ Y₂ X hT hY₁ hY₂ hX ξ
  have hT0 : 0 < T := by linarith
  have hX0 : 0 < X := by linarith
  have hP : 1 ≤ 1+X*T := by nlinarith
  let f := unitSchwartz χ hT hY₁ hY₂ hX
  have h := Real.pow_mul_norm_iteratedFDeriv_fourier_le (N := ⊤) (K := ⊤)
    (f.smooth ⊤) (fun k i _ _ => SchwartzMap.integrable_pow_mul_iteratedFDeriv volume f k i)
    (k := 0) (n := n) le_top le_top ξ
  have hp : ‖ξ‖^n*‖𝓕 (unitKernel χ T Y₁ Y₂ X) ξ‖ ≤
      2^n * ∑ i ∈ Finset.range (n+1), ∫ u : Space, ‖iteratedFDeriv ℝ i (unitKernel χ T Y₁ Y₂ X) u‖ := by
    change ‖ξ‖^n*‖𝓕 (f : Space → ℂ) ξ‖ ≤
      2^n * ∑ i ∈ Finset.range (n+1), ∫ u : Space, ‖iteratedFDeriv ℝ i (f : Space → ℂ) u‖
    simp only [norm_iteratedFDeriv_zero,pow_zero,one_mul,Nat.cast_zero,mul_zero,zero_add,
      Finset.range_one,Finset.singleton_product,Finset.sum_map,Function.Embedding.sectR_apply] at h
    exact h
  apply hp.trans
  calc
    _ ≤ 2^n * ∑ i ∈ Finset.range (n+1), C i*T^3*(1+X*T)^n*(1+X/T)^(-A) := by
      gcongr with i hi
      exact (hb i q χ T Y₁ Y₂ X hT hY₁ hY₂ hX).trans (by
        have hi' := Finset.mem_range.mp hi
        have hci := (hC i).le
        gcongr
        omega)
    _ = _ := by rw [← Finset.sum_mul,← Finset.sum_mul,← Finset.sum_mul]; dsimp [D]; ring

/-- Combining the zero-order and polynomial bounds introduces the natural frequency scale. -/
theorem scaled_weight_bound (n : ℕ) {P r F L D₀ Dₙ : ℝ} (hP : 0 < P) (hr : 0 ≤ r)
    (hF : 0 ≤ F) (hL : 0 ≤ L) (hD₀ : 0 ≤ D₀) (hDₙ : 0 ≤ Dₙ)
    (hzero : F ≤ D₀*L) (hpow : r^n*F ≤ Dₙ*L*P^n) :
    (1+r/P)^n*F ≤ (2^n*(D₀+Dₙ))*L := by
  by_cases hsmall : r ≤ P
  · have hrP : r/P ≤ 1 := (div_le_one hP).mpr hsmall
    calc
      _ ≤ 2^n*F := by gcongr; linarith
      _ ≤ 2^n*(D₀*L) := mul_le_mul_of_nonneg_left hzero (by positivity)
      _ ≤ _ := by nlinarith [mul_nonneg (pow_nonneg (by norm_num : (0:ℝ)≤2) n) (mul_nonneg hDₙ hL)]
  · have hrP : 1 ≤ r/P := (le_div_iff₀ hP).mpr (by linarith)
    calc
      _ ≤ (2*(r/P))^n*F := by gcongr; linarith
      _ = (2^n/P^n)*(r^n*F) := by rw [mul_pow,div_pow]; ring
      _ ≤ (2^n/P^n)*(Dₙ*L*P^n) := mul_le_mul_of_nonneg_left hpow (by positivity)
      _ = 2^n*Dₙ*L := by field_simp
      _ ≤ _ := by nlinarith [mul_nonneg (pow_nonneg (by norm_num : (0:ℝ)≤2) n) (mul_nonneg hD₀ hL)]

/-- Uniform arbitrary Fourier decay at the actual frequency scale 1+X*T. -/
theorem exists_unit_fourier_bound (A : ℝ) (hA : 0 < A) (B : ℝ) (_hB : 0 < B) :
    ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) (χ : DirichletCharacter ℂ q) (T Y₁ Y₂ X : ℝ),
    1 ≤ T → 0 < Y₁ → 0 < Y₂ → 1 ≤ X → ∀ ξ : Space,
      ‖𝓕 (unitKernel χ T Y₁ Y₂ X) ξ‖ ≤
        C*T^3*(1+X/T)^(-A)*(1+‖ξ‖/(1+X*T))^(-B) := by
  obtain ⟨n,hn⟩ := exists_nat_ge B
  obtain ⟨C₀,hC₀,hzero⟩ := exists_fourier_power_bound 0 A hA
  obtain ⟨Cₙ,hCₙ,hpow⟩ := exists_fourier_power_bound n A hA
  refine ⟨2^n*(C₀+Cₙ),by positivity,?_⟩
  intro q χ T Y₁ Y₂ X hT hY₁ hY₂ hX ξ
  have hT0 : 0 < T := by linarith
  have hX0 : 0 < X := by linarith
  let L : ℝ := T^3*(1+X/T)^(-A)
  have hL : 0 ≤ L := by dsimp [L]; positivity
  have hP : 0 < 1+X*T := by positivity
  have hz : ‖𝓕 (unitKernel χ T Y₁ Y₂ X) ξ‖ ≤ C₀*L := by
    simpa [L,mul_assoc] using hzero q χ T Y₁ Y₂ X hT hY₁ hY₂ hX ξ
  have hp : ‖ξ‖^n*‖𝓕 (unitKernel χ T Y₁ Y₂ X) ξ‖ ≤ Cₙ*L*(1+X*T)^n := by
    convert hpow q χ T Y₁ Y₂ X hT hY₁ hY₂ hX ξ using 1
    dsimp [L]
    ring
  have hb := scaled_weight_bound n hP (norm_nonneg ξ) (norm_nonneg _) hL hC₀.le hCₙ.le hz hp
  have hbase : 0 < 1+‖ξ‖/(1+X*T) := by positivity
  calc
    _ ≤ (2^n*(C₀+Cₙ))*L/(1+‖ξ‖/(1+X*T))^n := by
      apply (le_div_iff₀ (pow_pos hbase n)).mpr
      simpa only [mul_comm] using hb
    _ = (2^n*(C₀+Cₙ))*T^3*(1+X/T)^(-A)*(1+‖ξ‖/(1+X*T))^(-(n:ℝ)) := by
      rw [Real.rpow_neg hbase.le,Real.rpow_natCast]
      dsimp [L]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le
      (le_add_of_nonneg_right (by positivity)) (by linarith)) (by positivity)

/-- The true normalized minus kernel has scale-explicit anisotropic Fourier tails. -/
theorem exists_normalized_minus_fourier_bound (A : ℝ) (hA : 0 < A) (B : ℝ) (hB : 0 < B) :
    ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (T d c : ℝ)
      (n : DyadicSeries.Scale), 1 ≤ T → 0 < d → 0 < c →
      1 ≤ NormalizedMinusEstimate.argumentScale n c → ∀ ξ : Space,
      ‖𝓕 (NormalizedDyadicWeight.minus χ T d c n) ξ‖ ≤
        C*Real.sqrt (NormalizedMinusEstimate.volumeScale n)*T^3*
          (1+NormalizedMinusEstimate.argumentScale n c/T)^(-A)*
          (1+‖DyadicRescale.scale n ξ‖/(1+NormalizedMinusEstimate.argumentScale n c*T))^(-B) := by
  obtain ⟨C,hC,hb⟩ := exists_unit_fourier_bound A hA B hB
  refine ⟨C,hC,?_⟩
  intro q _ χ T d c n hT hd _hc hX ξ
  have hq : (0:ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have hY₁ : 0 < DyadicRescale.firstScale q n := div_pos (DyadicPoisson.scales_pos n 0) hq
  have hY₂ : 0 < DyadicRescale.secondScale q d n := by
    unfold DyadicRescale.secondScale
    exact div_pos (mul_pos (mul_pos (pow_pos hd 2) (DyadicPoisson.scales_pos n 1))
      (DyadicPoisson.scales_pos n 2)) (pow_pos hq 2)
  rw [DyadicFourierRescale.fourier_normalized_minus,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _)]
  have h := mul_le_mul_of_nonneg_left
    (hb q χ T _ _ _ hT hY₁ hY₂ hX (DyadicRescale.scale n ξ))
    (Real.sqrt_nonneg (NormalizedMinusEstimate.volumeScale n))
  refine (le_of_eq rfl).trans (h.trans_eq ?_)
  ring

/-- Joint Fourier decay with exponent 3B gives a product of three coordinate decay factors. -/
theorem joint_decay_le_product (ξ : Space) {P B : ℝ} (hP : 0 < P) (hB : 0 < B) :
    (1+‖ξ‖/P)^(-(3*B)) ≤ ∏ i : Fin 3, (1+|ξ i|/P)^(-B) := by
  have hbase : 0 < 1+‖ξ‖/P := by positivity
  have hc (i : Fin 3) : (1+‖ξ‖/P)^(-B) ≤ (1+|ξ i|/P)^(-B) := by
    apply Real.rpow_le_rpow_of_nonpos (by positivity) _ (by linarith)
    have hi : |ξ i| ≤ ‖ξ‖ := by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le ξ i
    gcongr
  have he : (1+‖ξ‖/P)^(-(3*B)) = ((1+‖ξ‖/P)^(-B))^3 := by
    rw [← Real.rpow_natCast,← Real.rpow_mul hbase.le]
    congr 1
    ring
  rw [he,Fin.prod_univ_three]
  calc
    _ = (1+‖ξ‖/P)^(-B)*(1+‖ξ‖/P)^(-B)*(1+‖ξ‖/P)^(-B) := by ring
    _ ≤ _ := mul_le_mul (mul_le_mul (hc 0) (hc 1) (by positivity) (by positivity))
      (hc 2) (by positivity) (by positivity)

/-- Product-coordinate form for the genuine anisotropically scaled normalized kernel. -/
theorem exists_normalized_minus_product_bound (A : ℝ) (hA : 0 < A) (B : ℝ) (hB : 0 < B) :
    ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (T d c : ℝ)
      (n : DyadicSeries.Scale), 1 ≤ T → 0 < d → 0 < c →
      1 ≤ NormalizedMinusEstimate.argumentScale n c → ∀ ξ : Space,
      ‖𝓕 (NormalizedDyadicWeight.minus χ T d c n) ξ‖ ≤
        C*Real.sqrt (NormalizedMinusEstimate.volumeScale n)*T^3*
          (1+NormalizedMinusEstimate.argumentScale n c/T)^(-A)*
          ∏ i : Fin 3, (1+DyadicPoisson.scales n i*|ξ i|/
            (1+NormalizedMinusEstimate.argumentScale n c*T))^(-B) := by
  obtain ⟨C,hC,hb⟩ := exists_normalized_minus_fourier_bound A hA (3*B) (by positivity)
  refine ⟨C,hC,?_⟩
  intro q _ χ T d c n hT hd hc hX ξ
  have hT0 : 0 < T := by linarith
  have hX0 : 0 < NormalizedMinusEstimate.argumentScale n c := by linarith
  apply (hb q χ T d c n hT hd hc hX ξ).trans
  have he := joint_decay_le_product (DyadicRescale.scale n ξ)
    (show 0 < 1+NormalizedMinusEstimate.argumentScale n c*T by positivity) hB
  have hp : (∏ i : Fin 3, (1+|(DyadicRescale.scale n ξ) i|/
      (1+NormalizedMinusEstimate.argumentScale n c*T))^(-B)) =
      ∏ i : Fin 3, (1+DyadicPoisson.scales n i*|ξ i|/
        (1+NormalizedMinusEstimate.argumentScale n c*T))^(-B) := by
    apply Finset.prod_congr rfl
    intro i _
    rw [DyadicRescale.scale_apply,abs_mul,abs_of_pos (DyadicPoisson.scales_pos n i)]
  rw [hp] at he
  exact mul_le_mul_of_nonneg_left he (by positivity)

/-- Direct Poisson-lattice consumer, with exactly a_i=N_i/(c*(1+X*T)). -/
theorem exists_normalized_minus_lattice_bound (A : ℝ) (hA : 0 < A) (B : ℝ) (hB : 0 < B) :
    ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (T d c : ℝ)
      (n : DyadicSeries.Scale), 1 ≤ T → 0 < d → 0 < c →
      1 ≤ NormalizedMinusEstimate.argumentScale n c → ∀ m : Fin 3 → ℤ,
      ‖𝓕 (NormalizedDyadicWeight.minus χ T d c n) (MultidimensionalPoisson.latticePoint 3 c⁻¹ m)‖ ≤
        C*Real.sqrt (NormalizedMinusEstimate.volumeScale n)*T^3*
          (1+NormalizedMinusEstimate.argumentScale n c/T)^(-A)*
          ∏ i : Fin 3, (1+(DyadicPoisson.scales n i/
            (c*(1+NormalizedMinusEstimate.argumentScale n c*T)))*|(m i : ℝ)|)^(-B) := by
  obtain ⟨C,hC,hb⟩ := exists_normalized_minus_product_bound A hA B hB
  refine ⟨C,hC,?_⟩
  intro q _ χ T d c n hT hd hc hX m
  apply (hb q χ T d c n hT hd hc hX (MultidimensionalPoisson.latticePoint 3 c⁻¹ m)).trans_eq
  congr 1
  apply Finset.prod_congr rfl
  intro i _
  rw [MultidimensionalPoisson.latticePoint_apply,abs_mul,abs_inv,abs_of_pos hc]
  congr 2
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

/-- The inverse-square product used by the absolutely convergent gcd-weighted zero-mode sum. -/
theorem exists_normalized_minus_lattice_square_bound (A : ℝ) (hA : 0 < A) :
    ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (T d c : ℝ)
      (n : DyadicSeries.Scale), 1 ≤ T → 0 < d → 0 < c →
      1 ≤ NormalizedMinusEstimate.argumentScale n c → ∀ m : Fin 3 → ℤ,
      ‖𝓕 (NormalizedDyadicWeight.minus χ T d c n) (MultidimensionalPoisson.latticePoint 3 c⁻¹ m)‖ ≤
        C*Real.sqrt (NormalizedMinusEstimate.volumeScale n)*T^3*
          (1+NormalizedMinusEstimate.argumentScale n c/T)^(-A)*
          ∏ i : Fin 3, (1+(DyadicPoisson.scales n i/
            (c*(1+NormalizedMinusEstimate.argumentScale n c*T)))*|(m i : ℝ)|)⁻¹^2 := by
  obtain ⟨C,hC,hb⟩ := exists_normalized_minus_lattice_bound A hA 2 (by norm_num)
  refine ⟨C,hC,?_⟩
  intro q _ χ T d c n hT hd hc hX m
  apply (hb q χ T d c n hT hd hc hX m).trans_eq
  congr 1
  apply Finset.prod_congr rfl
  intro i _
  have hT0 : 0 < T := by linarith
  have hX0 : 0 < NormalizedMinusEstimate.argumentScale n c := by linarith
  have hN := DyadicPoisson.scales_pos n i
  rw [Real.rpow_neg (by positivity : 0 ≤ 1+(DyadicPoisson.scales n i/
    (c*(1+NormalizedMinusEstimate.argumentScale n c*T)))*|(m i : ℝ)|)]
  norm_num only [Real.rpow_ofNat]
  rw [inv_pow]

end DirichletWeylBound.RescaledMinusFourier
