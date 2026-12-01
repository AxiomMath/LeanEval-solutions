module

public import LeanEval.DirichletWeyl.WeylBoundDraft.RescaledPlusJets
public import LeanEval.DirichletWeyl.WeylBoundDraft.RescaledMinusFourier
public import LeanEval.DirichletWeyl.WeylBoundDraft.CoupledPlusInteriorConsumer
public import LeanEval.DirichletWeyl.WeylBoundDraft.DyadicFourierRescale
public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.RescaledPlusFourier

open Complex MeasureTheory Set Filter CoupledPoissonWeight RescaledPlusJets
open scoped Topology ContDiff FourierTransform

/-- L1 bounds on all spatial derivatives preserve every parameter exponent. -/
theorem exists_integral_jet_bound {δ : ℝ} (hδ : 0 < δ) (hδ' : δ < 1/2) (k : ℕ) : ∃ C : ℝ, 0 < C ∧
    ∀ (q : ℕ) (χ : DirichletCharacter ℂ q) (T Y₁ Y₂ X : ℝ),
    1 ≤ T → 0 < Y₁ → 0 < Y₂ → 0 < X →
      (∫ u : Space, ‖iteratedFDeriv ℝ k (unitKernel χ T Y₁ Y₂ X) u‖) ≤
        C*X^(1-2*δ)*T^(1+2*δ)*(T+X)^k := by
  obtain ⟨C,hC,hb⟩ := exists_unitKernel_jet_bound hδ hδ' k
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
    _ ≤ ∫ _u : Space in tsupport DyadicRescale.profile, C*X^(1-2*δ)*T^(1+2*δ)*(T+X)^k := by
      apply setIntegral_mono_on hi.integrableOn (integrableOn_const hK.measure_lt_top.ne) hK.measurableSet
      intro u _
      exact hb q χ T Y₁ Y₂ X hT hY₁ hY₂ hX u
    _ = V*(C*X^(1-2*δ)*T^(1+2*δ)*(T+X)^k) := by rw [setIntegral_const,smul_eq_mul]; rfl
    _ ≤ _ := by nlinarith [mul_nonneg (show 0 ≤ C*X^(1-2*δ)*T^(1+2*δ)*(T+X)^k by positivity) zero_le_one]

/-- Arbitrary polynomial Fourier decay, with its exact derivative scale. -/
theorem exists_fourier_power_bound {δ : ℝ} (hδ : 0 < δ) (hδ' : δ < 1/2) (n : ℕ) : ∃ C : ℝ, 0 < C ∧
    ∀ (q : ℕ) (χ : DirichletCharacter ℂ q) (T Y₁ Y₂ X : ℝ),
    1 ≤ T → 0 < Y₁ → 0 < Y₂ → 0 < X → ∀ ξ : Space,
      ‖ξ‖^n * ‖𝓕 (unitKernel χ T Y₁ Y₂ X) ξ‖ ≤
        C*X^(1-2*δ)*T^(1+2*δ)*(T+X)^n := by
  choose C hC hb using (fun k => exists_integral_jet_bound hδ hδ' k)
  let D : ℝ := ∑ i ∈ Finset.range (n+1), C i
  have hD : 0 < D := by
    apply Finset.sum_pos
    · intro i _; exact hC i
    · exact ⟨0,Finset.mem_range.mpr (by omega)⟩
  refine ⟨2^n*D,by positivity,?_⟩
  intro q χ T Y₁ Y₂ X hT hY₁ hY₂ hX ξ
  have hT0 : 0 < T := by linarith
  have hX0 : 0 < X := by linarith
  have hP : 1 ≤ T+X := by nlinarith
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
    _ ≤ 2^n * ∑ i ∈ Finset.range (n+1), C i*X^(1-2*δ)*T^(1+2*δ)*(T+X)^n := by
      gcongr with i hi
      exact (hb i q χ T Y₁ Y₂ X hT hY₁ hY₂ hX).trans (by
        have hi' := Finset.mem_range.mp hi
        have hci := (hC i).le
        gcongr
        omega)
    _ = _ := by rw [← Finset.sum_mul,← Finset.sum_mul,← Finset.sum_mul]; dsimp [D]; ring

/-- Uniform arbitrary Fourier decay at the actual frequency scale T+X. -/
theorem exists_unit_fourier_bound {δ : ℝ} (hδ : 0 < δ) (hδ' : δ < 1/2) (B : ℝ) (_hB : 0 < B) :
    ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) (χ : DirichletCharacter ℂ q) (T Y₁ Y₂ X : ℝ),
    1 ≤ T → 0 < Y₁ → 0 < Y₂ → 0 < X → ∀ ξ : Space,
      ‖𝓕 (unitKernel χ T Y₁ Y₂ X) ξ‖ ≤
        C*X^(1-2*δ)*T^(1+2*δ)*(1+‖ξ‖/(T+X))^(-B) := by
  obtain ⟨n,hn⟩ := exists_nat_ge B
  obtain ⟨C₀,hC₀,hzero⟩ := exists_fourier_power_bound hδ hδ' 0
  obtain ⟨Cₙ,hCₙ,hpow⟩ := exists_fourier_power_bound hδ hδ' n
  refine ⟨2^n*(C₀+Cₙ),by positivity,?_⟩
  intro q χ T Y₁ Y₂ X hT hY₁ hY₂ hX ξ
  have hT0 : 0 < T := by linarith
  have hX0 : 0 < X := by linarith
  let L : ℝ := X^(1-2*δ)*T^(1+2*δ)
  have hL : 0 ≤ L := by dsimp [L]; positivity
  have hP : 0 < T+X := by positivity
  have hz : ‖𝓕 (unitKernel χ T Y₁ Y₂ X) ξ‖ ≤ C₀*L := by
    simpa [L,mul_assoc] using hzero q χ T Y₁ Y₂ X hT hY₁ hY₂ hX ξ
  have hp : ‖ξ‖^n*‖𝓕 (unitKernel χ T Y₁ Y₂ X) ξ‖ ≤ Cₙ*L*(T+X)^n := by
    convert hpow q χ T Y₁ Y₂ X hT hY₁ hY₂ hX ξ using 1
    dsimp [L]
    ring
  have hb := RescaledMinusFourier.scaled_weight_bound n hP (norm_nonneg ξ) (norm_nonneg _) hL hC₀.le hCₙ.le hz hp
  have hbase : 0 < 1+‖ξ‖/(T+X) := by positivity
  calc
    _ ≤ (2^n*(C₀+Cₙ))*L/(1+‖ξ‖/(T+X))^n := by
      apply (le_div_iff₀ (pow_pos hbase n)).mpr
      simpa only [mul_comm] using hb
    _ = (2^n*(C₀+Cₙ))*X^(1-2*δ)*T^(1+2*δ)*(1+‖ξ‖/(T+X))^(-(n:ℝ)) := by
      rw [Real.rpow_neg hbase.le,Real.rpow_natCast]
      dsimp [L]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le
      (le_add_of_nonneg_right (by positivity)) (by linarith)) (by positivity)

/-- Exact anisotropic Fourier scaling, including the original positive 2i transform factor. -/
lemma fourier_normalized_plus {q : ℕ} (χ : DirichletCharacter ℂ q) (T d c : ℝ)
    (n : DyadicSeries.Scale) (ξ : Space) :
    𝓕 (NormalizedDyadicWeight.plus χ T d c n) ξ =
      ((Real.sqrt (NormalizedMinusEstimate.volumeScale n) : ℂ)/(2*I)) *
        𝓕 (unitKernel χ T (DyadicRescale.firstScale q n) (DyadicRescale.secondScale q d n)
          (NormalizedMinusEstimate.argumentScale n c)) (DyadicRescale.scale n ξ) := by
  rw [DyadicFourierRescale.fourier_scale n]
  have he : (fun u : Space => NormalizedDyadicWeight.plus χ T d c n (DyadicRescale.scale n u)) =
      fun u : Space => ((Real.sqrt (NormalizedMinusEstimate.volumeScale n) : ℂ)⁻¹/(2*I)) •
        unitKernel χ T (DyadicRescale.firstScale q n) (DyadicRescale.secondScale q d n)
          (NormalizedMinusEstimate.argumentScale n c) u := by
    funext u
    have h := CoupledPlusInteriorConsumer.normalized_plus_scale χ T d c n u
    calc
      _ = (((DyadicRescale.profile u/Real.sqrt (NormalizedMinusEstimate.volumeScale n) : ℝ) : ℂ)*
          CoupledPlusInterior.transform χ T (DyadicRescale.firstScale q n*u 0)
            (DyadicRescale.secondScale q d n*(u 1*u 2))
            (4*Real.pi*NormalizedMinusEstimate.argumentScale n c*Real.sqrt (u 0*u 1*u 2)))/(2*I) :=
        (eq_div_iff (by simp : (2*I : ℂ) ≠ 0)).mpr (by simpa only [mul_comm] using h)
      _ = _ := by simp only [unitKernel,smul_eq_mul,div_eq_mul_inv,Complex.ofReal_mul,Complex.ofReal_inv]; ring
  rw [he,DyadicFourierRescale.fourier_const_smul]
  simp only [smul_eq_mul]
  have hs : (NormalizedMinusEstimate.volumeScale n : ℂ) =
      (Real.sqrt (NormalizedMinusEstimate.volumeScale n) : ℂ)^2 := by
    exact_mod_cast (Real.sq_sqrt (NormalizedMinusEstimate.volumeScale_pos n).le).symm
  have hn : (Real.sqrt (NormalizedMinusEstimate.volumeScale n) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr (NormalizedMinusEstimate.volumeScale_pos n)).ne'
  rw [hs]
  field_simp

/-- The genuine normalized plus Fourier transform has uniform anisotropic tails for all X>0. -/
theorem exists_normalized_plus_fourier_bound {δ : ℝ} (hδ : 0 < δ) (hδ' : δ < 1/2)
    (B : ℝ) (hB : 0 < B) :
    ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (T d c : ℝ)
      (n : DyadicSeries.Scale), 1 ≤ T → 0 < d → 0 < c → ∀ ξ : Space,
      ‖𝓕 (NormalizedDyadicWeight.plus χ T d c n) ξ‖ ≤
        C*Real.sqrt (NormalizedMinusEstimate.volumeScale n)*
          (NormalizedMinusEstimate.argumentScale n c)^(1-2*δ)*T^(1+2*δ)*
          (1+‖DyadicRescale.scale n ξ‖/(T+NormalizedMinusEstimate.argumentScale n c))^(-B) := by
  obtain ⟨C,hC,hb⟩ := exists_unit_fourier_bound hδ hδ' B hB
  refine ⟨C/2,by positivity,?_⟩
  intro q _ χ T d c n hT hd hc ξ
  have hq : (0:ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have hY₁ : 0 < DyadicRescale.firstScale q n := div_pos (DyadicPoisson.scales_pos n 0) hq
  have hY₂ : 0 < DyadicRescale.secondScale q d n := by
    unfold DyadicRescale.secondScale
    exact div_pos (mul_pos (mul_pos (pow_pos hd 2) (DyadicPoisson.scales_pos n 1))
      (DyadicPoisson.scales_pos n 2)) (pow_pos hq 2)
  have hX : 0 < NormalizedMinusEstimate.argumentScale n c :=
    div_pos (Real.sqrt_pos.mpr (NormalizedMinusEstimate.volumeScale_pos n)) hc
  rw [fourier_normalized_plus,norm_mul,norm_div,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _)]
  norm_num only [norm_mul,norm_ofNat,norm_I,mul_one]
  have h := mul_le_mul_of_nonneg_left
    (hb q χ T _ _ _ hT hY₁ hY₂ hX (DyadicRescale.scale n ξ))
    (show 0 ≤ Real.sqrt (NormalizedMinusEstimate.volumeScale n)/2 by positivity)
  refine (le_of_eq ?_).trans (h.trans_eq ?_) <;> ring

/-- Product-coordinate form for the genuine anisotropically scaled normalized kernel. -/
theorem exists_normalized_plus_product_bound {δ : ℝ} (hδ : 0 < δ) (hδ' : δ < 1/2) (B : ℝ) (hB : 0 < B) :
    ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (T d c : ℝ)
      (n : DyadicSeries.Scale), 1 ≤ T → 0 < d → 0 < c →
      ∀ ξ : Space,
      ‖𝓕 (NormalizedDyadicWeight.plus χ T d c n) ξ‖ ≤
        C*Real.sqrt (NormalizedMinusEstimate.volumeScale n)*(NormalizedMinusEstimate.argumentScale n c)^(1-2*δ)*T^(1+2*δ)*
          ∏ i : Fin 3, (1+DyadicPoisson.scales n i*|ξ i|/
            (T+NormalizedMinusEstimate.argumentScale n c))^(-B) := by
  obtain ⟨C,hC,hb⟩ := exists_normalized_plus_fourier_bound hδ hδ' (3*B) (by positivity)
  refine ⟨C,hC,?_⟩
  intro q _ χ T d c n hT hd hc ξ
  have hT0 : 0 < T := by linarith
  have hX0 : 0 < NormalizedMinusEstimate.argumentScale n c :=
    div_pos (Real.sqrt_pos.mpr (NormalizedMinusEstimate.volumeScale_pos n)) hc
  apply (hb q χ T d c n hT hd hc ξ).trans
  have he := RescaledMinusFourier.joint_decay_le_product (DyadicRescale.scale n ξ)
    (show 0 < T+NormalizedMinusEstimate.argumentScale n c by positivity) hB
  have hp : (∏ i : Fin 3, (1+|(DyadicRescale.scale n ξ) i|/
      (T+NormalizedMinusEstimate.argumentScale n c))^(-B)) =
      ∏ i : Fin 3, (1+DyadicPoisson.scales n i*|ξ i|/
        (T+NormalizedMinusEstimate.argumentScale n c))^(-B) := by
    apply Finset.prod_congr rfl
    intro i _
    rw [DyadicRescale.scale_apply,abs_mul,abs_of_pos (DyadicPoisson.scales_pos n i)]
  rw [hp] at he
  exact mul_le_mul_of_nonneg_left he (by positivity)

/-- Direct Poisson-lattice consumer, with exactly a_i=N_i/(c*(T+X)). -/
theorem exists_normalized_plus_lattice_bound {δ : ℝ} (hδ : 0 < δ) (hδ' : δ < 1/2) (B : ℝ) (hB : 0 < B) :
    ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (T d c : ℝ)
      (n : DyadicSeries.Scale), 1 ≤ T → 0 < d → 0 < c →
      ∀ m : Fin 3 → ℤ,
      ‖𝓕 (NormalizedDyadicWeight.plus χ T d c n) (MultidimensionalPoisson.latticePoint 3 c⁻¹ m)‖ ≤
        C*Real.sqrt (NormalizedMinusEstimate.volumeScale n)*(NormalizedMinusEstimate.argumentScale n c)^(1-2*δ)*T^(1+2*δ)*
          ∏ i : Fin 3, (1+(DyadicPoisson.scales n i/
            (c*(T+NormalizedMinusEstimate.argumentScale n c)))*|(m i : ℝ)|)^(-B) := by
  obtain ⟨C,hC,hb⟩ := exists_normalized_plus_product_bound hδ hδ' B hB
  refine ⟨C,hC,?_⟩
  intro q _ χ T d c n hT hd hc m
  apply (hb q χ T d c n hT hd hc (MultidimensionalPoisson.latticePoint 3 c⁻¹ m)).trans_eq
  congr 1
  apply Finset.prod_congr rfl
  intro i _
  rw [MultidimensionalPoisson.latticePoint_apply,abs_mul,abs_inv,abs_of_pos hc]
  congr 2
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

/-- The inverse-square product used by the absolutely convergent gcd-weighted zero-mode sum. -/
theorem exists_normalized_plus_lattice_square_bound {δ : ℝ} (hδ : 0 < δ) (hδ' : δ < 1/2) :
    ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (T d c : ℝ)
      (n : DyadicSeries.Scale), 1 ≤ T → 0 < d → 0 < c →
      ∀ m : Fin 3 → ℤ,
      ‖𝓕 (NormalizedDyadicWeight.plus χ T d c n) (MultidimensionalPoisson.latticePoint 3 c⁻¹ m)‖ ≤
        C*Real.sqrt (NormalizedMinusEstimate.volumeScale n)*(NormalizedMinusEstimate.argumentScale n c)^(1-2*δ)*T^(1+2*δ)*
          ∏ i : Fin 3, (1+(DyadicPoisson.scales n i/
            (c*(T+NormalizedMinusEstimate.argumentScale n c)))*|(m i : ℝ)|)⁻¹^2 := by
  obtain ⟨C,hC,hb⟩ := exists_normalized_plus_lattice_bound hδ hδ' 2 (by norm_num)
  refine ⟨C,hC,?_⟩
  intro q _ χ T d c n hT hd hc m
  apply (hb q χ T d c n hT hd hc m).trans_eq
  congr 1
  apply Finset.prod_congr rfl
  intro i _
  have hT0 : 0 < T := by linarith
  have hX0 : 0 < NormalizedMinusEstimate.argumentScale n c :=
    div_pos (Real.sqrt_pos.mpr (NormalizedMinusEstimate.volumeScale_pos n)) hc
  have hN := DyadicPoisson.scales_pos n i
  rw [Real.rpow_neg (by positivity : 0 ≤ 1+(DyadicPoisson.scales n i/
    (c*(T+NormalizedMinusEstimate.argumentScale n c)))*|(m i : ℝ)|)]
  norm_num only [Real.rpow_ofNat]
  rw [inv_pow]

end DirichletWeylBound.RescaledPlusFourier
