module

public import LeanEval.DirichletWeyl.WeylBoundDraft.ZetaStripFourth
public import LeanEval.DirichletWeyl.WeylBoundDraft.PrincipalConductorGrowth
public import LeanEval.DirichletWeyl.WeylBoundDraft.MixedFourthMoment

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.PrincipalShearMean
open Complex Real MeasureTheory Set GlobalZAllPrimes DualLProduct

lemma shifted_zeta_fourth_le (c T v R : ℝ) (hc : 0 < c) (hT : 0 ≤ T)
    (hR : T+|v| ≤ R) (sgn : Bool) :
    (∫ t in -T..T, ‖riemannZeta ((1-c:ℝ)+I*((if sgn then t+v else -t+v:ℝ):ℂ))‖^4) ≤
      ∫ t in -R..R, ‖riemannZeta ((1-c:ℝ)+I*t)‖^4 := by
  have hf := (ZetaStripFourth.continuous_zeta_line (1-c) (by linarith)).norm.pow 4
  have hshift : (∫ t in -T..T, ‖riemannZeta ((1-c:ℝ)+I*((t+v:ℝ):ℂ))‖^4) ≤
      ∫ t in -R..R, ‖riemannZeta ((1-c:ℝ)+I*t)‖^4 := by
    rw [intervalIntegral.integral_comp_add_right (fun t => ‖riemannZeta ((1-c:ℝ)+I*t)‖^4) v]
    apply intervalIntegral.integral_mono_interval
    · linarith [neg_abs_le v]
    · linarith
    · linarith [le_abs_self v]
    · exact Filter.Eventually.of_forall (fun _ => by positivity)
    · exact hf.intervalIntegrable _ _
  cases sgn with
  | true => exact hshift
  | false =>
    simp only [Bool.false_eq_true,ite_false]
    have h := intervalIntegral.integral_comp_neg
      (fun t : ℝ => ‖riemannZeta ((1-c:ℝ)+I*((t+v:ℝ):ℂ))‖^4) (a := -T) (b := T)
    simp only [neg_neg] at h
    rw [h]
    exact hshift

/-- Four actual zeta factors, with independent shifts and signs, obey the genuine finite-interval mean. -/
theorem exists_zeta_product_mean (c ε : ℝ) (hc : 0 < c) (hc2 : c ≤ 1/2) (hε : 0 < ε) :
    ∃ K : ℝ, 0 < K ∧ ∀ T : ℝ, 1 ≤ T → ∀ v : Fin 4 → ℝ, ∀ sgn : Fin 4 → Bool,
      (∫ t in -T..T, ∏ i : Fin 4,
        ‖riemannZeta ((1-c:ℝ)+I*((if sgn i then t+v i else -t+v i:ℝ):ℂ))‖) ≤
          K*(T+∑ i : Fin 4, |v i|)^(1+ε) := by
  obtain ⟨K,hK,hb⟩ := ZetaStripFourth.exists_zeta_fourth c ε hc hc2 hε
  refine ⟨K,hK,?_⟩
  intro T hT v sgn
  let R := T+∑ i : Fin 4, |v i|
  have hR : 1 ≤ R := by dsimp [R]; linarith [Finset.sum_nonneg (fun i (_ : i ∈ Finset.univ) => abs_nonneg (v i))]
  let F : Fin 4 → ℝ → ℝ := fun i t => ‖riemannZeta ((1-c:ℝ)+I*((if sgn i then t+v i else -t+v i:ℝ):ℂ))‖
  have hF (i : Fin 4) : Continuous (F i) := by
    have hz := (ZetaStripFourth.continuous_zeta_line (1-c) (by linarith)).norm
    dsimp [F]
    split_ifs <;> exact hz.comp (by fun_prop)
  have hshift (i : Fin 4) : (∫ t in -T..T, (F i t)^4) ≤ K*R^(1+ε) := by
    apply (shifted_zeta_fourth_le c T (v i) R hc (by linarith) ?_ (sgn i)).trans (hb R hR)
    dsimp [R]
    have h := Finset.single_le_sum (f := fun i : Fin 4 => |v i|) (fun i _ => abs_nonneg _) (Finset.mem_univ i)
    linarith
  calc
    _ ≤ (1/4:ℝ)*∑ i : Fin 4, ∫ t in -T..T, (F i t)^4 :=
      MixedFourthMoment.integral_prod_four_le F hF (-T) T (by linarith)
    _ ≤ (1/4:ℝ)*∑ _i : Fin 4, K*R^(1+ε) :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun i _ => hshift i)) (by norm_num)
    _ = _ := by simp [R]

/-- The literal principal multiplier is controlled by four actual zeta values; every conductor factor is retained. -/
theorem exists_factor_bound (c ε : ℝ) (hc : 0 < c) (hc2 : c < 1/2) (hε : 0 < ε) :
    ∃ K : ℝ, 0 < K ∧ ∀ (q : ℕ) [NeZero q], q.IsCubeFree' →
      ∀ χ : DirichletCharacter ℂ q, χ.IsPrimitive → ∀ s : Fin 4 → ℂ,
      (∀ i, (s i).re = 1-c) →
      ‖DualAllPrimes.principal χ s‖ ≤ K*(q:ℝ)^(c+ε)*∏ i : Fin 4, ‖riemannZeta (s i)‖ := by
  obtain ⟨D,hD,hnatural⟩ := PrincipalConductorGrowth.exists_naturalSeries_bound (1-c) (ε/3)
    (by linarith) (by linarith) (by positivity)
  obtain ⟨E,hE,htot⟩ := TotientLoss.exists_reciprocal_totient_bound (ε/3) (by positivity)
  obtain ⟨F,hF,heuler⟩ := exists_primeFactor_loss 16 (ε/3) (by norm_num) (by positivity)
  let B := rightLineMajorant (2*(1-c))
  have hB : 0 ≤ B := rightLineMajorant_nonneg _
  refine ⟨E*D*F*(B+1),by positivity,?_⟩
  intro q _ hq χ hχ s hs
  have hq0 : (0:ℝ) < q := Nat.cast_pos.mpr (NeZero.pos q)
  have hs1 (i : Fin 4) : s i ≠ 1 := by
    intro h
    have hr := congrArg Complex.re h
    rw [hs i] at hr
    norm_num at hr
    linarith
  have hi (i : Fin 4) : ‖(1 : DirichletCharacter ℂ q).LFunction (s i)‖ ≤
      (2:ℝ)^q.primeFactors.card*‖riemannZeta (s i)‖ := by
    change ‖DirichletCharacter.LFunctionTrivChar q (s i)‖ ≤ _
    rw [DirichletCharacter.LFunctionTrivChar_eq_mul_riemannZeta (hs1 i),norm_mul]
    exact mul_le_mul_of_nonneg_right (PrincipalCoarseGrowth.norm_euler_le (by rw [hs i]; linarith)) (norm_nonneg _)
  have hprod : ‖DualLProduct.product (1 : DirichletCharacter ℂ q) s‖ ≤
      (F*(q:ℝ)^(ε/3))*(∏ i : Fin 4, ‖riemannZeta (s i)‖) := by
    have he : ((2:ℝ)^q.primeFactors.card)^4 = (16:ℝ)^q.primeFactors.card := by
      rw [← pow_mul,Nat.mul_comm q.primeFactors.card 4,pow_mul]
      norm_num
    calc
      _ ≤ ((2:ℝ)^q.primeFactors.card*‖riemannZeta (s 0)‖)*
          ((2:ℝ)^q.primeFactors.card*‖riemannZeta (s 1)‖)*
          ((2:ℝ)^q.primeFactors.card*‖riemannZeta (s 2)‖)*
          ((2:ℝ)^q.primeFactors.card*‖riemannZeta (s 3)‖) := by
        simp only [DualLProduct.product,inv_one,norm_mul]
        gcongr <;> exact hi _
      _ = ((2:ℝ)^q.primeFactors.card)^4*(∏ i : Fin 4, ‖riemannZeta (s i)‖) := by rw [Fin.prod_univ_four]; ring
      _ = (16:ℝ)^q.primeFactors.card*(∏ i : Fin 4, ‖riemannZeta (s i)‖) := by rw [he]
      _ ≤ _ := mul_le_mul_of_nonneg_right (heuler q (NeZero.ne q)) (Finset.prod_nonneg (fun i _ => norm_nonneg _))
  have hn := hnatural q hq χ hχ s (fun i => (hs i).ge)
  have hden : ‖((1 : DirichletCharacter ℂ q).LFunction (s 0+s 3))⁻¹‖ ≤ B :=
    ReciprocalL.norm_inv_LFunction_le (by linarith) 1 (by simp only [Complex.add_re,hs]; linarith)
  have he : (q:ℝ)^(ε/3-1)*(q:ℝ)^(2-(1-c)+ε/3)*(q:ℝ)^(ε/3) = (q:ℝ)^(c+ε) := by
    rw [← Real.rpow_add hq0,← Real.rpow_add hq0]
    congr 1
    ring
  rw [DualAllPrimes.principal,DualLRatio.ratio,div_eq_mul_inv,norm_mul,norm_mul,norm_mul,norm_inv,Complex.norm_natCast]
  calc
    _ ≤ (E*(q:ℝ)^(ε/3-1))*(D*(q:ℝ)^(2-(1-c)+ε/3))*
        (((F*(q:ℝ)^(ε/3))*(∏ i : Fin 4, ‖riemannZeta (s i)‖))*B) :=
      mul_le_mul (mul_le_mul (htot q (NeZero.ne q)) hn (norm_nonneg _) (by positivity))
        (mul_le_mul hprod hden (norm_nonneg _) (by positivity)) (by positivity) (by positivity)
    _ = (E*D*F*B)*((q:ℝ)^(ε/3-1)*(q:ℝ)^(2-(1-c)+ε/3)*(q:ℝ)^(ε/3))*
        (∏ i : Fin 4, ‖riemannZeta (s i)‖) := by ring
    _ = (E*D*F*B)*(q:ℝ)^(c+ε)*(∏ i : Fin 4, ‖riemannZeta (s i)‖) := by rw [he]
    _ ≤ _ := by gcongr; linarith

/-- The genuine principal expression on the cubic shear is continuous on the fixed pole-free line. -/
lemma continuous_slice {q : ℕ} [NeZero q] (hq : q.IsCubeFree') (χ : DirichletCharacter ℂ q)
    (hχ : χ.IsPrimitive) (c : ℝ) (hc : 0 < c) (hc2 : c < 1/2) (v : Fin 4 → ℝ) :
    Continuous (fun t : ℝ => DualAllPrimes.principal χ (verticalSlice (fun _ => 1-c) v t)) := by
  apply continuous_iff_continuousAt.mpr
  intro t
  have hre (i : Fin 4) : (verticalSlice (fun _ => 1-c) v t i).re = 1-c := by fin_cases i <;> simp [verticalSlice]
  exact (DualAllPrimes.differentiableAt_principal hq χ hχ _
    (fun i => by rw [hre i]; linarith)
    (fun i h => by have hr := congrArg Complex.re h; rw [hre i] at hr; norm_num at hr; linarith)).continuousAt.comp
      (by unfold verticalSlice; fun_prop)

/-- Principal finite-interval mean along the literal signed cubic shear, without a prime-field assumption. -/
theorem exists_mean_bound (c ε : ℝ) (hc : 0 < c) (hc2 : c < 1/2) (hε : 0 < ε) :
    ∃ K : ℝ, 0 < K ∧ ∀ (q : ℕ) [NeZero q], q.IsCubeFree' →
      ∀ χ : DirichletCharacter ℂ q, χ.IsPrimitive → ∀ T : ℝ, 1 ≤ T → ∀ v : Fin 4 → ℝ,
      (∫ t in -T..T, ‖DualAllPrimes.principal χ (verticalSlice (fun _ => 1-c) v t)‖) ≤
        K*(q:ℝ)^(c+ε)*(T+∑ i : Fin 4, |v i|)^(1+ε) := by
  obtain ⟨D,hD,hfactor⟩ := exists_factor_bound c ε hc hc2 hε
  obtain ⟨Z,hZ,hmean⟩ := exists_zeta_product_mean c ε hc hc2.le hε
  refine ⟨D*Z,mul_pos hD hZ,?_⟩
  intro q _ hq χ hχ T hT v
  let F : ℝ → ℝ := fun t => ∏ i : Fin 4, ‖riemannZeta (verticalSlice (fun _ => 1-c) v t i)‖
  have hF : Continuous F := by
    apply continuous_finsetProd _ (fun i _ => ?_)
    have hz := (ZetaStripFourth.continuous_zeta_line (1-c) (by linarith)).norm
    fin_cases i
    · simpa [verticalSlice,Function.comp_def] using hz.comp (show Continuous (fun t : ℝ => v 0-t) from continuous_const.sub continuous_id)
    · simpa [verticalSlice,Function.comp_def] using hz.comp (show Continuous (fun t : ℝ => v 1-t) from continuous_const.sub continuous_id)
    · simpa [verticalSlice,Function.comp_def] using hz.comp (show Continuous (fun t : ℝ => v 2-t) from continuous_const.sub continuous_id)
    · simpa [verticalSlice,Function.comp_def] using hz.comp (show Continuous (fun t : ℝ => v 3+t) from continuous_const.add continuous_id)
  have hf (t : ℝ) : ‖DualAllPrimes.principal χ (verticalSlice (fun _ => 1-c) v t)‖ ≤
      (D*(q:ℝ)^(c+ε))*F t := hfactor q hq χ hχ _ (by intro i; fin_cases i <;> simp [verticalSlice])
  have hm : (∫ t in -T..T, F t) ≤ Z*(T+∑ i : Fin 4, |v i|)^(1+ε) := by
    have h := hmean T hT v ![false,false,false,true]
    simpa [F,Fin.prod_univ_four,verticalSlice,sub_eq_add_neg,add_comm] using h
  calc
    _ ≤ ∫ t in -T..T, (D*(q:ℝ)^(c+ε))*F t :=
      intervalIntegral.integral_mono_on (by linarith)
        ((continuous_slice hq χ hχ c hc hc2 v).norm.intervalIntegrable _ _)
        ((hF.const_mul _).intervalIntegrable _ _) (fun t _ => hf t)
    _ = (D*(q:ℝ)^(c+ε))*∫ t in -T..T, F t := intervalIntegral.integral_const_mul _ _
    _ ≤ (D*(q:ℝ)^(c+ε))*(Z*(T+∑ i : Fin 4, |v i|)^(1+ε)) := mul_le_mul_of_nonneg_left hm (by positivity)
    _ = _ := by ring

end DirichletWeylBound.PrincipalShearMean
