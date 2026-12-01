module

public import LeanEval.DirichletWeyl.WeylBoundDraft.SignedHDual
public import LeanEval.DirichletWeyl.WeylBoundDraft.VerticalGrowth

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.HCoarseGrowth

open Complex Real GlobalZAllPrimes DualLProduct

variable {q : ℕ} [NeZero q]

/-- A positive integer negative complex power decreases with its real exponent. -/
theorem norm_nat_cpow_le {n : ℕ} (hn : n ≠ 0) {s : ℂ} {a : ℝ} (hs : a ≤ s.re) :
    ‖(n : ℂ)^(-s)‖ ≤ ‖(n : ℂ)^(-(a : ℂ))‖ := by
  have hp : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
  have hge : (1 : ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
  simpa only [Complex.ofReal_natCast,Complex.neg_re,Complex.ofReal_re] using
    (show ‖((n : ℝ) : ℂ)^(-s)‖ ≤ ‖((n : ℝ) : ℂ)^(-(a : ℂ))‖ from by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos hp,Complex.norm_cpow_eq_rpow_re_of_pos hp]
      exact Real.rpow_le_rpow_of_exponent_le hge (by simpa using neg_le_neg hs))

/-- The actual bad-prime summand is dominated on a product half-plane by one real line. -/
theorem norm_naturalTerm_le (ψ χ : DirichletCharacter ℂ q) (s : Fin 4 → ℂ)
    {a : ℝ} (hs : ∀ i, a ≤ (s i).re) (v : NaturalIndex q) :
    ‖naturalTerm ψ χ s v‖ ≤ ‖naturalTerm ψ χ (fun _ => (a : ℂ)) v‖ := by
  unfold naturalTerm
  split_ifs
  · simp only [norm_mul]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    exact mul_le_mul
      (mul_le_mul
        (mul_le_mul (norm_nat_cpow_le v.1.1.property.1 (hs 0))
          (norm_nat_cpow_le v.1.2.property.1 (hs 1)) (norm_nonneg _) (norm_nonneg _))
        (norm_nat_cpow_le v.2.1.property.1 (hs 2)) (norm_nonneg _) (by positivity))
      (norm_nat_cpow_le v.2.2.property.1 (hs 3)) (norm_nonneg _) (by positivity)
  · rfl

/-- Fixed-conductor boundedness follows from genuine absolute convergence. It assumes no
prime-field cancellation and makes no uniform assertion as the conductor varies. -/
theorem exists_naturalSeries_bound (hq : q.IsCubeFree') (χ : DirichletCharacter ℂ q)
    (hχ : χ.IsPrimitive) {a : ℝ} (ha : 1/2 < a) :
    ∃ B : ℝ, 0 < B ∧ ∀ (ψ : DirichletCharacter ℂ q) (s : Fin 4 → ℂ),
      (∀ i, a ≤ (s i).re) → ‖naturalSeries ψ χ s‖ ≤ B := by
  classical
  let m : DirichletCharacter ℂ q → ℝ := fun ψ =>
    ∑' v : NaturalIndex q, ‖naturalTerm ψ χ (fun _ => (a : ℂ)) v‖
  have hm : ∀ ψ, 0 ≤ m ψ := fun _ => tsum_nonneg (fun _ => norm_nonneg _)
  refine ⟨1+∑ ψ, m ψ,by positivity,?_⟩
  intro ψ s hs
  have hsum := summable_norm_naturalTerm hq ψ χ hχ s (fun i => ha.trans_le (hs i))
  have hsumA := summable_norm_naturalTerm hq ψ χ hχ (fun _ => (a : ℂ)) (fun _ => ha)
  calc
    ‖naturalSeries ψ χ s‖ ≤ ∑' v, ‖naturalTerm ψ χ s v‖ := norm_tsum_le_tsum_norm hsum
    _ ≤ m ψ := hsum.tsum_le_tsum (norm_naturalTerm_le ψ χ s hs) hsumA
    _ ≤ ∑ ξ, m ξ := Finset.single_le_sum (fun ξ _ => hm ξ) (Finset.mem_univ ψ)
    _ ≤ _ := by linarith

/-- Coarse fourth-degree growth of the actual four nonprincipal L-factors. -/
theorem norm_product_le (ψ : Nonprincipal q) {a : ℝ} (ha : 0 < a)
    (s : Fin 4 → ℂ) (hs : ∀ i, a ≤ (s i).re) :
    ‖DualLProduct.product ψ.val s‖ ≤ ((q : ℝ)/a)^4 * ‖s‖^4 := by
  have hb (ξ : DirichletCharacter ℂ q) (hξ : ξ ≠ 1) (i : Fin 4) :
      ‖ξ.LFunction (s i)‖ ≤ ((q : ℝ)/a)*‖s‖ := by
    calc
      _ ≤ (q : ℝ)*‖s i‖/a := norm_LFunction_le_modulus_mul_norm_div ξ hξ ha (hs i)
      _ = ((q : ℝ)/a)*‖s i‖ := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (norm_le_pi_norm s i) (by positivity)
  have h1 := hb ψ.val ψ.property 0
  have h2 := hb ψ.val ψ.property 1
  have h3 := hb ψ.val ψ.property 2
  have h4 := hb ψ.val⁻¹ (inv_ne_one.mpr ψ.property) 3
  simp only [DualLProduct.product,norm_mul]
  calc
    _ ≤ (((q : ℝ)/a)*‖s‖)*(((q : ℝ)/a)*‖s‖)*
        (((q : ℝ)/a)*‖s‖)*(((q : ℝ)/a)*‖s‖) :=
      mul_le_mul (mul_le_mul (mul_le_mul h1 h2 (norm_nonneg _) (by positivity))
        h3 (norm_nonneg _) (by positivity)) h4 (norm_nonneg _) (by positivity)
    _ = _ := by ring

/-- The reciprocal Euler denominator is uniformly bounded away from its boundary. -/
theorem norm_ratio_le (ψ : Nonprincipal q) {a : ℝ} (ha : 1/2 < a)
    (s : Fin 4 → ℂ) (hs : ∀ i, a ≤ (s i).re) :
    ‖DualLRatio.ratio ψ.val s‖ ≤
      (rightLineMajorant (2*a)*((q : ℝ)/a)^4)*‖s‖^4 := by
  calc
    _ ≤ rightLineMajorant (2*a)*‖DualLProduct.product ψ.val s‖ :=
      DualLRatio.norm_ratio_le ψ.val ha s (by simp only [Complex.add_re]; linarith [hs 0,hs 3])
    _ ≤ rightLineMajorant (2*a)*(((q : ℝ)/a)^4*‖s‖^4) :=
      mul_le_mul_of_nonneg_left (norm_product_le ψ (by linarith) s hs)
        (rightLineMajorant_nonneg _)
    _ = _ := by ring

/-- Unconditional fixed-conductor fourth-degree growth of the actual signed nonprincipal H
expression, uniformly in all unit twists and all four imaginary parts. -/
theorem exists_nonprincipal_bound (hq : q.IsCubeFree') (χ : DirichletCharacter ℂ q)
    (hχ : χ.IsPrimitive) {a : ℝ} (ha : 1/2 < a) :
    ∃ C : ℝ, 0 < C ∧ ∀ (w : (ZMod q)ˣ) (s : Fin 4 → ℂ),
      (∀ i, a ≤ (s i).re) → ‖SignedHDual.nonprincipal χ w s‖ ≤ C*‖s‖^4 := by
  classical
  obtain ⟨B,hB,hbound⟩ := exists_naturalSeries_bound hq χ hχ ha
  let K := rightLineMajorant (2*a)*((q : ℝ)/a)^4
  let C := (q.totient : ℝ)⁻¹*B*(Fintype.card (Nonprincipal q):ℝ)*K
  have hK : 0 ≤ K := mul_nonneg (rightLineMajorant_nonneg _) (by positivity)
  have hC : 0 ≤ C := by positivity
  refine ⟨C+1,by positivity,?_⟩
  intro w s hs
  have hb : ∀ ψ : Nonprincipal q,
      ‖ψ.val (w : ZMod q)*naturalSeries ψ.val χ s‖ ≤ B := by
    intro ψ
    rw [SignedHDual.norm_coefficient]
    exact hbound ψ.val s hs
  calc
    _ ≤ (q.totient : ℝ)⁻¹*B*∑ ψ : Nonprincipal q, ‖DualLRatio.ratio ψ.val s‖ :=
      DualMomentTransfer.norm_average_le _ s hb
    _ ≤ (q.totient : ℝ)⁻¹*B*∑ _ψ : Nonprincipal q, K*‖s‖^4 := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact Finset.sum_le_sum (fun ψ _ => norm_ratio_le ψ ha s hs)
    _ = C*‖s‖^4 := by simp [C,K]; ring
    _ ≤ (C+1)*‖s‖^4 := mul_le_mul_of_nonneg_right (by linarith) (by positivity)

/-- A coordinate strip of the genuine four-variable expression has polynomial vertical growth.
The constant may depend on every fixed conductor, character, strip and other coordinate. -/
theorem exists_update_bound (hq : q.IsCubeFree') (χ : DirichletCharacter ℂ q)
    (hχ : χ.IsPrimitive) {a b : ℝ} (ha : 1/2 < a)
    (s : Fin 4 → ℂ) (hs : ∀ i, a ≤ (s i).re) (j : Fin 4) :
    ∃ C : ℝ, 0 < C ∧ ∀ (w : (ZMod q)ˣ) (σ t : ℝ), σ ∈ Set.Icc a b →
      ‖SignedHDual.nonprincipal χ w (Function.update s j ((σ : ℂ)+I*t))‖ ≤
        C*(1+|t|)^4 := by
  classical
  obtain ⟨C,hC,hbound⟩ := exists_nonprincipal_bound hq χ hχ ha
  let K : ℝ := 1+‖s‖+|a|+|b|
  have hK : 1 ≤ K := by dsimp [K]; linarith [norm_nonneg s,abs_nonneg a,abs_nonneg b]
  refine ⟨C*K^4,mul_pos hC (by positivity),?_⟩
  intro w σ t hσ
  have hσabs : |σ| ≤ |a|+|b| :=
    (abs_le_max_abs_abs hσ.1 hσ.2).trans (max_le (by linarith [abs_nonneg b]) (by linarith [abs_nonneg a]))
  have hnorm : ‖Function.update s j ((σ : ℂ)+I*t)‖ ≤ K*(1+|t|) := by
    apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
    intro i
    by_cases hij : i = j
    · subst i
      rw [Function.update_self]
      calc
        _ ≤ |σ|+|t| := by simpa using norm_add_le (σ : ℂ) (I*t)
        _ ≤ K+|t| := by dsimp [K]; linarith [norm_nonneg s]
        _ ≤ _ := by nlinarith [abs_nonneg t]
    · rw [Function.update_of_ne hij]
      exact (norm_le_pi_norm s i).trans (by dsimp [K]; nlinarith [norm_nonneg s,abs_nonneg a,abs_nonneg b,abs_nonneg t])
  have hreal : ∀ i, a ≤ ((Function.update s j ((σ : ℂ)+I*t)) i).re := by
    intro i
    by_cases hij : i = j
    · subst i
      simpa using hσ.1
    · simpa [Function.update_of_ne hij] using hs i
  calc
    _ ≤ C*‖Function.update s j ((σ : ℂ)+I*t)‖^4 := hbound w _ hreal
    _ ≤ C*(K*(1+|t|))^4 := by gcongr
    _ = _ := by ring

end DirichletWeylBound.HCoarseGrowth
