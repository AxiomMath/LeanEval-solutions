module

public import LeanEval.DirichletWeyl.WeylBoundDraft.ZetaNearOne
public import LeanEval.DirichletWeyl.WeylBoundDraft.PrincipalConductorGrowth
public import LeanEval.DirichletWeyl.WeylBoundDraft.ProductMellinShift

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.ShiftedPrincipalMultiplier
open Complex Real ProductMellin GlobalZAllPrimes

/-- Actual principal-character L-functions on the shifted line, with their missing Euler factors. -/
theorem exists_trivial_bound (c : ℝ) (hc : 0 < c) (hc1 : c < 1) :
    ∃ K : ℝ, 0 < K ∧ ∀ (q : ℕ) [NeZero q], ∀ t : ℝ,
      ‖(1 : DirichletCharacter ℂ q).LFunction ((1-c : ℝ)+I*(t : ℂ))‖ ≤
        K*(2 : ℝ)^q.primeFactors.card*(1+|t|)^(2*c) := by
  obtain ⟨K,hK,hb⟩ := ZetaNearOne.exists_bound c hc hc1
  refine ⟨K,hK,?_⟩
  intro q _ t
  have hs : ((1-c : ℝ) : ℂ)+I*(t : ℂ) ≠ 1 := by
    intro h
    have hr := congrArg Complex.re h
    simp at hr
    linarith
  change ‖DirichletCharacter.LFunctionTrivChar q _‖ ≤ _
  rw [DirichletCharacter.LFunctionTrivChar_eq_mul_riemannZeta hs,norm_mul]
  calc
    _ ≤ (2 : ℝ)^q.primeFactors.card*(K*(1+|t|)^(2*c)) :=
      mul_le_mul (PrincipalCoarseGrowth.norm_euler_le (by simp; linarith))
        (hb t) (norm_nonneg _) (by positivity)
    _ = _ := by ring

/-- The genuine four-factor numerator has arbitrarily small spectral power on a fixed shifted line. -/
theorem exists_product_bound (c ε : ℝ) (hc : 0 < c) (hc1 : c < 1) (hε : 0 < ε) :
    ∃ K : ℝ, 0 < K ∧ ∀ (q : ℕ) [NeZero q], ∀ v : Space 4,
      ‖DualLProduct.product (1 : DirichletCharacter ℂ q) (verticalLine (fun _ => 1-c) v)‖ ≤
        K*(q : ℝ)^ε*(1+‖v‖)^(8*c) := by
  obtain ⟨K,hK,hb⟩ := exists_trivial_bound c hc hc1
  obtain ⟨E,hE,he⟩ := exists_primeFactor_loss 16 ε (by norm_num) hε
  refine ⟨K^4*E,by positivity,?_⟩
  intro q _ v
  have hi (i : Fin 4) :
      ‖(1 : DirichletCharacter ℂ q).LFunction (verticalLine (fun _ => 1-c) v i)‖ ≤
        K*(2 : ℝ)^q.primeFactors.card*(1+‖v‖)^(2*c) := by
    have hp : |v i| ≤ ‖v‖ := by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le v i
    have h := hb q (v i)
    simp only [verticalLine,mul_comm (v i : ℂ) I]
    exact h.trans (by gcongr)
  have hprod : ‖DualLProduct.product (1 : DirichletCharacter ℂ q) (verticalLine (fun _ => 1-c) v)‖ ≤
      (K*(2 : ℝ)^q.primeFactors.card*(1+‖v‖)^(2*c))^4 := by
    simp only [DualLProduct.product,inv_one,norm_mul]
    calc
      _ ≤ (K*(2 : ℝ)^q.primeFactors.card*(1+‖v‖)^(2*c))*
          (K*(2 : ℝ)^q.primeFactors.card*(1+‖v‖)^(2*c))*
          (K*(2 : ℝ)^q.primeFactors.card*(1+‖v‖)^(2*c))*
          (K*(2 : ℝ)^q.primeFactors.card*(1+‖v‖)^(2*c)) := by
        gcongr <;> exact hi _
      _ = _ := by ring
  have heq : ((2 : ℝ)^q.primeFactors.card)^4 = (16 : ℝ)^q.primeFactors.card := by
    rw [← pow_mul,Nat.mul_comm q.primeFactors.card 4,pow_mul]
    norm_num
  have hp : ((1+‖v‖)^(2*c))^4 = (1+‖v‖)^(8*c) := by
    rw [← Real.rpow_mul_natCast (by positivity : 0 ≤ 1+‖v‖)]
    congr 1
    ring
  calc
    _ ≤ (K*(2 : ℝ)^q.primeFactors.card*(1+‖v‖)^(2*c))^4 := hprod
    _ = K^4*(16 : ℝ)^q.primeFactors.card*(1+‖v‖)^(8*c) := by rw [mul_pow,mul_pow,heq,hp]
    _ ≤ K^4*(E*(q : ℝ)^ε)*(1+‖v‖)^(8*c) := by gcongr; exact he q (NeZero.ne q)
    _ = _ := by ring

/-- The literal principal multiplier has q^(c+epsilon) conductor growth and spectral degree 8c.
The constant is chosen before the conductor and depends on the fixed distance c from the poles. -/
theorem exists_bound (c ε : ℝ) (hc : 0 < c) (hc2 : c < 1/2) (hε : 0 < ε) :
    ∃ K : ℝ, 0 < K ∧ ∀ (q : ℕ) [NeZero q], q.IsCubeFree' →
      ∀ χ : DirichletCharacter ℂ q, χ.IsPrimitive → ∀ v : Space 4,
      ‖DualAllPrimes.principal χ (verticalLine (fun _ => 1-c) v)‖ ≤
        K*(q : ℝ)^(c+ε)*(1+‖v‖)^(8*c) := by
  obtain ⟨D,hD,hnatural⟩ := PrincipalConductorGrowth.exists_naturalSeries_bound (1-c) (ε/3)
    (by linarith) (by linarith) (by positivity)
  obtain ⟨E,hE,htot⟩ := TotientLoss.exists_reciprocal_totient_bound (ε/3) (by positivity)
  obtain ⟨N,hN,hprod⟩ := exists_product_bound c (ε/3) hc (by linarith) (by positivity)
  let M := rightLineMajorant (2*(1-c))
  have hM : 0 ≤ M := rightLineMajorant_nonneg _
  refine ⟨E*D*N*(M+1),by positivity,?_⟩
  intro q _ hq χ hχ v
  have hq0 : (0 : ℝ) < q := Nat.cast_pos.mpr (NeZero.pos q)
  have he : (q : ℝ)^(ε/3-1)*(q : ℝ)^(2-(1-c)+ε/3)*(q : ℝ)^(ε/3) = (q : ℝ)^(c+ε) := by
    rw [← Real.rpow_add hq0,← Real.rpow_add hq0]
    congr 1
    ring
  have hn := hnatural q hq χ hχ (verticalLine (fun _ => 1-c) v) (by intro i; simp [verticalLine])
  have hden : ‖((1 : DirichletCharacter ℂ q).LFunction
      (verticalLine (fun _ => 1-c) v 0+verticalLine (fun _ => 1-c) v 3))⁻¹‖ ≤ M :=
    ReciprocalL.norm_inv_LFunction_le (by linarith) 1 (by simp [verticalLine]; linarith)
  rw [DualAllPrimes.principal,DualLRatio.ratio,div_eq_mul_inv,norm_mul,norm_mul,norm_mul,
    norm_inv,Complex.norm_natCast]
  calc
    _ ≤ (E*(q : ℝ)^(ε/3-1))*(D*(q : ℝ)^(2-(1-c)+ε/3))*
        ((N*(q : ℝ)^(ε/3)*(1+‖v‖)^(8*c))*M) := by
      exact mul_le_mul
        (mul_le_mul (htot q (NeZero.ne q)) hn (norm_nonneg _) (by positivity))
        (mul_le_mul (hprod q v) hden (norm_nonneg _) (by positivity))
        (by positivity) (by positivity)
    _ = (E*D*N*M)*((q : ℝ)^(ε/3-1)*(q : ℝ)^(2-(1-c)+ε/3)*(q : ℝ)^(ε/3))*(1+‖v‖)^(8*c) := by ring
    _ = (E*D*N*M)*(q : ℝ)^(c+ε)*(1+‖v‖)^(8*c) := by rw [he]
    _ ≤ _ := by gcongr; linarith

/-- Joint continuity holds on the shifted line because every coordinate stays distance c from one. -/
theorem continuous_line {q : ℕ} [NeZero q] (hq : q.IsCubeFree')
    (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) (c : ℝ) (hc : 0 < c) (hc2 : c < 1/2) :
    Continuous (fun v : Space 4 => DualAllPrimes.principal χ (verticalLine (fun _ => 1-c) v)) := by
  apply continuous_iff_continuousAt.mpr
  intro v
  exact (DualAllPrimes.differentiableAt_principal hq χ hχ _
    (by intro i; simp [verticalLine]; linarith)
    (by intro i hi; have hr := congrArg Complex.re hi; simp [verticalLine] at hr; linarith)).continuousAt.comp
      (ProductMellinShift.continuous_verticalLine _).continuousAt

end DirichletWeylBound.ShiftedPrincipalMultiplier
