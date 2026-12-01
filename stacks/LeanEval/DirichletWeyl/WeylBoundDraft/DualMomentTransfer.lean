module

public import LeanEval.DirichletWeyl.WeylBoundDraft.DualLRatio
public import LeanEval.DirichletWeyl.WeylBoundDraft.TotientLoss

set_option maxSynthPendingDepth 3

@[expose] public section

namespace DirichletWeylBound.DualMomentTransfer

open Complex MeasureTheory DualLProduct DualLRatio

noncomputable local instance {q : ℕ} : DecidableEq (DirichletCharacter ℂ q) := Classical.decEq _

/-- The exact finite nonprincipal-character averaging operation in (5.16).
The arithmetic coefficients remain explicit until the actual Zfin estimates are proved. -/
noncomputable def average {q : ℕ} [NeZero q] (b : Nonprincipal q → (Fin 4 → ℂ) → ℂ)
    (s : Fin 4 → ℂ) : ℂ := (q.totient : ℂ)⁻¹ * ∑ ψ : Nonprincipal q, b ψ s * ratio ψ.val s

theorem norm_average_le {q : ℕ} [NeZero q] (b : Nonprincipal q → (Fin 4 → ℂ) → ℂ)
    (s : Fin 4 → ℂ) {A : ℝ} (hb : ∀ ψ, ‖b ψ s‖ ≤ A) :
    ‖average b s‖ ≤ (q.totient : ℝ)⁻¹ * A * ∑ ψ : Nonprincipal q, ‖ratio ψ.val s‖ := by
  rw [average,norm_mul,norm_inv,Complex.norm_natCast]
  apply (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.mpr (Nat.cast_nonneg _))).trans
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr (Nat.cast_nonneg _))
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro ψ _
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (hb ψ) (norm_nonneg _)

theorem continuous_average_slice {q : ℕ} [NeZero q]
    (b : Nonprincipal q → (Fin 4 → ℂ) → ℂ) (σ v : Fin 4 → ℝ)
    (hσ : 1 < σ 0+σ 3) (hb : ∀ ψ, Continuous (fun t : ℝ => b ψ (verticalSlice σ v t))) :
    Continuous (fun t : ℝ => average b (verticalSlice σ v t)) := by
  unfold average
  apply continuous_const.mul
  exact continuous_finsetSum _ (fun ψ _ => (hb ψ).mul (continuous_ratio_slice ψ σ v hσ))

/-- Genuine moment transfer for any continuous arithmetic coefficients bounded on the slice. -/
theorem exists_average_moment_bound (a ε : ℝ) (ha : 1/2 < a) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) [NeZero q] (T : ℝ), 1 ≤ T →
      ∀ (σ v : Fin 4 → ℝ), (∀ i, a ≤ σ i) →
      ∀ (b : Nonprincipal q → (Fin 4 → ℂ) → ℂ),
      (∀ ψ, Continuous (fun t : ℝ => b ψ (verticalSlice σ v t))) →
      ∀ A : ℝ, 0 ≤ A → (∀ ψ t, t ∈ Set.Icc (-T) T → ‖b ψ (verticalSlice σ v t)‖ ≤ A) →
      (∫ t in -T..T, ‖average b (verticalSlice σ v t)‖) ≤
        (q.totient : ℝ)⁻¹ * A * C * ((q : ℝ)*(T+∑ i : Fin 4, |v i|))^(1+ε) := by
  classical
  obtain ⟨C,hC,hbound⟩ := exists_ratio_moment_bound a ε ha hε
  refine ⟨C,hC,?_⟩
  intro q _ T hT σ v hσ b hb A hA hAb
  have hσ' : 1 < σ 0+σ 3 := by linarith [hσ 0,hσ 3]
  have hr (ψ : Nonprincipal q) : Continuous (fun t : ℝ => ‖ratio ψ.val (verticalSlice σ v t)‖) :=
    (continuous_ratio_slice ψ σ v hσ').norm
  have hc := (continuous_average_slice b σ v hσ' hb).norm
  have hsum : Continuous (fun t : ℝ => ∑ ψ : Nonprincipal q, ‖ratio ψ.val (verticalSlice σ v t)‖) :=
    continuous_finsetSum _ (fun ψ _ => hr ψ)
  calc
    _ ≤ ∫ t in -T..T, ((q.totient : ℝ)⁻¹*A)*∑ ψ : Nonprincipal q, ‖ratio ψ.val (verticalSlice σ v t)‖ := by
      apply intervalIntegral.integral_mono_on (by linarith) (hc.intervalIntegrable _ _)
        ((hsum.const_mul _).intervalIntegrable _ _)
      intro t ht
      exact norm_average_le b _ (fun ψ => hAb ψ t ht)
    _ = ((q.totient : ℝ)⁻¹*A)*∑ ψ : Nonprincipal q, ∫ t in -T..T, ‖ratio ψ.val (verticalSlice σ v t)‖ := by
      rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_finsetSum (fun ψ _ => (hr ψ).intervalIntegrable _ _)]
    _ ≤ ((q.totient : ℝ)⁻¹*A)*(C*((q : ℝ)*(T+∑ i : Fin 4, |v i|))^(1+ε)) :=
      mul_le_mul_of_nonneg_left (hbound q T hT σ v hσ) (by positivity)
    _ = _ := by ring

/-- A q^(3/2+δ) arithmetic coefficient estimate implies the desired q^(3/2+ε)
dual-moment strength, with a fully explicit loss budget δ=ε/3. -/
theorem exists_arithmetic_transfer (a ε : ℝ) (ha : 1/2 < a) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) [NeZero q] (T : ℝ), 1 ≤ T →
      ∀ (σ v : Fin 4 → ℝ), (∀ i, a ≤ σ i) →
      ∀ (b : Nonprincipal q → (Fin 4 → ℂ) → ℂ),
      (∀ ψ, Continuous (fun t : ℝ => b ψ (verticalSlice σ v t))) →
      ∀ D : ℝ, 0 ≤ D →
      (∀ ψ t, t ∈ Set.Icc (-T) T → ‖b ψ (verticalSlice σ v t)‖ ≤ D*(q : ℝ)^(3/2+ε/3)) →
      (∫ t in -T..T, ‖average b (verticalSlice σ v t)‖) ≤
        C*D*(q : ℝ)^(3/2+ε)*(T+∑ i : Fin 4, |v i|)^(1+ε) := by
  obtain ⟨C,hC,hb⟩ := exists_average_moment_bound a (ε/3) ha (by positivity)
  obtain ⟨E,hE,he⟩ := TotientLoss.exists_reciprocal_totient_bound (ε/3) (by positivity)
  refine ⟨E*C,mul_pos hE hC,?_⟩
  intro q _ T hT σ v hσ b hbc D hD hbound
  have hq0 : (0 : ℝ) < q := Nat.cast_pos.mpr (NeZero.pos q)
  let R := T+∑ i : Fin 4, |v i|
  have hR : 1 ≤ R := by dsimp [R]; linarith [Finset.sum_nonneg (fun i (_ : i ∈ Finset.univ) => abs_nonneg (v i))]
  have hR0 : 0 ≤ R := zero_le_one.trans hR
  have hpow : (q : ℝ)^(ε/3-1) * (q : ℝ)^(3/2+ε/3) * (q : ℝ)^(1+ε/3) = (q : ℝ)^(3/2+ε) := by
    rw [←Real.rpow_add hq0,←Real.rpow_add hq0]
    congr 1; ring
  have hm := hb q T hT σ v hσ b hbc (D*(q : ℝ)^(3/2+ε/3)) (by positivity) hbound
  calc
    _ ≤ (q.totient : ℝ)⁻¹*(D*(q : ℝ)^(3/2+ε/3))*C*((q : ℝ)*R)^(1+ε/3) := hm
    _ ≤ (E*(q : ℝ)^(ε/3-1))*(D*(q : ℝ)^(3/2+ε/3))*C*((q : ℝ)*R)^(1+ε/3) := by
      gcongr
      exact he q (NeZero.ne q)
    _ = (E*C)*D*(q : ℝ)^(3/2+ε)*R^(1+ε/3) := by
      rw [Real.mul_rpow hq0.le hR0]
      calc
        _ = (E*C)*D*((q : ℝ)^(ε/3-1)*(q : ℝ)^(3/2+ε/3)*(q : ℝ)^(1+ε/3))*R^(1+ε/3) := by ring
        _ = _ := by rw [hpow]
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hR (by linarith)) (by positivity)

end DirichletWeylBound.DualMomentTransfer
