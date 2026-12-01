module

public import LeanEval.DirichletWeyl.WeylBoundDraft.PrincipalDualRegularization
public import LeanEval.DirichletWeyl.WeylBoundDraft.HCoarseGrowth
public import LeanEval.DirichletWeyl.WeylBoundDraft.ZetaAFEKernel

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.PrincipalCoarseGrowth

open Complex Real PrincipalDualRegularization

variable {q : ℕ} [NeZero q]

/-- Exact filled Euler-product identity, including the value at the removed pole. -/
theorem regL_eq_euler (s : ℂ) :
    regL q s = (∏ p ∈ q.primeFactors, (1-(p : ℂ)^(-s)))*riemannZeta₁ s := by
  by_cases hs : s = 1
  · subst s
    simp [regL_one,residue_eq_primeFactors,riemannZeta₁_one,Complex.cpow_neg_one]
  · rw [regL_of_ne_one q hs]
    change (s-1)*DirichletCharacter.LFunctionTrivChar q s = _
    rw [DirichletCharacter.LFunctionTrivChar_eq_mul_riemannZeta hs,
      riemannZeta_eq_inv_sub_mul hs]
    field_simp

omit [NeZero q] in
/-- The finite missing-Euler-factor product has a coarse fixed-conductor bound. -/
theorem norm_euler_le {s : ℂ} (hs : 0 ≤ s.re) :
    ‖∏ p ∈ q.primeFactors, (1-(p : ℂ)^(-s))‖ ≤ (2 : ℝ)^q.primeFactors.card := by
  rw [norm_prod]
  calc
    _ ≤ ∏ _p ∈ q.primeFactors, (2 : ℝ) := by
      apply Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
      intro p hp
      have hp0 := (Nat.prime_of_mem_primeFactors hp).ne_zero
      have hn : ‖(p : ℂ)^(-s)‖ ≤ 1 := by
        simpa using HCoarseGrowth.norm_nat_cpow_le hp0 hs
      calc
        _ ≤ 1+‖(p : ℂ)^(-s)‖ := by simpa using norm_sub_le (1 : ℂ) ((p : ℂ)^(-s))
        _ ≤ 2 := by linarith
    _ = _ := by simp

/-- Actual pole-removed principal L-functions have quadratic growth, including at s=1. -/
theorem norm_regL_le {s : ℂ} (hs : 1/2 ≤ s.re) :
    ‖regL q s‖ ≤ (3*(2 : ℝ)^q.primeFactors.card)*(1+‖s‖)^2 := by
  rw [regL_eq_euler,norm_mul]
  calc
    _ ≤ (2 : ℝ)^q.primeFactors.card*(3*(1+‖s‖)^2) :=
      mul_le_mul (norm_euler_le (by linarith)) (ZetaAFEKernel.norm_regularized_zeta_le hs)
        (norm_nonneg _) (by positivity)
    _ = _ := by ring

/-- All four actual filled factors have degree-eight growth. -/
theorem norm_numerator_le (s : Fin 4 → ℂ) (hs : ∀ i, 1/2 ≤ (s i).re) :
    ‖numerator q s‖ ≤ (3*(2 : ℝ)^q.primeFactors.card)^4*(1+‖s‖)^8 := by
  simp only [numerator,norm_prod]
  calc
    _ ≤ ∏ _i : Fin 4, (3*(2 : ℝ)^q.primeFactors.card)*(1+‖s‖)^2 := by
      apply Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
      intro i _
      exact (norm_regL_le (hs i)).trans (by gcongr; exact norm_le_pi_norm s i)
    _ = _ := by simp; ring

/-- Genuine regularized principal H has unconditional fixed-conductor polynomial growth
through every coordinate pole plane in the right product half-plane. -/
theorem exists_regularized_bound (hq : q.IsCubeFree') (χ : DirichletCharacter ℂ q)
    (hχ : χ.IsPrimitive) {a : ℝ} (ha : 1/2 < a) :
    ∃ C : ℝ, 0 < C ∧ ∀ s : Fin 4 → ℂ, (∀ i, a ≤ (s i).re) →
      ‖regularized χ s‖ ≤ C*(1+‖s‖)^8 := by
  obtain ⟨B,hB,hbound⟩ := HCoarseGrowth.exists_naturalSeries_bound hq χ hχ ha
  let D := (3*(2 : ℝ)^q.primeFactors.card)^4
  let C := (q.totient : ℝ)⁻¹*B*D*rightLineMajorant (2*a)
  have hC : 0 ≤ C := by
    dsimp [C,D]
    exact mul_nonneg (by positivity) (rightLineMajorant_nonneg _)
  refine ⟨C+1,by positivity,?_⟩
  intro s hs
  have hden : ‖((1 : DirichletCharacter ℂ q).LFunction (s 0+s 3))⁻¹‖ ≤ rightLineMajorant (2*a) :=
    ReciprocalL.norm_inv_LFunction_le (by linarith) 1 (by simp only [Complex.add_re]; linarith [hs 0,hs 3])
  rw [regularized,div_eq_mul_inv,norm_mul,norm_mul,norm_mul,norm_inv,Complex.norm_natCast]
  calc
    _ ≤ ((q.totient : ℝ)⁻¹*B)*(D*(1+‖s‖)^8)*rightLineMajorant (2*a) :=
      mul_le_mul (mul_le_mul
        (mul_le_mul_of_nonneg_left (hbound 1 s hs) (by positivity))
        (norm_numerator_le s (fun i => ha.le.trans (hs i)))
        (norm_nonneg _) (by positivity)) hden (norm_nonneg _) (by positivity)
    _ = C*(1+‖s‖)^8 := by dsimp [C]; ring
    _ ≤ (C+1)*(1+‖s‖)^8 := by gcongr; linarith

/-- Explicit norm control for a single coordinate on a bounded real strip. -/
theorem one_add_norm_update_le (s : Fin 4 → ℂ) (j : Fin 4) (u v x t : ℝ)
    (hx : x ∈ Set.uIcc u v) :
    1+‖Function.update s j ((x : ℂ)+(t : ℂ)*I)‖ ≤
      (2+‖s‖+|u|+|v|)*(1+|t|) := by
  have hxabs : |x| ≤ |u|+|v| := by
    rcases le_total u v with huv | hvu
    · have h := abs_le_max_abs_abs (show u ≤ x by simpa [min_eq_left huv] using hx.1)
        (show x ≤ v by simpa [max_eq_right huv] using hx.2)
      exact h.trans (max_le (by linarith [abs_nonneg v]) (by linarith [abs_nonneg u]))
    · have h := abs_le_max_abs_abs (show v ≤ x by simpa [min_eq_right hvu] using hx.1)
        (show x ≤ u by simpa [max_eq_left hvu] using hx.2)
      exact h.trans (max_le (by linarith [abs_nonneg u]) (by linarith [abs_nonneg v]))
  have hn : ‖Function.update s j ((x : ℂ)+(t : ℂ)*I)‖ ≤ ‖s‖+|u|+|v|+|t| := by
    apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
    intro i
    by_cases hij : i = j
    · subst i
      rw [Function.update_self]
      have h : ‖(x : ℂ)+(t : ℂ)*I‖ ≤ |x|+|t| := by simpa using norm_add_le (x : ℂ) ((t : ℂ)*I)
      linarith [norm_nonneg s]
    · rw [Function.update_of_ne hij]
      have h := norm_le_pi_norm s i
      linarith [abs_nonneg u,abs_nonneg v,abs_nonneg t]
  nlinarith [norm_nonneg s,abs_nonneg u,abs_nonneg v,abs_nonneg t]

/-- The actual filled principal expression has uniform eighth-degree growth on a coordinate strip. -/
theorem exists_regularized_update_bound (hq : q.IsCubeFree') (χ : DirichletCharacter ℂ q)
    (hχ : χ.IsPrimitive) {a : ℝ} (ha : 1/2 < a)
    (s : Fin 4 → ℂ) (hs : ∀ i, a ≤ (s i).re) (j : Fin 4)
    (u v : ℝ) (hu : a ≤ u) (hv : a ≤ v) :
    ∃ C : ℝ, 0 < C ∧ ∀ x ∈ Set.uIcc u v, ∀ t : ℝ,
      ‖regularized χ (Function.update s j ((x : ℂ)+(t : ℂ)*I))‖ ≤ C*(1+|t|)^8 := by
  obtain ⟨C,hC,hbound⟩ := exists_regularized_bound hq χ hχ ha
  let K : ℝ := 2+‖s‖+|u|+|v|
  have hK : 0 < K := by dsimp [K]; positivity
  refine ⟨C*K^8,mul_pos hC (by positivity),?_⟩
  intro x hx t
  have hreal : ∀ i, a ≤ (Function.update s j ((x : ℂ)+(t : ℂ)*I) i).re := by
    intro i
    by_cases hij : i = j
    · subst i
      simpa using (le_min hu hv).trans hx.1
    · simpa [Function.update_of_ne hij] using hs i
  calc
    _ ≤ C*(1+‖Function.update s j ((x : ℂ)+(t : ℂ)*I)‖)^8 := hbound _ hreal
    _ ≤ C*(K*(1+|t|))^8 := by
      gcongr
      exact one_add_norm_update_le s j u v x t hx
    _ = _ := by rw [mul_pow,mul_assoc]

end DirichletWeylBound.PrincipalCoarseGrowth
