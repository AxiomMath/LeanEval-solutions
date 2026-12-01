module

public import LeanEval.DirichletWeyl.WeylBoundDraft.EisensteinNonzeroContinuation
public import LeanEval.DirichletWeyl.WeylBoundDraft.EisensteinScattering
public import LeanEval.DirichletWeyl.WeylBoundDraft.EisensteinFourierExpansion

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section

namespace DirichletWeylBound.EisensteinContinuation

open Complex EisensteinCoefficientUniform EisensteinNonzeroContinuation EisensteinScattering
open scoped Topology

/-- The holomorphic factor of the secondary constant term, with its exact level normalization. -/
def scatteringFactor {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (s : ℂ) : ℂ :=
  squareIndicator χ * ((Real.sqrt Real.pi : ℂ)*Gamma (s-1/2)/Gamma s) *
    ((q.totient : ℂ)/(q : ℂ)^(2*s))/(1 : DirichletCharacter ℂ q).LFunction (2*s)

theorem differentiableAt_scatteringFactor {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {s : ℂ} (hs : 1/2 < s.re) : DifferentiableAt ℂ (scatteringFactor χ) s := by
  have htwo : DifferentiableAt ℂ (fun u : ℂ => 2*u) s := (differentiableAt_const (2 : ℂ)).mul differentiableAt_id
  have hq : (q : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne q
  have hqpow := htwo.const_cpow (.inl hq)
  have hgamma : DifferentiableAt ℂ (fun u : ℂ => Gamma (u-1/2)) s := by
    apply (differentiableAt_Gamma (s-1/2) ?_).comp s (differentiableAt_id.sub_const _)
    intro m hm
    have he := congrArg Complex.re hm
    simp at he
    have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    linarith
  have hpre : DifferentiableAt ℂ
      (fun u : ℂ => (Real.sqrt Real.pi : ℂ)*Gamma (u-1/2)/Gamma u) s := by
    simpa only [div_eq_mul_inv] using! (hgamma.const_mul _).mul (differentiable_one_div_Gamma s)
  have hne : 2*s ≠ 1 := by
    intro h
    have he := congrArg Complex.re h
    simp at he
    linarith
  have hL := (DirichletCharacter.differentiableAt_LFunction (1 : DirichletCharacter ℂ q) (2*s) (.inl hne)).comp s htwo
  exact ((hpre.const_mul _).mul ((differentiableAt_const _).div hqpow
    (Complex.cpow_ne_zero_iff.mpr (.inl hq)))).div hL
      (EisensteinTwistedMoebius.LFunction_ne_zero _ (by simp; linarith))

/-- Literal continuation of the previously evaluated constant Fourier coefficient. -/
def constantTerm {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (s : ℂ) (y : ℝ) : ℂ :=
  (y : ℂ)^s + scatteringFactor χ s * (y : ℂ)^(1-s) * riemannZeta (2*s-1)

theorem constantTerm_eq_scattering {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (s : ℂ) (y : ℝ) : constantTerm χ s y = (y : ℂ)^s +
      squareIndicator χ * ((Real.sqrt Real.pi : ℂ)*Gamma (s-1/2)/Gamma s) *
      (y : ℂ)^(1-s) * (((q.totient : ℂ)/(q : ℂ)^(2*s)) *
        riemannZeta (2*s-1)/(1 : DirichletCharacter ℂ q).LFunction (2*s)) := by
  unfold constantTerm scatteringFactor
  ring

theorem constantTerm_eq_constantCoefficient {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) {s : ℂ} (hs : 1 < s.re) {y : ℝ} (hy : 0 < y) :
    constantTerm χ s y = EisensteinFourier.constantCoefficient χ s y hy := by
  rw [constantTerm_eq_scattering,constantCoefficient_scattering χ hs y hy]

/-- The sole possible constant-term pole in the larger half-plane is excluded here. -/
def continuationDomain : Set ℂ := {s | 1/2 < s.re ∧ s ≠ 1}

theorem isOpen_continuationDomain : IsOpen continuationDomain :=
  isOpen_spectralDomain.inter isOpen_ne

theorem differentiableAt_constantTerm {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {s : ℂ} (hs : s ∈ continuationDomain) {y : ℝ} (hy : 0 < y) :
    DifferentiableAt ℂ (fun u => constantTerm χ u y) s := by
  have hyC : (y : ℂ) ≠ 0 := by exact_mod_cast hy.ne'
  have hz : 2*s-1 ≠ 1 := by intro h; apply hs.2; linear_combination h/2
  have harg : DifferentiableAt ℂ (fun u : ℂ => 2*u-1) s :=
    ((differentiableAt_const (2 : ℂ)).mul differentiableAt_id).sub_const _
  exact (differentiableAt_id.const_cpow (.inl hyC)).add
    (((differentiableAt_scatteringFactor χ hs.1).mul
      (((differentiableAt_const (1 : ℂ)).sub differentiableAt_id).const_cpow (.inl hyC))).mul
        ((differentiableAt_riemannZeta hz).comp s harg))

theorem continuousOn_constantTerm_height {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (s : ℂ) :
    ContinuousOn (constantTerm χ s) (Set.Ioi 0) := by
  intro y hy
  exact ((Complex.continuousAt_ofReal_cpow_const y s (.inr (ne_of_gt hy))).add
    (((Complex.continuousAt_ofReal_cpow_const y (1-s) (.inr (ne_of_gt hy))).const_mul _).mul_const _)).continuousWithinAt

/-- The whole continued Eisenstein Fourier series with the exact scattering constant term. -/
def continuedE {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (s : ℂ) (p : ℝ × ℝ) : ℂ :=
  constantTerm χ s p.2 + nonzeroPart χ s p

/-- Holomorphy of the actual full continuation away from its sole possible pole. -/
theorem analyticOnNhd_continuedE {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {p : ℝ × ℝ} (hp : 0 < p.2) :
    AnalyticOnNhd ℂ (fun s => continuedE χ s p) continuationDomain := by
  apply DifferentiableOn.analyticOnNhd _ isOpen_continuationDomain
  intro s hs
  exact ((differentiableAt_constantTerm χ hs hp).add
    ((analyticOnNhd_nonzeroPart χ hp s hs.1).differentiableAt)).differentiableWithinAt

theorem continuousOn_continuedE {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {s : ℂ} (hs : 1/2 < s.re) : ContinuousOn (continuedE χ s) spatialDomain :=
  ((continuousOn_constantTerm_height χ s).comp continuous_snd.continuousOn (fun _ h => h)).add
    (continuousOn_nonzeroPart χ hs)

theorem periodic_continuedE {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (s : ℂ) (y : ℝ) : Function.Periodic (fun x : ℝ => continuedE χ s (x,y)) 1 := by
  intro x
  exact congrArg (fun w => constantTerm χ s y+w) (periodic_nonzeroPart χ s y x)

/-- Exact equality with the genuine old Eisenstein function on its convergence half-plane. -/
theorem continuedE_eq_eisenstein {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {s : ℂ} (hs : 1 < s.re) (x y : ℝ) (hy : 0 < y) :
    continuedE χ s (x,y) = NonholomorphicEisenstein.eisenstein χ s (PoincareFourier.point x y hy) := by
  rw [EisensteinFourierExpansion.eisenstein_eq_tsum_fourier χ hs y hy x]
  have hsum : Summable (fun n : ℤ => EisensteinNonzeroFourier.fourierCoefficient χ s n y hy *
      PoincareFourier.phase ((n : ℝ)*x)) := by
    apply Summable.of_norm
    simpa only [norm_mul,PoincareFourier.norm_phase,mul_one] using
      EisensteinFourierExpansion.summable_norm_coefficients χ hs y hy
  rw [hsum.tsum_eq_add_tsum_ite 0]
  simp only [Int.cast_zero,zero_mul,
    show PoincareFourier.phase 0 = 1 by simp [PoincareFourier.phase],mul_one,
    EisensteinNonzeroFourier.fourierCoefficient_zero]
  rw [continuedE,constantTerm_eq_constantCoefficient χ hs hy]
  congr 1
  apply tsum_congr
  intro n
  by_cases hn : n = 0
  · simp [nonzeroTerm,hn]
  · simp only [nonzeroTerm,ite_eq_right hn]
    rw [EisensteinNonzeroQuotient.fourierCoefficient_quotient χ hs hn y hy]

end DirichletWeylBound.EisensteinContinuation
