module

public import LeanEval.DirichletWeyl.WeylBoundDraft.EisensteinCriticalLine

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section

namespace DirichletWeylBound.EisensteinBareFourier

open Complex EisensteinSpatialKernel EisensteinFrequencyAmplitude EisensteinNonzeroQuotient
open EisensteinCoefficientUniform EisensteinNonzeroContinuation FourierBesselSpatialJets
open BesselKSpatialJets EisensteinNonzeroLSeries

/-- The divisor amplitude before dividing by its Dirichlet L-function. -/
def bareAmplitude {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (n : ℤ) (s : ℂ) : ℂ :=
  divisorPolynomial (χ^2) n (2*s)*((|(n : ℝ)| : ℝ) : ℂ)^(s-1/2)

theorem compact_bareAmplitude_bound {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {K : Set ℂ} (hK : IsCompact K) :
    ∃ D : ℝ, 0 ≤ D ∧ ∃ k : ℕ, ∀ n : ℤ, n ≠ 0 → ∀ s∈K,
      ‖bareAmplitude χ n s‖ ≤ D*|(n : ℝ)|^k := by
  obtain ⟨R,hR⟩ := hK.bddAbove_image (show ContinuousOn (fun s : ℂ => |(s-1/2).re|) K by fun_prop)
  refine ⟨(q : ℝ),by positivity,⌈2*R⌉₊+1+⌈R⌉₊,?_⟩
  intro n hn s hs
  have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast hn
  have hn1 : 1 ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs hn
  have hsr : |(s-1/2).re| ≤ R := hR ⟨s,hs,rfl⟩
  have hz : (1-2*s).re ≤ (⌈2*R⌉₊ : ℝ) := by
    have hc := Nat.le_ceil (2*R)
    have hsr0 : |s.re-1/2| ≤ R := by simpa using hsr
    have hlow := neg_le_abs (s.re-1/2)
    simp
    linarith
  have hpoly := divisorPolynomial_bound (χ^2) n ⌈2*R⌉₊ hz
  have hp : ‖((|(n : ℝ)| : ℝ) : ℂ)^(s-1/2)‖ ≤ |(n : ℝ)|^⌈R⌉₊ := by
    rw [norm_cpow_eq_rpow_re_of_pos (abs_pos.mpr hnR),← Real.rpow_natCast]
    apply Real.rpow_le_rpow_of_exponent_le hn1
    exact ((le_abs_self _).trans hsr).trans (Nat.le_ceil R)
  rw [bareAmplitude]
  simp only [norm_mul]
  calc
    _ ≤ ((q : ℝ)*|(n : ℝ)|^(⌈2*R⌉₊+1))*|(n : ℝ)|^⌈R⌉₊ := by gcongr
    _ = _ := by rw [pow_add]; ring

/-- Six bare spatial jets; the zero frequency is omitted. -/
def bareJet {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (n : ℤ) (s : ℂ)
    (j : Fin 6) (p : Plane) : ℂ :=
  if n=0 then 0 else bareAmplitude χ n s*modeJet n (s-1/2) j p

/-- The literal Fourier series free of reciprocal L-functions. -/
def barePart {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (s : ℂ) (p : Plane) : ℂ :=
  ∑' n : ℤ, bareJet χ n s 0 p

theorem compact_bareJet_bound {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {K : Set ℂ} (hK : IsCompact K)
    {a b : ℝ} (ha : 0 < a) :
    ∃ D : ℝ, 0 ≤ D ∧ ∃ k : ℕ, ∀ n : ℤ, ∀ s∈K, ∀ p : Plane,
      p.2∈Set.Icc a b → ∀ j : Fin 6,
      ‖bareJet χ n s j p‖ ≤ D*|(n : ℝ)|^k*Real.exp (-(Real.pi*a)*|(n : ℝ)|) := by
  obtain ⟨D,hD,k,hA⟩ := compact_bareAmplitude_bound χ hK
  obtain ⟨R,hR⟩ := hK.bddAbove_image (show ContinuousOn (fun s : ℂ => |(s-1/2).re|) K by fun_prop)
  obtain ⟨C,hC,hmode⟩ := uniform_mode_jets (b := b) ha R
  refine ⟨D*C,by positivity,k+4,?_⟩
  intro n s hs p hp j
  by_cases hn : n = 0
  · simp only [bareJet,hn,ite_true,norm_zero]
    positivity
  · rw [bareJet,ite_eq_right hn,norm_mul]
    calc
      _ ≤ (D*|(n : ℝ)|^k)*(C*|(n : ℝ)|^4*Real.exp (-(Real.pi*a)*|(n : ℝ)|)) :=
        mul_le_mul (hA n hn s hs) (hmode n hn (s-1/2) (hR ⟨s,hs,rfl⟩) p hp j)
          (norm_nonneg _) (by positivity)
      _ = _ := by rw [pow_add]; ring

/-- One summable signed-index majorant controls all six derivatives at once. -/
theorem compact_bare_majorant {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {K : Set ℂ} (hK : IsCompact K)
    {a b : ℝ} (ha : 0 < a) :
    ∃ M : ℤ → ℝ, Summable M ∧ ∀ n s, s∈K → ∀ p : Plane,
      p.2∈Set.Icc a b → ∀ j : Fin 6, ‖bareJet χ n s j p‖ ≤ M n := by
  obtain ⟨D,hD,k,hbound⟩ := compact_bareJet_bound χ hK ha
  refine ⟨fun n => D*|(n : ℝ)|^k*Real.exp (-(Real.pi*a)*|(n : ℝ)|),?_,hbound⟩
  simpa only [mul_assoc] using (BesselKFourierDecay.summable_int_pow_mul_exp k
    (by positivity : 0 < Real.pi*a)).mul_left D

/-- The bare value summand is entire in the spectral parameter on positive heights. -/
theorem differentiable_bareJet_zero {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (n : ℤ) {p : Plane} (hp : 0 < p.2) :
    Differentiable ℂ (fun s => bareJet χ n s 0 p) := by
  intro s
  by_cases hn : n=0
  · simp only [bareJet,hn,ite_true]
    exact differentiableAt_const _
  have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast hn
  have hnC : ((|(n : ℝ)| : ℝ) : ℂ) ≠ 0 := by exact_mod_cast abs_ne_zero.mpr hnR
  have harg : 0 < 2*Real.pi*|(n : ℝ)| * p.2 := by positivity
  have htwo : DifferentiableAt ℂ (fun u : ℂ => 2*u) s := (differentiableAt_const (2 : ℂ)).mul differentiableAt_id
  have hpoly := (differentiableAt_divisorPolynomial (χ^2) n (2*s)).comp s htwo
  have hexp : DifferentiableAt ℂ (fun u : ℂ => u-1/2) s := differentiableAt_id.sub_const _
  have hpow := hexp.const_cpow (.inl hnC)
  have hK := (BesselK.differentiable_K_order harg (s-1/2)).comp s hexp
  have h := (((hpoly.mul hpow).mul_const (Real.sqrt p.2 : ℂ)).mul hK).mul_const
    (PoincareFourier.phase ((n : ℝ)*p.1))
  convert! h using 1
  funext u
  simp only [bareJet,ite_eq_right hn]
  change bareAmplitude χ n u*(PoincareFourier.phase ((n : ℝ)*p.1)*radial (u-1/2) (frequency n) p.2) = _
  rw [radial_eq _ _ hp]
  unfold bareAmplitude frequency
  dsimp only [Function.comp_apply, Pi.mul_apply]
  ring

/-- Normal convergence of the bare series holds on the entire spectral plane. -/
theorem locally_uniform_bare {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {p : Plane} (hp : 0 < p.2) :
    SummableLocallyUniformlyOn (fun n : ℤ => fun s : ℂ => bareJet χ n s 0 p) Set.univ := by
  apply SummableLocallyUniformlyOn_of_locally_bounded isOpen_univ
  intro K _hKs hK
  obtain ⟨M,hM,hbound⟩ := compact_bare_majorant χ hK (b := p.2) hp
  exact ⟨M,hM,fun n s hs => hbound n s hs p ⟨le_rfl,le_rfl⟩ 0⟩

theorem analytic_barePart {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {p : Plane} (hp : 0 < p.2) : AnalyticOnNhd ℂ (fun s => barePart χ s p) Set.univ := by
  apply DifferentiableOn.analyticOnNhd _ isOpen_univ
  exact (locally_uniform_bare χ hp).differentiableOn isOpen_univ
    (fun n s _ => differentiable_bareJet_zero χ n hp s)

/-- Factorization is termwise algebra, so it does not assume spectral nonvanishing. -/
theorem nonzeroPart_eq_prefactor_mul {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (s : ℂ) {p : Plane} (hp : 0 < p.2) :
    nonzeroPart χ s p = prefactor χ s*barePart χ s p := by
  rw [barePart,← tsum_mul_left]
  apply tsum_congr
  intro n
  rw [← EisensteinFourierJetBounds.termJet_zero_eq χ n s p hp]
  by_cases hn : n=0
  · simp [EisensteinFourierJetBounds.termJet,bareJet,hn]
  · simp only [EisensteinFourierJetBounds.termJet,bareJet,ite_eq_right hn]
    unfold amplitude bareAmplitude
    ring

end DirichletWeylBound.EisensteinBareFourier
