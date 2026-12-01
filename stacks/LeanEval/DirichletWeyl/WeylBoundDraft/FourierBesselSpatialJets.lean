module

public import LeanEval.DirichletWeyl.WeylBoundDraft.BesselKSpatialBounds
public import LeanEval.DirichletWeyl.WeylBoundDraft.EisensteinSpatialKernel
public import LeanEval.DirichletWeyl.WeylBoundDraft.PoincareFourier

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section

namespace DirichletWeylBound.FourierBesselSpatialJets

open Complex BesselKSpatialJets BesselKSpatialBounds EisensteinSpatialKernel

/-- Positive Bessel argument frequency for a nonzero signed Fourier index. -/
def frequency (n : ℤ) : ℝ := 2*Real.pi*|(n : ℝ)|

/-- The actual complex multiplier produced by a horizontal derivative. -/
def omega (n : ℤ) : ℂ := 2*(Real.pi : ℂ)*I*(n : ℂ)

theorem frequency_pos {n : ℤ} (hn : n ≠ 0) : 0 < frequency n := by
  have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast hn
  unfold frequency
  positivity

theorem omega_sq (n : ℤ) : (omega n)^2 = -(frequency n : ℂ)^2 := by
  have habs : ((|(n : ℝ)| : ℝ) : ℂ)^2 = (n : ℂ)^2 := by
    exact_mod_cast sq_abs (n : ℝ)
  simp only [omega,frequency,ofReal_mul,ofReal_ofNat,mul_pow,I_sq,habs]
  ring

theorem norm_omega (n : ℤ) : ‖omega n‖ = frequency n := by
  simp [omega,frequency, Real.pi_pos.le]

theorem hasDerivAt_phase (n : ℤ) (x : ℝ) :
    HasDerivAt (fun x : ℝ => PoincareFourier.phase ((n : ℝ)*x))
      (omega n*PoincareFourier.phase ((n : ℝ)*x)) x := by
  have h := (((hasDerivAt_id x).const_mul (n : ℝ)).ofReal_comp.const_mul
    (2*(Real.pi : ℂ)*I)).cexp
  convert h using 1
  · rfl
  simp only [id_eq,omega,PoincareFourier.phase,ofReal_mul,ofReal_intCast,mul_one]
  ring

/-- The product rule in real coordinates, with the actual continuous linear gradient. -/
theorem hasFDerivAt_separated {f g : ℝ → ℂ} {u v : ℂ} {p : Plane}
    (hf : HasDerivAt f u p.1) (hg : HasDerivAt g v p.2) :
    HasFDerivAt (fun z : Plane => f z.1*g z.2) (gradient (u*g p.2) (f p.1*v)) p := by
  have h := (hf.hasFDerivAt.comp p (hasFDerivAt_fst (𝕜 := ℝ) (p := p))).mul
    (hg.hasFDerivAt.comp p (hasFDerivAt_snd (𝕜 := ℝ) (p := p)))
  refine h.congr_fderiv ?_
  apply ContinuousLinearMap.ext
  intro w
  simp [gradient,real_smul]
  ring

/-- Six explicit jets: value, x, y, xx, xy, yy. -/
def modeJet (n : ℤ) (ν : ℂ) (j : Fin 6) (p : Plane) : ℂ :=
  PoincareFourier.phase ((n : ℝ)*p.1) *
    ![radial ν (frequency n) p.2,omega n*radial ν (frequency n) p.2,
      radial1 ν (frequency n) p.2,(omega n)^2*radial ν (frequency n) p.2,
      omega n*radial1 ν (frequency n) p.2,radial2 ν (frequency n) p.2] j

theorem hasFDerivAt_mode {n : ℤ} (hn : n ≠ 0) (ν : ℂ) (p : Plane) (hp : 0 < p.2) :
    HasFDerivAt (modeJet n ν 0) (gradient (modeJet n ν 1 p) (modeJet n ν 2 p)) p := by
  have h := hasFDerivAt_separated (hasDerivAt_phase n p.1)
    (hasDerivAt_radial ν (frequency_pos hn) hp)
  convert h using 1
  · rfl
  apply ContinuousLinearMap.ext
  intro w
  simp [gradient_apply,modeJet,pow_two,mul_assoc,mul_comm]

theorem hasFDerivAt_mode_x {n : ℤ} (hn : n ≠ 0) (ν : ℂ) (p : Plane) (hp : 0 < p.2) :
    HasFDerivAt (modeJet n ν 1) (gradient (modeJet n ν 3 p) (modeJet n ν 4 p)) p := by
  have h := hasFDerivAt_separated (hasDerivAt_phase n p.1)
    ((hasDerivAt_radial ν (frequency_pos hn) hp).const_mul (omega n))
  convert h using 1
  · rfl
  apply ContinuousLinearMap.ext
  intro w
  simp [gradient_apply,modeJet,pow_two,mul_assoc,mul_left_comm,mul_comm]

theorem hasFDerivAt_mode_y {n : ℤ} (hn : n ≠ 0) (ν : ℂ) (p : Plane) (hp : 0 < p.2) :
    HasFDerivAt (modeJet n ν 2) (gradient (modeJet n ν 4 p) (modeJet n ν 5 p)) p := by
  have h := hasFDerivAt_separated (hasDerivAt_phase n p.1)
    (hasDerivAt_radial1 ν (frequency_pos hn) hp)
  convert h using 1
  · rfl
  apply ContinuousLinearMap.ext
  intro w
  simp [gradient_apply,modeJet,pow_two,mul_assoc,mul_comm]

/-- Every genuine separated Fourier-Bessel mode solves the required eigenfunction equation. -/
theorem mode_eigenvalue {n : ℤ} (hn : n ≠ 0) (ν : ℂ) (p : Plane) (hp : 0 < p.2) :
    -(p.2 : ℂ)^2*(modeJet n ν 3 p+modeJet n ν 5 p) = (1/4-ν^2)*modeJet n ν 0 p := by
  have h := radial_equation ν (frequency_pos hn) hp
  change -(p.2 : ℂ)^2*(PoincareFourier.phase ((n : ℝ)*p.1)*((omega n)^2*radial ν (frequency n) p.2)+
    PoincareFourier.phase ((n : ℝ)*p.1)*radial2 ν (frequency n) p.2) =
      (1/4-ν^2)*(PoincareFourier.phase ((n : ℝ)*p.1)*radial ν (frequency n) p.2)
  rw [omega_sq]
  linear_combination -(PoincareFourier.phase ((n : ℝ)*p.1))*h

/-- Continuity of every second jet follows from the actual Bessel argument derivatives. -/
theorem continuousOn_modeJet {n : ℤ} (hn : n ≠ 0) (ν : ℂ) (j : Fin 6) :
    ContinuousOn (modeJet n ν j) {p : Plane | 0 < p.2} := by
  have hK : ∀ μ : ℂ, ContinuousOn (fun p : Plane => BesselK.K μ (frequency n*p.2)) {p | 0 < p.2} := by
    intro μ
    apply (BesselK.differentiableOn_K_x μ).continuousOn.comp
      (continuous_const.mul continuous_snd).continuousOn
    intro p hp
    exact mul_pos (frequency_pos hn) hp
  have hP : ∀ r : ℂ, ContinuousOn (fun p : Plane => heightPower r p.2) {p | 0 < p.2} :=
    fun r => (continuousOn_heightPower r).comp continuous_snd.continuousOn (fun _ h => h)
  have hphase : Continuous (fun p : Plane => PoincareFourier.phase ((n : ℝ)*p.1)) :=
    PoincareFourier.continuous_phase.comp (continuous_const.mul continuous_fst)
  have hphaseOn : ContinuousOn (fun p : Plane => PoincareFourier.phase ((n : ℝ)*p.1)) {p | 0 < p.2} :=
    hphase.continuousOn
  fin_cases j <;> change ContinuousOn (fun p => _) _ <;>
    dsimp [modeJet,radial,radial1,radial2,K1,K2] <;> fun_prop

/-- Uniform bounds for all six spatial jets on a full positive-height horizontal band. -/
theorem uniform_mode_jets {a b : ℝ} (ha : 0 < a) (R : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℤ, n ≠ 0 → ∀ ν : ℂ, |ν.re| ≤ R →
      ∀ p : Plane, p.2∈Set.Icc a b → ∀ j : Fin 6,
        ‖modeJet n ν j p‖ ≤ C*|(n : ℝ)|^4*Real.exp (-(Real.pi*a)*|(n : ℝ)|) := by
  obtain ⟨C,hC,h⟩ := uniform_radial_jets (b := b) ha R
  refine ⟨C*(1+2*Real.pi)^2,by positivity,?_⟩
  intro n hn ν hν p hp j
  have hn1 : 1 ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs hn
  have hb0 := h |(n : ℝ)| hn1 ν hν p.2 hp 0
  have hb1 := h |(n : ℝ)| hn1 ν hν p.2 hp 1
  have hb2 := h |(n : ℝ)| hn1 ν hν p.2 hp 2
  change ‖radial ν (frequency n) p.2‖ ≤ _ at hb0
  change ‖radial1 ν (frequency n) p.2‖ ≤ _ at hb1
  change ‖radial2 ν (frequency n) p.2‖ ≤ _ at hb2
  have hfreq : 0 ≤ frequency n := (frequency_pos hn).le
  have hfac : 1 ≤ (1+2*Real.pi)^2*|(n : ℝ)|^2 := by nlinarith [Real.pi_pos,sq_nonneg (|(n : ℝ)|-1)]
  have hfac1 : frequency n ≤ (1+2*Real.pi)^2*|(n : ℝ)|^2 := by
    dsimp [frequency]
    nlinarith [Real.pi_pos,sq_nonneg (|(n : ℝ)|-1),sq_nonneg (2*Real.pi*|(n : ℝ)|)]
  have hfac2 : (frequency n)^2 ≤ (1+2*Real.pi)^2*|(n : ℝ)|^2 := by
    dsimp [frequency]
    nlinarith [Real.pi_pos,sq_nonneg (|(n : ℝ)|),sq_nonneg (2*Real.pi*|(n : ℝ)|)]
  have hmain : ((1+2*Real.pi)^2*|(n : ℝ)|^2)*(C*|(n : ℝ)|^2*Real.exp (-(Real.pi*a)*|(n : ℝ)|)) =
      C*(1+2*Real.pi)^2*|(n : ℝ)|^4*Real.exp (-(Real.pi*a)*|(n : ℝ)|) := by ring
  rw [← hmain]
  fin_cases j <;> simp only [modeJet,norm_mul,PoincareFourier.norm_phase,one_mul]
  · change ‖radial ν (frequency n) p.2‖ ≤ _
    simpa only [one_mul] using mul_le_mul hfac hb0 (norm_nonneg _) (by positivity)
  · simpa [norm_mul,norm_omega] using mul_le_mul hfac1 hb0 (norm_nonneg _) (by positivity)
  · change ‖radial1 ν (frequency n) p.2‖ ≤ _
    simpa only [one_mul] using mul_le_mul hfac hb1 (norm_nonneg _) (by positivity)
  · simpa [norm_mul,norm_pow,norm_omega] using mul_le_mul hfac2 hb0 (norm_nonneg _) (by positivity)
  · simpa [norm_mul,norm_omega] using mul_le_mul hfac1 hb1 (norm_nonneg _) (by positivity)
  · change ‖radial2 ν (frequency n) p.2‖ ≤ _
    simpa only [one_mul] using mul_le_mul hfac hb2 (norm_nonneg _) (by positivity)

end DirichletWeylBound.FourierBesselSpatialJets
