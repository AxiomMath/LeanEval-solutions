module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AdmissibleShortJointCoupledWeight
public import LeanEval.DirichletWeyl.WeylBoundDraft.AdmissibleShortDyadicWeight
public import LeanEval.DirichletWeyl.WeylBoundDraft.JointModulusFourier
public import LeanEval.DirichletWeyl.WeylBoundDraft.DyadicFourierRescale

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.AdmissibleShortJointFourier
open Complex MeasureTheory Set Filter CoupledPoissonWeight CoupledPoissonDomination
open CompactCoupledWeight
open scoped Topology ContDiff FourierTransform RealInnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] [FiniteDimensional ℝ H]

/-- The actual Fourier kernel is smooth along every globally smooth positive modulus family. -/
theorem contDiff_fourier_comp {q : ℕ} [NeZero q] (φ : Cutoff) (χ : DirichletCharacter ℂ q)
    (T : ℝ) {Δ d : ℝ} (hΔ : 0 < Δ) (hd : 0 < d) {c : H → ℝ} {ξ : H → Space}
    (hc : ContDiff ℝ ∞ c) (hξ : ContDiff ℝ ∞ ξ) (hp : ∀ p, 0 < c p)
    (B : ℝ → ℝ → ℂ) (hB : ∀ t, ContDiffOn ℝ ∞ (B t) (Ioi 0))
    (hm : ∀ x : ℝ, 0 < x → Measurable (fun t => B t x))
    (hb : ∀ a : ℝ, 0 < a → PolynomialCoupledJets.JetsOn (Ici a) B) :
    ContDiff ℝ ∞ (fun p => 𝓕 (AdmissibleShortCompactWeight.integrated φ χ T Δ d (c p) B) (ξ p)) := by
  let F : H × Space → ℂ := fun p =>
    Complex.exp ((-2*Real.pi*⟪p.2,ξ p.1⟫ : ℝ) * Complex.I) *
      AdmissibleShortCompactWeight.integrated φ χ T Δ d (c p.1) B p.2
  have hF : ContDiff ℝ ∞ F := by
    apply ContDiff.mul
    · exact Complex.contDiff_exp.comp
        ((Complex.ofRealCLM.contDiff.comp
          (contDiff_const.mul (contDiff_snd.inner ℝ (hξ.comp contDiff_fst)))).mul contDiff_const)
    · exact AdmissibleShortJointCoupledWeight.contDiff_integrated_comp φ χ T hΔ hd
        (hc.comp contDiff_fst) contDiff_snd (fun p => hp p.1) B hB hm hb
  have hh := JointSmoothIntegral.contDiff_integral_uniform_support volume hF φ.compact
    (fun p x hx => by
      have he : φ.value x = 0 := image_eq_zero_of_notMem_tsupport hx
      simp only [F,AdmissibleShortCompactWeight.integrated,AdmissibleShortCompactWeight.integrand,spatial,he,Complex.ofReal_zero,zero_mul,mul_zero,integral_zero])
  simpa only [Real.fourier_eq',smul_eq_mul,F] using hh

/-- Genuine joint modulus-frequency regularity, with only a positive modulus restriction. -/
theorem contDiffOn_fourier {q : ℕ} [NeZero q] (φ : Cutoff) (χ : DirichletCharacter ℂ q)
    (T : ℝ) {Δ d : ℝ} (hΔ : 0 < Δ) (hd : 0 < d)
    (B : ℝ → ℝ → ℂ) (hB : ∀ t, ContDiffOn ℝ ∞ (B t) (Ioi 0))
    (hm : ∀ x : ℝ, 0 < x → Measurable (fun t => B t x))
    (hb : ∀ a : ℝ, 0 < a → PolynomialCoupledJets.JetsOn (Ici a) B) :
    ContDiffOn ℝ ∞ (fun p : ℝ × Space => 𝓕 (AdmissibleShortCompactWeight.integrated φ χ T Δ d p.1 B) p.2)
      {p | 0 < p.1} := by
  intro p hp
  have ha : 0 < p.1/2 := half_pos hp
  have hs := contDiff_fourier_comp φ χ T hΔ hd
    ((contDiff_positiveClip (p.1/2)).comp contDiff_fst) contDiff_snd
    (fun z => (half_pos ha).trans_le (positiveClip_lower ha z.1)) B hB hm hb
  apply ContDiffAt.contDiffWithinAt
  apply hs.contDiffAt.congr_of_eventuallyEq
  have hh : ∀ᶠ z : ℝ × Space in 𝓝 p, p.1/2 < z.1 :=
    (continuous_fst.tendsto p).eventually (Ioi_mem_nhds (by linarith : p.1/2 < p.1))
  filter_upwards [hh] with z hz
  simp only [Function.comp_apply,positiveClip_eq ha hz.le]

lemma contDiffOn_weight {q : ℕ}[NeZero q](χ : DirichletCharacter ℂ q)(T : ℝ)
    {Δ d : ℝ}(hΔ : 0<Δ)(hd : 0<d)(n : DyadicSeries.Scale)(b : Bool) :
    ContDiffOn ℝ ∞ (fun p : ℝ×Space => 𝓕 (AdmissibleShortDyadicWeight.weight χ T Δ d p.1 n b) p.2)
      {p | 0<p.1} := by
  have h := contDiffOn_fourier (NormalizedDyadicWeight.cutoff n) χ T hΔ hd
    (AdmissibleShortDyadicWeight.kernel b) (AdmissibleShortDyadicWeight.kernel_smooth b)
    (fun _ hx => AdmissibleShortDyadicWeight.kernel_measurable b hx)
    (fun _ ha => AdmissibleShortDyadicWeight.kernel_jets b ha)
  have he (p : ℝ×Space) :
      𝓕 (AdmissibleShortDyadicWeight.weight χ T Δ d p.1 n b) p.2 =
        AdmissibleShortDyadicWeight.coefficient b *
          𝓕 (AdmissibleShortCompactWeight.integrated (NormalizedDyadicWeight.cutoff n) χ T Δ d p.1
            (AdmissibleShortDyadicWeight.kernel b)) p.2 := by
    exact DyadicFourierRescale.fourier_const_smul _ _ _
  simp_rw [he]
  exact contDiffOn_const.mul h

/-- Literal NEWtest four-variable Fourier weight at a positive real complementary modulus. -/
def four {q : ℕ}(χ : DirichletCharacter ℂ q)(b : Bool)(T Δ d : ℝ)(n : DyadicSeries.Scale)
    (ε : Fin 3→ℝ)(x : JointModulusFourier.FourSpace) : ℂ :=
  𝓕 (AdmissibleShortDyadicWeight.weight χ T Δ d ((q:ℝ)*x 3) n b)
    (JointModulusFourier.signedFrequency q ε x)

lemma contDiffOn_four {q : ℕ}[NeZero q](χ : DirichletCharacter ℂ q)(b : Bool)(T : ℝ)
    {Δ d : ℝ}(hΔ : 0<Δ)(hd : 0<d)(n : DyadicSeries.Scale)(ε : Fin 3→ℝ) :
    ContDiffOn ℝ ∞ (four χ b T Δ d n ε) (ProductMellin.positive (d:=4)) := by
  unfold four
  have hq : (0:ℝ)<q := Nat.cast_pos.mpr (NeZero.pos q)
  have hc : ContDiffOn ℝ ∞ (fun x : JointModulusFourier.FourSpace => (q:ℝ)*x 3) ProductMellin.positive :=
    contDiffOn_const.mul (ProductMellin.contDiff_coordinate 3).contDiffOn
  have hpair : ContDiffOn ℝ ∞
      (fun x : JointModulusFourier.FourSpace => ((q:ℝ)*x 3,JointModulusFourier.signedFrequency q ε x))
      ProductMellin.positive := hc.prodMk (JointModulusFourier.contDiffOn_signedFrequency (q:=q) ε)
  have hh := (contDiffOn_weight χ T hΔ hd n b).comp hpair (fun x hx => mul_pos hq (hx 3))
  simpa only [Function.comp_def] using hh

end DirichletWeylBound.AdmissibleShortJointFourier
