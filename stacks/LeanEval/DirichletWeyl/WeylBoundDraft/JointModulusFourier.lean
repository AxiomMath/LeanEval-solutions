module

public import LeanEval.DirichletWeyl.WeylBoundDraft.JointCoupledWeight
public import LeanEval.DirichletWeyl.WeylBoundDraft.NormalizedDyadicWeight
public import LeanEval.DirichletWeyl.WeylBoundDraft.ProductMellin

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.JointModulusFourier
open Complex MeasureTheory Set Filter CoupledPoissonWeight CoupledPoissonDomination
open CompactCoupledWeight
open scoped Topology ContDiff FourierTransform RealInnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] [FiniteDimensional ℝ H]

/-- The actual Fourier kernel is smooth along every globally smooth positive modulus family. -/
theorem contDiff_fourier_comp {q : ℕ} [NeZero q] (φ : Cutoff) (χ : DirichletCharacter ℂ q)
    {T d : ℝ} (hT : 0 < T) (hd : 0 < d) {c : H → ℝ} {ξ : H → Space}
    (hc : ContDiff ℝ ∞ c) (hξ : ContDiff ℝ ∞ ξ) (hp : ∀ p, 0 < c p)
    (B : ℝ → ℝ → ℂ) (hB : ∀ t, ContDiffOn ℝ ∞ (B t) (Ioi 0))
    (hm : ∀ x : ℝ, 0 < x → Measurable (fun t => B t x))
    (hb : ∀ a : ℝ, 0 < a → ExpJetsOn (Ici a) B) :
    ContDiff ℝ ∞ (fun p => 𝓕 (integrated φ χ T d (c p) B) (ξ p)) := by
  let F : H × Space → ℂ := fun p =>
    Complex.exp ((-2*Real.pi*⟪p.2,ξ p.1⟫ : ℝ) * Complex.I) *
      integrated φ χ T d (c p.1) B p.2
  have hF : ContDiff ℝ ∞ F := by
    apply ContDiff.mul
    · exact Complex.contDiff_exp.comp
        ((Complex.ofRealCLM.contDiff.comp
          (contDiff_const.mul (contDiff_snd.inner ℝ (hξ.comp contDiff_fst)))).mul contDiff_const)
    · exact JointCoupledWeight.contDiff_integrated_comp φ χ hT hd
        (hc.comp contDiff_fst) contDiff_snd (fun p => hp p.1) B hB hm hb
  have hh := JointSmoothIntegral.contDiff_integral_uniform_support volume hF φ.compact
    (fun p x hx => by
      have he : φ.value x = 0 := image_eq_zero_of_notMem_tsupport hx
      simp only [F,integrated,integrand,spatial,he,Complex.ofReal_zero,zero_mul,mul_zero,integral_zero])
  simpa only [Real.fourier_eq',smul_eq_mul,F] using hh

/-- Genuine joint modulus-frequency regularity, with only a positive modulus restriction. -/
theorem contDiffOn_fourier {q : ℕ} [NeZero q] (φ : Cutoff) (χ : DirichletCharacter ℂ q)
    {T d : ℝ} (hT : 0 < T) (hd : 0 < d)
    (B : ℝ → ℝ → ℂ) (hB : ∀ t, ContDiffOn ℝ ∞ (B t) (Ioi 0))
    (hm : ∀ x : ℝ, 0 < x → Measurable (fun t => B t x))
    (hb : ∀ a : ℝ, 0 < a → ExpJetsOn (Ici a) B) :
    ContDiffOn ℝ ∞ (fun p : ℝ × Space => 𝓕 (integrated φ χ T d p.1 B) p.2)
      {p | 0 < p.1} := by
  intro p hp
  have ha : 0 < p.1/2 := half_pos hp
  have hs := contDiff_fourier_comp φ χ hT hd
    ((contDiff_positiveClip (p.1/2)).comp contDiff_fst) contDiff_snd
    (fun z => (half_pos ha).trans_le (positiveClip_lower ha z.1)) B hB hm hb
  apply ContDiffAt.contDiffWithinAt
  apply hs.contDiffAt.congr_of_eventuallyEq
  have hh : ∀ᶠ z : ℝ × Space in 𝓝 p, p.1/2 < z.1 :=
    (continuous_fst.tendsto p).eventually (Ioi_mem_nhds (by linarith : p.1/2 < p.1))
  filter_upwards [hh] with z hz
  simp only [Function.comp_apply,positiveClip_eq ha hz.le]

theorem contDiffOn_plus {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {T d : ℝ} (hT : 0 < T) (hd : 0 < d) (n : DyadicSeries.Scale) :
    ContDiffOn ℝ ∞ (fun p : ℝ × Space => 𝓕 (NormalizedDyadicWeight.plus χ T d p.1 n) p.2)
      {p | 0 < p.1} :=
  contDiffOn_fourier (NormalizedDyadicWeight.cutoff n) χ hT hd plusKernel contDiffOn_plusKernel
    (fun _ hx => measurable_plusKernel hx) (fun _ ha => expJetsOn_plusKernel ha)

theorem contDiffOn_minus {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {T d : ℝ} (hT : 0 < T) (hd : 0 < d) (n : DyadicSeries.Scale) :
    ContDiffOn ℝ ∞ (fun p : ℝ × Space => 𝓕 (NormalizedDyadicWeight.minus χ T d p.1 n) p.2)
      {p | 0 < p.1} :=
  contDiffOn_fourier (NormalizedDyadicWeight.cutoff n) χ hT hd minusKernel contDiffOn_minusKernel
    (fun _ hx => measurable_minusKernel hx) (fun _ ha => expJetsOn_minusKernel ha)

abbrev FourSpace := EuclideanSpace ℝ (Fin 4)

/-- Signed spatial frequency with a genuinely real fourth coordinate. -/
def signedFrequency (q : ℕ) (ε : Fin 3 → ℝ) (x : FourSpace) : Space :=
  WithLp.toLp 2 (fun i => ε i * x i.castSucc / ((q : ℝ) * x 3))

theorem contDiffOn_signedFrequency {q : ℕ} [NeZero q] (ε : Fin 3 → ℝ) :
    ContDiffOn ℝ ∞ (signedFrequency q ε) (ProductMellin.positive (d := 4)) := by
  have hq : (0 : ℝ) < q := Nat.cast_pos.mpr (NeZero.pos q)
  apply PiLp.contDiff_toLp.comp_contDiffOn
  apply contDiffOn_pi.mpr
  intro i
  exact (contDiffOn_const.mul (ProductMellin.contDiff_coordinate i.castSucc).contDiffOn).div
    (contDiffOn_const.mul (ProductMellin.contDiff_coordinate 3).contDiffOn)
    (fun x hx => (mul_pos hq (hx 3)).ne')

def fourPlus {q : ℕ} (χ : DirichletCharacter ℂ q) (T d : ℝ)
    (n : DyadicSeries.Scale) (ε : Fin 3 → ℝ) (x : FourSpace) : ℂ :=
  𝓕 (NormalizedDyadicWeight.plus χ T d ((q : ℝ)*x 3) n) (signedFrequency q ε x)

def fourMinus {q : ℕ} (χ : DirichletCharacter ℂ q) (T d : ℝ)
    (n : DyadicSeries.Scale) (ε : Fin 3 → ℝ) (x : FourSpace) : ℂ :=
  𝓕 (NormalizedDyadicWeight.minus χ T d ((q : ℝ)*x 3) n) (signedFrequency q ε x)

theorem contDiffOn_fourPlus {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {T d : ℝ} (hT : 0 < T) (hd : 0 < d) (n : DyadicSeries.Scale) (ε : Fin 3 → ℝ) :
    ContDiffOn ℝ ∞ (fourPlus χ T d n ε) (ProductMellin.positive (d := 4)) := by
  unfold fourPlus
  have hq : (0 : ℝ) < q := Nat.cast_pos.mpr (NeZero.pos q)
  have hc : ContDiffOn ℝ ∞ (fun x : FourSpace => (q : ℝ)*x 3) ProductMellin.positive :=
    contDiffOn_const.mul (ProductMellin.contDiff_coordinate 3).contDiffOn
  have hpair : ContDiffOn ℝ ∞
      (fun x : FourSpace => ((q : ℝ)*x 3,signedFrequency q ε x)) ProductMellin.positive :=
    hc.prodMk (contDiffOn_signedFrequency (q := q) ε)
  have hh := (contDiffOn_plus χ hT hd n).comp hpair
    (fun x hx => mul_pos hq (hx 3))
  simpa only [Function.comp_def] using hh

theorem contDiffOn_fourMinus {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {T d : ℝ} (hT : 0 < T) (hd : 0 < d) (n : DyadicSeries.Scale) (ε : Fin 3 → ℝ) :
    ContDiffOn ℝ ∞ (fourMinus χ T d n ε) (ProductMellin.positive (d := 4)) := by
  unfold fourMinus
  have hq : (0 : ℝ) < q := Nat.cast_pos.mpr (NeZero.pos q)
  have hc : ContDiffOn ℝ ∞ (fun x : FourSpace => (q : ℝ)*x 3) ProductMellin.positive :=
    contDiffOn_const.mul (ProductMellin.contDiff_coordinate 3).contDiffOn
  have hpair : ContDiffOn ℝ ∞
      (fun x : FourSpace => ((q : ℝ)*x 3,signedFrequency q ε x)) ProductMellin.positive :=
    hc.prodMk (contDiffOn_signedFrequency (q := q) ε)
  have hh := (contDiffOn_minus χ hT hd n).comp hpair
    (fun x hx => mul_pos hq (hx 3))
  simpa only [Function.comp_def] using hh

end DirichletWeylBound.JointModulusFourier
