module

public import LeanEval.DirichletWeyl.WeylBoundDraft.JointSmoothIntegral
public import LeanEval.DirichletWeyl.WeylBoundDraft.JointJetBounds
public import LeanEval.DirichletWeyl.WeylBoundDraft.CompactCoupledWeight
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.JointCoupledWeight
open Complex MeasureTheory Set Filter CoupledPoissonWeight CoupledPoissonDomination
open CompactCoupledWeight
open scoped Topology ContDiff

variable {H : Type*}

/-- A genuine modulus-dependent spatial family, before spectral integration. -/
def family {q : ℕ} (φ : Cutoff) (χ : DirichletCharacter ℂ q) (d : ℝ)
    (c : H → ℝ) (s : H → Space) (B : ℝ → ℝ → ℂ) (t : ℝ) (p : H) : ℂ :=
  spatial φ χ t d (c p) (B t) (s p)

theorem family_eq_extended {q : ℕ} (φ : Cutoff) (χ : DirichletCharacter ℂ q) (d : ℝ)
    (c : H → ℝ) (s : H → Space) (B : ℝ → ℝ → ℂ) (t : ℝ) :
    family φ χ d c s B t = fun p => (φ.value (s p) : ℂ) *
      (GL2AFEWeight.weight χ 1 t (firstVariable q (positivePoint φ.lower (s p))) *
       GL2AFEWeight.weight χ 2 t (secondVariable q d (positivePoint φ.lower (s p))) *
       B t (besselArgument (c p) (positivePoint φ.lower (s p)))) := by
  funext p
  exact congrFun (spatial_eq_extended φ χ t d (c p) (B t)) (s p)

variable [NormedAddCommGroup H] [NormedSpace ℝ H]

theorem contDiff_bessel_comp (φ : Cutoff) {c : H → ℝ} {s : H → Space}
    (hc : ContDiff ℝ ∞ c) (hs : ContDiff ℝ ∞ s) (hp : ∀ p, 0 < c p) :
    ContDiff ℝ ∞ (fun p => besselArgument (c p) (positivePoint φ.lower (s p))) := by
  have hh := ((contDiff_extended_bessel 1 φ.lower_pos).comp hs).div hc
    (fun p => (hp p).ne')
  have e : (fun p => besselArgument (c p) (positivePoint φ.lower (s p))) =
      ((fun x => besselArgument 1 (positivePoint φ.lower x)) ∘ s) / c := by
    funext p
    simp only [besselArgument,div_one,Function.comp_apply,Pi.div_apply]
  rw [e]
  exact hh

theorem contDiff_family {q : ℕ} [NeZero q] (φ : Cutoff) (χ : DirichletCharacter ℂ q)
    {d : ℝ} (hd : 0 < d) {c : H → ℝ} {s : H → Space}
    (hc : ContDiff ℝ ∞ c) (hs : ContDiff ℝ ∞ s) (hp : ∀ p, 0 < c p)
    (B : ℝ → ℝ → ℂ) (hB : ∀ t, ContDiffOn ℝ ∞ (B t) (Ioi 0)) (t : ℝ) :
    ContDiff ℝ ∞ (family φ χ d c s B t) := by
  rw [family_eq_extended]
  apply (Complex.ofRealCLM.contDiff.comp (φ.smooth.comp hs)).mul
  apply ContDiff.mul
  · exact ((GL2AFEWeightDerivative.contDiffOn_weight χ 1 (by norm_num) t).comp_contDiff
      ((contDiff_extended_first q φ.lower).comp hs)
      (fun p => firstVariable_pos (positivePoint_pos φ.lower_pos (s p)))).mul
      ((GL2AFEWeightDerivative.contDiffOn_weight χ 2 (by norm_num) t).comp_contDiff
      ((contDiff_extended_second q d φ.lower).comp hs)
      (fun p => secondVariable_pos hd (positivePoint_pos φ.lower_pos (s p))))
  · exact (hB t).comp_contDiff (contDiff_bessel_comp φ hc hs hp)
      (fun p => besselArgument_pos (hp p) (positivePoint_pos φ.lower_pos (s p)))

theorem expJetsOn_family {q : ℕ} [NeZero q] (φ : Cutoff) (χ : DirichletCharacter ℂ q)
    {d : ℝ} (hd : 0 < d) {c : H → ℝ} {s : H → Space}
    (hc : ContDiff ℝ ∞ c) (hs : ContDiff ℝ ∞ s) (hp : ∀ p, 0 < c p)
    (B : ℝ → ℝ → ℂ) (hB : ∀ t, ContDiffOn ℝ ∞ (B t) (Ioi 0))
    (hb : ∀ a : ℝ, 0 < a → ExpJetsOn (Ici a) B) {K : Set H} (hK : IsCompact K) :
    ExpJetsOn K (family φ χ d c s B) := by
  let f1 := fun p => firstVariable q (positivePoint φ.lower (s p))
  let f2 := fun p => secondVariable q d (positivePoint φ.lower (s p))
  let f3 := fun p => besselArgument (c p) (positivePoint φ.lower (s p))
  have hs1 := (contDiff_extended_first q φ.lower).comp hs
  have hs2 := (contDiff_extended_second q d φ.lower).comp hs
  have hs3 := contDiff_bessel_comp φ hc hs hp
  have hp1 : ∀ p, 0 < f1 p := fun p => firstVariable_pos (positivePoint_pos φ.lower_pos (s p))
  have hp2 : ∀ p, 0 < f2 p := fun p => secondVariable_pos hd (positivePoint_pos φ.lower_pos (s p))
  have hp3 : ∀ p, 0 < f3 p := fun p => besselArgument_pos (hp p) (positivePoint_pos φ.lower_pos (s p))
  have hv1 (t : ℝ) : ContDiff ℝ ∞ (fun p => GL2AFEWeight.weight χ 1 t (f1 p)) :=
    (GL2AFEWeightDerivative.contDiffOn_weight χ 1 (by norm_num) t).comp_contDiff hs1 hp1
  have hv2 (t : ℝ) : ContDiff ℝ ∞ (fun p => GL2AFEWeight.weight χ 2 t (f2 p)) :=
    (GL2AFEWeightDerivative.contDiffOn_weight χ 2 (by norm_num) t).comp_contDiff hs2 hp2
  have hv3 (t : ℝ) : ContDiff ℝ ∞ (fun p => B t (f3 p)) := (hB t).comp_contDiff hs3 hp3
  have hb1 := JointJetBounds.expJetsOn_comp hK hs1 hp1
    (fun t => GL2AFEWeightDerivative.contDiffOn_weight χ 1 (by norm_num) t)
    (fun a ha => expJetsOn_weight χ 1 (by norm_num) ha)
  have hb2 := JointJetBounds.expJetsOn_comp hK hs2 hp2
    (fun t => GL2AFEWeightDerivative.contDiffOn_weight χ 2 (by norm_num) t)
    (fun a ha => expJetsOn_weight χ 2 (by norm_num) ha)
  have hb3 := JointJetBounds.expJetsOn_comp hK hs3 hp3 hB hb
  have hsC : ContDiff ℝ ∞ (fun p => (φ.value (s p) : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (φ.smooth.comp hs)
  have hh := JointJetBounds.expJetsOn_mul (fun _ => hsC)
    (fun t => (hv1 t |>.mul (hv2 t)).mul (hv3 t)) (expJetsOn_fixed hK hsC)
    (JointJetBounds.expJetsOn_mul (fun t => (hv1 t).mul (hv2 t)) hv3
      (JointJetBounds.expJetsOn_mul hv1 hv2 hb1 hb2) hb3)
  change ExpJetsOn K (fun t => family φ χ d c s B t)
  simp_rw [family_eq_extended]
  exact hh

variable [FiniteDimensional ℝ H]

/-- A compact parameter cutoff makes the actual spectral derivative envelopes global. -/
theorem hasFTaylorSeries_localized {q : ℕ} [NeZero q] (φ : Cutoff) (χ : DirichletCharacter ℂ q)
    {T d : ℝ} (hT : 0 < T) (hd : 0 < d) {c : H → ℝ} {s : H → Space}
    (hc : ContDiff ℝ ∞ c) (hs : ContDiff ℝ ∞ s) (hp : ∀ p, 0 < c p)
    (B : ℝ → ℝ → ℂ) (hB : ∀ t, ContDiffOn ℝ ∞ (B t) (Ioi 0))
    (hm : ∀ x : ℝ, 0 < x → Measurable (fun t => B t x))
    (hb : ∀ a : ℝ, 0 < a → ExpJetsOn (Ici a) B)
    {ψ : H → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hψK : HasCompactSupport ψ) :
    HasFTaylorSeriesUpTo ∞
      (fun p => ∫ t, (spectralFactor T t : ℂ) * ((ψ p : ℂ) * family φ χ d c s B t p))
      (fun p k => ∫ t, iteratedFDeriv ℝ k
        (fun z => (spectralFactor T t : ℂ) * ((ψ z : ℂ) * family φ χ d c s B t z)) p) := by
  let F := fun t p => (ψ p : ℂ) * family φ χ d c s B t p
  have hF (t : ℝ) : ContDiff ℝ ∞ (F t) :=
    (Complex.ofRealCLM.contDiff.comp hψ).mul (contDiff_family φ χ hd hc hs hp B hB t)
  have he : ExpJetsOn (tsupport ψ) F := JointJetBounds.expJetsOn_mul
    (fun _ => Complex.ofRealCLM.contDiff.comp hψ) (contDiff_family φ χ hd hc hs hp B hB)
    (expJetsOn_fixed hψK (Complex.ofRealCLM.contDiff.comp hψ))
    (expJetsOn_family φ χ hd hc hs hp B hB hb hψK)
  have hall : ExpJetsOn univ F := by
    intro n
    obtain ⟨C,A,hC,hA,hbF⟩ := he n
    refine ⟨C,A,hC,hA,?_⟩
    intro k hk t p _
    by_cases hpK : p ∈ tsupport ψ
    · exact hbF k hk t p hpK
    · have hz : iteratedFDeriv ℝ k (F t) p = 0 := by
        by_contra hn
        apply hpK
        apply closure_mono _ (support_iteratedFDeriv_subset k hn)
        intro z hz h0
        exact hz (by simp only [F,h0,Complex.ofReal_zero,zero_mul])
      rw [hz,norm_zero]
      positivity
  have hmeas (p : H) : StronglyMeasurable
      (fun t => (spectralFactor T t : ℂ) * F t p) := by
    apply Measurable.stronglyMeasurable
    exact (by unfold spectralFactor; fun_prop : Measurable (fun t : ℝ => (spectralFactor T t : ℂ))).mul
      (measurable_const.mul (measurable_spatial φ χ hd (hp p) B hm (s p)))
  have hG (t : ℝ) : ContDiff ℝ ∞ (fun p => (spectralFactor T t : ℂ) * F t p) :=
    contDiff_const.mul (hF t)
  apply JointSmoothIntegral.hasFTaylorSeries_integral_of_dominated_jets volume
    (fun t p => (spectralFactor T t : ℂ) * F t p) hG
  · intro k p
    exact (JointSmoothIntegral.stronglyMeasurable_iteratedFDeriv _ hmeas hG k p).aestronglyMeasurable
  · intro k
    obtain ⟨C,A,hC,hA,hbF⟩ := hall k
    refine ⟨fun t => C*(|spectralFactor T t| * Real.exp (A*|t|)),
      (integrable_spectral_envelope hT hA).const_mul C, ?_⟩
    intro t p
    change ‖iteratedFDeriv ℝ k ((spectralFactor T t : ℂ) • F t) p‖ ≤ _
    rw [iteratedFDeriv_const_smul_apply ((hF t).of_le (by simp)).contDiffAt,
      norm_smul,Complex.norm_real,Real.norm_eq_abs]
    calc
      _ ≤ |spectralFactor T t| * (C*Real.exp (A*|t|)) :=
        mul_le_mul_of_nonneg_left (hbF k le_rfl t p (mem_univ _)) (abs_nonneg _)
      _ = _ := by ring

/-- Smoothness in arbitrary finite-dimensional parameters comes from the localized derivative integrals. -/
theorem contDiff_integrated_comp {q : ℕ} [NeZero q] (φ : Cutoff) (χ : DirichletCharacter ℂ q)
    {T d : ℝ} (hT : 0 < T) (hd : 0 < d) {c : H → ℝ} {s : H → Space}
    (hc : ContDiff ℝ ∞ c) (hs : ContDiff ℝ ∞ s) (hp : ∀ p, 0 < c p)
    (B : ℝ → ℝ → ℂ) (hB : ∀ t, ContDiffOn ℝ ∞ (B t) (Ioi 0))
    (hm : ∀ x : ℝ, 0 < x → Measurable (fun t => B t x))
    (hb : ∀ a : ℝ, 0 < a → ExpJetsOn (Ici a) B) :
    ContDiff ℝ ∞ (fun p => integrated φ χ T d (c p) B (s p)) := by
  rw [contDiff_iff_contDiffAt]
  intro p
  let ψ : ContDiffBump p := ⟨1,2,by norm_num,by norm_num⟩
  have hj := hasFTaylorSeries_localized φ χ hT hd hc hs hp B hB hm hb
    ψ.contDiff ψ.hasCompactSupport
  apply hj.contDiff.contDiffAt.congr_of_eventuallyEq
  filter_upwards [ψ.eventuallyEq_one] with z hz
  simp only [hz,Pi.one_apply,Complex.ofReal_one,one_mul,family,integrated,integrand]

end DirichletWeylBound.JointCoupledWeight
