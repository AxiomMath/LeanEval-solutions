module

public import LeanEval.DirichletWeyl.WeylBoundDraft.CoupledPoissonDomination

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.CompactCoupledWeight

open Complex MeasureTheory Set Filter CoupledPoissonWeight CoupledPoissonDomination
open scoped Topology ContDiff

/-- A genuine compact smooth spatial cutoff, with its support separated from coordinate zero. -/
structure Cutoff where
  value : Space → ℝ
  smooth : ContDiff ℝ ∞ value
  compact : HasCompactSupport value
  lower : Fin 3 → ℝ
  lower_pos : ∀ i, 0 < lower i
  support_lower : ∀ x, value x ≠ 0 → ∀ i, lower i ≤ x i

/-- The original coupled integrand with an arbitrary admissible spatial cutoff. -/
def spatial {q : ℕ} (φ : Cutoff) (χ : DirichletCharacter ℂ q) (t d c : ℝ)
    (B : ℝ → ℂ) (x : Space) : ℂ :=
  (φ.value x : ℂ) * amplitude χ t d c B x

theorem positivePoint_eq (φ : Cutoff) {x : Space} (hx : φ.value x ≠ 0) :
    CoupledPoissonDomination.positivePoint φ.lower x = x := by
  ext i
  exact positiveClip_eq (φ.lower_pos i) (φ.support_lower x hx i)

/-- The cutoff makes the smooth positive extension exactly equal to the actual weight everywhere. -/
theorem spatial_eq_extended {q : ℕ} (φ : Cutoff) (χ : DirichletCharacter ℂ q) (t d c : ℝ)
    (B : ℝ → ℂ) : spatial φ χ t d c B = fun x => (φ.value x : ℂ) *
      (GL2AFEWeight.weight χ 1 t (firstVariable q (CoupledPoissonDomination.positivePoint φ.lower x)) *
       GL2AFEWeight.weight χ 2 t (secondVariable q d (CoupledPoissonDomination.positivePoint φ.lower x)) *
       B (besselArgument c (CoupledPoissonDomination.positivePoint φ.lower x))) := by
  funext x
  by_cases hx : φ.value x = 0
  · simp only [spatial,hx,Complex.ofReal_zero,zero_mul]
  · simp only [positivePoint_eq φ hx,spatial,amplitude,afePair]

theorem contDiff_spatial {q : ℕ} [NeZero q] (φ : Cutoff) (χ : DirichletCharacter ℂ q) (t : ℝ)
    {d c : ℝ} (hd : 0 < d) (hc : 0 < c) (B : ℝ → ℂ)
    (hB : ContDiffOn ℝ ∞ B (Ioi 0)) : ContDiff ℝ ∞ (spatial φ χ t d c B) := by
  rw [spatial_eq_extended]
  apply (Complex.ofRealCLM.contDiff.comp φ.smooth).mul
  apply ContDiff.mul
  · apply ContDiff.mul
    · exact (GL2AFEWeightDerivative.contDiffOn_weight χ 1 (by norm_num) t).comp_contDiff
        (contDiff_extended_first q φ.lower) (fun x => firstVariable_pos (positivePoint_pos φ.lower_pos x))
    · exact (GL2AFEWeightDerivative.contDiffOn_weight χ 2 (by norm_num) t).comp_contDiff
        (contDiff_extended_second q d φ.lower) (fun x => secondVariable_pos hd (positivePoint_pos φ.lower_pos x))
  · exact hB.comp_contDiff (contDiff_extended_bessel c φ.lower_pos)
      (fun x => besselArgument_pos hc (positivePoint_pos φ.lower_pos x))

theorem expJetsOn_spatial_compact {q : ℕ} [NeZero q] (φ : Cutoff) (χ : DirichletCharacter ℂ q)
    {d c : ℝ} (hd : 0 < d) (hc : 0 < c) (B : ℝ → ℝ → ℂ)
    (hB : ∀ t, ContDiffOn ℝ ∞ (B t) (Ioi 0))
    (hb : ∀ a : ℝ, 0 < a → ExpJetsOn (Ici a) B) :
    ExpJetsOn (tsupport φ.value) (fun t => spatial φ χ t d c (B t)) := by
  let f1 := fun x => firstVariable q (CoupledPoissonDomination.positivePoint φ.lower x)
  let f2 := fun x => secondVariable q d (CoupledPoissonDomination.positivePoint φ.lower x)
  let f3 := fun x => besselArgument c (CoupledPoissonDomination.positivePoint φ.lower x)
  have hs1 := contDiff_extended_first q φ.lower
  have hs2 := contDiff_extended_second q d φ.lower
  have hs3 := contDiff_extended_bessel c φ.lower_pos
  have hp1 : ∀ x, 0 < f1 x := fun x => firstVariable_pos (positivePoint_pos φ.lower_pos x)
  have hp2 : ∀ x, 0 < f2 x := fun x => secondVariable_pos hd (positivePoint_pos φ.lower_pos x)
  have hp3 : ∀ x, 0 < f3 x := fun x => besselArgument_pos hc (positivePoint_pos φ.lower_pos x)
  have hv1 (t : ℝ) : ContDiff ℝ ∞ (fun x => GL2AFEWeight.weight χ 1 t (f1 x)) :=
    (GL2AFEWeightDerivative.contDiffOn_weight χ 1 (by norm_num) t).comp_contDiff hs1 hp1
  have hv2 (t : ℝ) : ContDiff ℝ ∞ (fun x => GL2AFEWeight.weight χ 2 t (f2 x)) :=
    (GL2AFEWeightDerivative.contDiffOn_weight χ 2 (by norm_num) t).comp_contDiff hs2 hp2
  have hv3 (t : ℝ) : ContDiff ℝ ∞ (fun x => B t (f3 x)) := (hB t).comp_contDiff hs3 hp3
  have hb1 := expJetsOn_comp φ.compact hs1 hp1
    (fun t => GL2AFEWeightDerivative.contDiffOn_weight χ 1 (by norm_num) t)
    (fun a ha => expJetsOn_weight χ 1 (by norm_num) ha)
  have hb2 := expJetsOn_comp φ.compact hs2 hp2
    (fun t => GL2AFEWeightDerivative.contDiffOn_weight χ 2 (by norm_num) t)
    (fun a ha => expJetsOn_weight χ 2 (by norm_num) ha)
  have hb3 := expJetsOn_comp φ.compact hs3 hp3 hB hb
  have hsC : ContDiff ℝ ∞ (fun x => (φ.value x : ℂ)) := Complex.ofRealCLM.contDiff.comp φ.smooth
  have hh := expJetsOn_mul (fun _ => hsC) (fun t => (hv1 t |>.mul (hv2 t)).mul (hv3 t))
    (expJetsOn_fixed φ.compact hsC)
    (expJetsOn_mul (fun t => (hv1 t).mul (hv2 t)) hv3
      (expJetsOn_mul hv1 hv2 hb1 hb2) hb3)
  simpa only [spatial_eq_extended,f1,f2,f3] using hh

theorem spatial_support_subset {q : ℕ} (φ : Cutoff) (χ : DirichletCharacter ℂ q) (t d c : ℝ)
    (B : ℝ → ℂ) : Function.support (spatial φ χ t d c B) ⊆ Function.support φ.value := by
  intro x hx h0
  apply hx
  simp only [spatial,h0,Complex.ofReal_zero,zero_mul]

theorem expJetsOn_spatial {q : ℕ} [NeZero q] (φ : Cutoff) (χ : DirichletCharacter ℂ q)
    {d c : ℝ} (hd : 0 < d) (hc : 0 < c) (B : ℝ → ℝ → ℂ)
    (hB : ∀ t, ContDiffOn ℝ ∞ (B t) (Ioi 0))
    (hb : ∀ a : ℝ, 0 < a → ExpJetsOn (Ici a) B) :
    ExpJetsOn univ (fun t => spatial φ χ t d c (B t)) := by
  intro n
  obtain ⟨C,A,hC,hA,hh⟩ := expJetsOn_spatial_compact φ χ hd hc B hB hb n
  refine ⟨C,A,hC,hA,?_⟩
  intro k hk t x _
  by_cases hx : x ∈ tsupport φ.value
  · exact hh k hk t x hx
  · have he : iteratedFDeriv ℝ k (spatial φ χ t d c (B t)) x = 0 := by
      by_contra hn
      exact hx (closure_mono (spatial_support_subset φ χ t d c (B t)) (support_iteratedFDeriv_subset k hn))
    rw [he,norm_zero]
    positivity

theorem measurable_spatial {q : ℕ} [NeZero q] (φ : Cutoff) (χ : DirichletCharacter ℂ q)
    {d c : ℝ} (hd : 0 < d) (hc : 0 < c) (B : ℝ → ℝ → ℂ)
    (hm : ∀ x : ℝ, 0 < x → Measurable (fun t => B t x)) (x : Space) :
    Measurable (fun t => spatial φ χ t d c (B t) x) := by
  simp only [spatial_eq_extended]
  exact measurable_const.mul (((DiagonalMoment.measurable_weight χ 1
    (firstVariable_pos (positivePoint_pos φ.lower_pos x))).mul (DiagonalMoment.measurable_weight χ 2
      (secondVariable_pos hd (positivePoint_pos φ.lower_pos x)))).mul
        (hm _ (besselArgument_pos hc (positivePoint_pos φ.lower_pos x))))

def integrand {q : ℕ} (φ : Cutoff) (χ : DirichletCharacter ℂ q) (T d c : ℝ)
    (B : ℝ → ℝ → ℂ) (t : ℝ) (x : Space) : ℂ :=
  (spectralFactor T t : ℂ) * spatial φ χ t d c (B t) x

def integrated {q : ℕ} (φ : Cutoff) (χ : DirichletCharacter ℂ q) (T d c : ℝ)
    (B : ℝ → ℝ → ℂ) (x : Space) : ℂ := ∫ t, integrand φ χ T d c B t x

theorem contDiff_integrand {q : ℕ} [NeZero q] (φ : Cutoff) (χ : DirichletCharacter ℂ q) (T t : ℝ)
    {d c : ℝ} (hd : 0 < d) (hc : 0 < c) (B : ℝ → ℝ → ℂ)
    (hB : ∀ t, ContDiffOn ℝ ∞ (B t) (Ioi 0)) : ContDiff ℝ ∞ (integrand φ χ T d c B t) :=
  contDiff_const.mul (contDiff_spatial φ χ t hd hc (B t) (hB t))

theorem dominatedJets {q : ℕ} [NeZero q] (φ : Cutoff) (χ : DirichletCharacter ℂ q)
    {T d c : ℝ} (hT : 0 < T) (hd : 0 < d) (hc : 0 < c) (B : ℝ → ℝ → ℂ)
    (hB : ∀ t, ContDiffOn ℝ ∞ (B t) (Ioi 0))
    (hm : ∀ x : ℝ, 0 < x → Measurable (fun t => B t x))
    (hb : ∀ a : ℝ, 0 < a → ExpJetsOn (Ici a) B) : DominatedJets (integrand φ χ T d c B) := by
  have hmeas (x : Space) : StronglyMeasurable (fun t => integrand φ χ T d c B t x) := by
    apply Measurable.stronglyMeasurable
    exact (by unfold spectralFactor; fun_prop : Measurable (fun t : ℝ => (spectralFactor T t : ℂ))).mul
      (measurable_spatial φ χ hd hc B hm x)
  have hs (t : ℝ) := contDiff_integrand φ χ T t hd hc B hB
  refine ⟨fun k x => (stronglyMeasurable_iteratedFDeriv _ hmeas hs k x).aestronglyMeasurable,?_⟩
  intro k
  obtain ⟨C,A,hC,hA,hh⟩ := expJetsOn_spatial φ χ hd hc B hB hb k
  refine ⟨fun t => C*(|spectralFactor T t| * Real.exp (A*|t|)),
    (integrable_spectral_envelope hT hA).const_mul C,?_⟩
  intro t x
  have he : integrand φ χ T d c B t = (spectralFactor T t : ℂ) • spatial φ χ t d c (B t) := rfl
  rw [he,iteratedFDeriv_const_smul_apply
    ((contDiff_spatial φ χ t hd hc (B t) (hB t)).of_le (by simp)).contDiffAt,
    norm_smul,Complex.norm_real,Real.norm_eq_abs]
  calc
    _ ≤ |spectralFactor T t| *(C*Real.exp (A*|t|)) :=
      mul_le_mul_of_nonneg_left (hh k le_rfl t x (mem_univ _)) (abs_nonneg _)
    _ = _ := by ring

theorem hasCompactSupport_integrated {q : ℕ} (φ : Cutoff) (χ : DirichletCharacter ℂ q)
    (T d c : ℝ) (B : ℝ → ℝ → ℂ) : HasCompactSupport (integrated φ χ T d c B) := by
  apply φ.compact.mono
  intro x hx h0
  apply hx
  change (∫ t, integrand φ χ T d c B t x) = 0
  simp only [integrand,spatial,h0,Complex.ofReal_zero,zero_mul,mul_zero,integral_zero]

/-- The actual parameter integral converges before it is treated as a Schwartz function. -/
theorem integrable_integrand {q : ℕ} [NeZero q] (φ : Cutoff) (χ : DirichletCharacter ℂ q)
    {T d c : ℝ} (hT : 0 < T) (hd : 0 < d) (hc : 0 < c) (B : ℝ → ℝ → ℂ)
    (hB : ∀ t, ContDiffOn ℝ ∞ (B t) (Ioi 0))
    (hm : ∀ x : ℝ, 0 < x → Measurable (fun t => B t x))
    (hb : ∀ a : ℝ, 0 < a → ExpJetsOn (Ici a) B) (x : Space) :
    Integrable (fun t => integrand φ χ T d c B t x) := by
  have hj := dominatedJets φ χ hT hd hc B hB hm hb
  obtain ⟨g,hg,hgF⟩ := hj.2 0
  have hi : Integrable (fun t => iteratedFDeriv ℝ 0 (integrand φ χ T d c B t) x) :=
    hg.mono' (hj.1 0 x) (Eventually.of_forall (fun t => hgF t x))
  have h := (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 0 => Space) ℂ (fun i => Fin.elim0 i)).integrable_comp hi
  change Integrable (fun t : ℝ => iteratedFDeriv ℝ 0 (integrand φ χ T d c B t) x (fun i => Fin.elim0 i)) at h
  simpa only [iteratedFDeriv_zero_apply] using h

theorem contDiff_integrated {q : ℕ} [NeZero q] (φ : Cutoff) (χ : DirichletCharacter ℂ q)
    {T d c : ℝ} (hT : 0 < T) (hd : 0 < d) (hc : 0 < c) (B : ℝ → ℝ → ℂ)
    (hB : ∀ t, ContDiffOn ℝ ∞ (B t) (Ioi 0))
    (hm : ∀ x : ℝ, 0 < x → Measurable (fun t => B t x))
    (hb : ∀ a : ℝ, 0 < a → ExpJetsOn (Ici a) B) : ContDiff ℝ ∞ (integrated φ χ T d c B) := by
  have hj := dominatedJets φ χ hT hd hc B hB hm hb
  exact contDiff_integral_of_dominated_jets _ (fun t => contDiff_integrand φ χ T t hd hc B hB) hj.1 hj.2

/-- Actual integrated Schwartz kernel; every analytic domination requirement is proved above. -/
def schwartz {q : ℕ} [NeZero q] (φ : Cutoff) (χ : DirichletCharacter ℂ q)
    {T d c : ℝ} (hT : 0 < T) (hd : 0 < d) (hc : 0 < c) (B : ℝ → ℝ → ℂ)
    (hB : ∀ t, ContDiffOn ℝ ∞ (B t) (Ioi 0))
    (hm : ∀ x : ℝ, 0 < x → Measurable (fun t => B t x))
    (hb : ∀ a : ℝ, 0 < a → ExpJetsOn (Ici a) B) : SchwartzMap Space ℂ :=
  (hasCompactSupport_integrated φ χ T d c B).toSchwartzMap
    (contDiff_integrated φ χ hT hd hc B hB hm hb)

end DirichletWeylBound.CompactCoupledWeight
