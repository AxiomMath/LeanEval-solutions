module

public import LeanEval.DirichletWeyl.WeylBoundDraft.TriplePhaseGaussianLogJets
public import LeanEval.DirichletWeyl.WeylBoundDraft.PartialJetNorm

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
open Complex MeasureTheory Set Filter
open scoped Topology ContDiff FourierTransform
namespace DirichletWeylBound.CompactParameterJetMass
open TriplePhaseStationaryGaussian

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- Fixing the differentiated parameter leaves a smooth family of its true operator-valued jets. -/
theorem contDiff_fixed_partial_jet {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    {F : P × A → ℂ} (hF : ContDiff ℝ ∞ F) (n : ℕ) (p : P) :
    ContDiff ℝ ∞ (fun a : A => iteratedFDeriv ℝ n (fun p => F (p,a)) p) := by
  exact (JointSmoothIntegral.contDiff_partial_jets hF n).comp
    (show ContDiff ℝ ∞ (fun a : A => (p,a)) from contDiff_const.prodMk contDiff_id)

def jet (F : P × Vector → ℂ) (n : ℕ) (p : P) (v : Vector) : P [×n]→L[ℝ] ℂ :=
  iteratedFDeriv ℝ n (fun p => F (p,v)) p

def mass (F : P × Vector → ℂ) (n j : ℕ) (p : P) : ℝ :=
  ∫ v : Vector, ‖iteratedFDeriv ℝ j (jet F n p) v‖

lemma contDiff_jet {F : P × Vector → ℂ} (hF : ContDiff ℝ ∞ F) (n : ℕ) (p : P) :
    ContDiff ℝ ∞ (jet F n p) :=
  (JointSmoothIntegral.contDiff_partial_jets hF n).comp (contDiff_const.prodMk contDiff_id)

lemma jet_zero {F : P × Vector → ℂ} {L : Set Vector}
    (hz : ∀ p v, v ∉ L → F (p,v) = 0) (n : ℕ) (p : P) {v : Vector} (hv : v ∉ L) :
    jet F n p v = 0 := by
  have he : (fun p => F (p,v)) = 0 := funext (fun p => hz p v hv)
  simp [jet, he]

lemma compact_jet {F : P × Vector → ℂ} {L : Set Vector} (hL : IsCompact L)
    (hz : ∀ p v, v ∉ L → F (p,v) = 0) (n : ℕ) (p : P) : HasCompactSupport (jet F n p) := by
  apply HasCompactSupport.of_support_subset_isCompact hL
  intro v hv
  by_contra hn
  exact hv (jet_zero hz n p hn)

lemma integrable_mass {F : P × Vector → ℂ} (hF : ContDiff ℝ ∞ F)
    {L : Set Vector} (hL : IsCompact L) (hz : ∀ p v, v ∉ L → F (p,v) = 0)
    (n j : ℕ) (p : P) : Integrable (fun v : Vector => ‖iteratedFDeriv ℝ j (jet F n p) v‖) := by
  have hc : Continuous (iteratedFDeriv ℝ j (jet F n p)) :=
    (show ContDiff ℝ ∞ (iteratedFDeriv ℝ j (jet F n p)) from
      (contDiff_jet hF n p).iteratedFDeriv_right (by simp)).continuous
  exact (hc.integrable_of_hasCompactSupport ((compact_jet hL hz n p).iteratedFDeriv j)).norm

lemma mass_nonneg (F : P × Vector → ℂ) (n j : ℕ) (p : P) : 0 ≤ mass F n j p :=
  integral_nonneg (fun _ => norm_nonneg _)

lemma contDiff_evaluated {F : P × Vector → ℂ} (hF : ContDiff ℝ ∞ F)
    (n : ℕ) (p : P) (m : Fin n → P) : ContDiff ℝ ∞ (fun v => jet F n p v m) :=
  (ContinuousMultilinearMap.apply ℝ (fun _ : Fin n => P) ℂ m).contDiff.comp (contDiff_jet hF n p)

lemma compact_evaluated {F : P × Vector → ℂ} {L : Set Vector} (hL : IsCompact L)
    (hz : ∀ p v, v ∉ L → F (p,v) = 0) (n : ℕ) (p : P) (m : Fin n → P) :
    HasCompactSupport (fun v => jet F n p v m) := by
  apply HasCompactSupport.of_support_subset_isCompact hL
  intro v hv
  by_contra hn
  exact hv (by dsimp only; rw [jet_zero hz n p hn]; simp)

/-- The actual scalar amplitude obtained by evaluating a parameter derivative of the smooth family. -/
def schwartz {F : P × Vector → ℂ} (hF : ContDiff ℝ ∞ F)
    {L : Set Vector} (hL : IsCompact L) (hz : ∀ p v, v ∉ L → F (p,v) = 0)
    (n : ℕ) (p : P) (m : Fin n → P) : SchwartzMap Vector ℂ :=
  (compact_evaluated hL hz n p m).toSchwartzMap (contDiff_evaluated hF n p m)

/-- Evaluation of parameter jets preserves their spatial operator norm bound. -/
lemma norm_evaluated_jet {F : P × Vector → ℂ} (hF : ContDiff ℝ ∞ F)
    (n j : ℕ) (p : P) (m : Fin n → P) (v : Vector) :
    ‖iteratedFDeriv ℝ j (fun v => jet F n p v m) v‖ ≤
      ‖iteratedFDeriv ℝ j (jet F n p) v‖ * ∏ i, ‖m i‖ := by
  let ev := ContinuousMultilinearMap.apply ℝ (fun _ : Fin n => P) ℂ m
  have he := ev.iteratedFDeriv_comp_left (x := v) (contDiff_jet hF n p).contDiffAt (by simp : (j : ℕ∞ω) ≤ ∞)
  change iteratedFDeriv ℝ j (fun v => jet F n p v m) v = _ at he
  rw [he]
  apply ContinuousMultilinearMap.opNorm_le_bound (by positivity)
  intro w
  change ‖(iteratedFDeriv ℝ j (jet F n p) v w) m‖ ≤ _
  calc
    _ ≤ ‖iteratedFDeriv ℝ j (jet F n p) v w‖ * ∏ i, ‖m i‖ :=
      ContinuousMultilinearMap.le_opNorm _ _
    _ ≤ (‖iteratedFDeriv ℝ j (jet F n p) v‖ * ∏ i, ‖w i‖) * ∏ i, ‖m i‖ := by
      gcongr
      exact ContinuousMultilinearMap.le_opNorm _ _
    _ = _ := by ring

/-- Genuine mixed spatial-parameter derivative masses dominate all scalar directional masses. -/
theorem derivativeMass_le {F : P × Vector → ℂ} (hF : ContDiff ℝ ∞ F)
    {L : Set Vector} (hL : IsCompact L) (hz : ∀ p v, v ∉ L → F (p,v) = 0)
    (n j : ℕ) (p : P) (m : Fin n → P) :
    TriplePhaseStationaryMoment.derivativeMass (schwartz hF hL hz n p m) j ≤
      mass F n j p * ∏ i, ‖m i‖ := by
  have hi := (schwartz hF hL hz n p m).integrable_pow_mul_iteratedFDeriv (μ := volume) 0 j
  simp only [pow_zero, one_mul] at hi
  unfold TriplePhaseStationaryMoment.derivativeMass mass
  rw [← integral_mul_const]
  exact integral_mono hi ((integrable_mass hF hL hz n j p).mul_const _)
    (norm_evaluated_jet hF n j p m)

/-- Full joint spatial-parameter jets bound the actual mixed L1 mass with its exact support volume. -/
theorem mass_le {F : P × Vector → ℂ} (hF : ContDiff ℝ ∞ F)
    {L : Set Vector} (hL : IsCompact L) (hz : ∀ p v, v ∉ L → F (p,v) = 0)
    (n j : ℕ) (p : P) (B : ℝ)
    (hb : ∀ v ∈ L, ‖iteratedFDeriv ℝ (n+j) F (p,v)‖ ≤ B) :
    mass F n j p ≤ (volume L).toReal * B := by
  have ht : tsupport (jet F n p) ⊆ L := by
    apply closure_minimal _ hL.isClosed
    intro v hv
    by_contra hn
    exact hv (jet_zero hz n p hn)
  have hjzero (v : Vector) (hv : v ∉ L) : iteratedFDeriv ℝ j (jet F n p) v = 0 := by
    by_contra hn
    exact hv (ht (support_iteratedFDeriv_subset j hn))
  calc
    mass F n j p = ∫ v in L, ‖iteratedFDeriv ℝ j (jet F n p) v‖ :=
      (setIntegral_eq_integral_of_forall_compl_eq_zero (fun v hv => by rw [hjzero v hv, norm_zero])).symm
    _ ≤ ∫ _v : Vector in L, B := by
      apply setIntegral_mono_on (integrable_mass hF hL hz n j p).integrableOn
        (integrableOn_const hL.measure_lt_top.ne) hL.measurableSet
      intro v hv
      exact (PartialJetNorm.norm_mixed_le hF n j p v).trans (hb v hv)
    _ = _ := by rw [setIntegral_const, smul_eq_mul]; rfl

end DirichletWeylBound.CompactParameterJetMass
