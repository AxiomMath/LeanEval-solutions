module

public import LeanEval.DirichletWeyl.WeylBoundDraft.ShortSmallCutoff
public import LeanEval.DirichletWeyl.WeylBoundDraft.JointSmoothIntegral
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
open Complex Real Set Metric
open scoped ContDiff Topology
namespace DirichletWeylBound.ShortSinhReciprocal

/-- A genuine globally smooth reciprocal agreeing with inverse away from zero. -/
def regularInv (d : ℝ) : ℝ := d/(d^2+ShortSmallCutoff.bump (4*d))

lemma denominator_pos (d : ℝ) : 0<d^2+ShortSmallCutoff.bump (4*d) := by
  by_cases hd : d=0
  · subst d
    have hb : ShortSmallCutoff.bump (0 : ℝ)=1 :=
      ShortSmallCutoff.bump.one_of_mem_closedBall (by simp [ShortSmallCutoff.bump])
    simp [hb]
  · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hd) ShortSmallCutoff.bump.nonneg

lemma smooth_regularInv : ContDiff ℝ ∞ regularInv := by
  unfold regularInv
  exact contDiff_id.div ((contDiff_id.pow 2).add
    (ShortSmallCutoff.bump.contDiff.comp (by fun_prop))) (fun d => (denominator_pos d).ne')

lemma reciprocal_identity {d : ℝ} (hd : 1/2≤|d|) : regularInv d*d=1 := by
  have hb : ShortSmallCutoff.bump (4*d)=0 := ShortSmallCutoff.bump.zero_of_le_dist (by
    simp only [ShortSmallCutoff.bump,Real.dist_eq,sub_zero,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<4)]
    linarith)
  have hd0 : d≠0 := by intro h; simp [h] at hd; linarith
  rw [regularInv,hb,add_zero,pow_two]
  field_simp

def coefficient (r c v : ℝ) : ℂ := (regularInv (r*Real.cosh v+c) : ℝ)

lemma smooth_family : ContDiff ℝ ∞ (fun p : ℝ × (ℝ × ℝ) => coefficient p.2.1 p.2.2 p.1) := by
  unfold coefficient
  exact Complex.ofRealCLM.contDiff.comp (smooth_regularInv.comp (by fun_prop))

lemma smooth_coefficient (r c : ℝ) : ContDiff ℝ ∞ (coefficient r c) :=
  smooth_family.comp (contDiff_id.prodMk (contDiff_const : ContDiff ℝ ∞ (fun _ : ℝ => (r,c))))

/-- A finite uniform bound on genuine spatial derivatives, independent of the normalized parameters. -/
lemma exists_derivative_bound (n : ℕ) : ∃ D : ℝ, 1≤D ∧
    ∀ r c : ℝ, |r|≤1 → |c|≤2 → ∀ j≤n, ∀ v : ℝ, |v|≤2 →
      ‖iteratedDeriv j (coefficient r c) v‖≤D := by
  have hc : Continuous (fun p : ℝ × (ℝ × ℝ) => ∑ j ∈ Finset.range (n+1),
      ‖iteratedFDeriv ℝ j (fun z => coefficient p.2.1 p.2.2 z) p.1‖) :=
    continuous_finsetSum _ (fun j _ => (JointSmoothIntegral.contDiff_partial_jets smooth_family j).continuous.norm)
  have hk := (isCompact_Icc : IsCompact (Icc (-2 : ℝ) 2)).prod
    ((isCompact_Icc : IsCompact (Icc (-1 : ℝ) 1)).prod
      (isCompact_Icc : IsCompact (Icc (-2 : ℝ) 2)))
  obtain ⟨C,hC⟩ := hk.exists_bound_of_continuousOn hc.continuousOn
  refine ⟨max C 1,le_max_right _ _,?_⟩
  intro r c hr hcc j hj v hv
  rw [←norm_iteratedFDeriv_eq_norm_iteratedDeriv]
  calc
    _ ≤ ∑ i ∈ Finset.range (n+1), ‖iteratedFDeriv ℝ i (fun z => coefficient r c z) v‖ :=
      Finset.single_le_sum (fun _ _ => norm_nonneg _) (Finset.mem_range.mpr (by omega))
    _ ≤ |∑ i ∈ Finset.range (n+1), ‖iteratedFDeriv ℝ i (fun z => coefficient r c z) v‖| := le_abs_self _
    _ ≤ C := hC (v,(r,c)) ⟨abs_le.mp hv,abs_le.mp hr,abs_le.mp hcc⟩
    _ ≤ _ := le_max_left _ _

def phase (r c v : ℝ) : ℝ := r*Real.sinh v+c*v

lemma smooth_phase (r c : ℝ) : ContDiff ℝ ∞ (phase r c) := by unfold phase; fun_prop

lemma deriv_phase (r c v : ℝ) : deriv (phase r c) v=r*Real.cosh v+c := by
  have h := ((Real.hasDerivAt_sinh v).const_mul r).add ((hasDerivAt_id v).const_mul c)
  change HasDerivAt (fun u : ℝ => r*Real.sinh u+c*u) (r*Real.cosh v+c*1) v at h
  rw [mul_one] at h
  change deriv (fun u : ℝ => r*Real.sinh u+c*u) v=r*Real.cosh v+c
  exact h.deriv

lemma coefficient_identity {r c v : ℝ} (hd : 1/2≤|r*Real.cosh v+c|) :
    coefficient r c v*(deriv (phase r c) v : ℝ)=1 := by
  rw [coefficient,deriv_phase,←Complex.ofReal_mul,reciprocal_identity hd,Complex.ofReal_one]

/-- One fixed support radius on which the sinh phase slope stays close to its central value. -/
lemma exists_radius : ∃ R : ℝ, 0<R ∧ R≤1 ∧ ∀ v : ℝ, |v|≤2*R → Real.cosh v≤3/2 := by
  obtain ⟨d,hd,hb⟩ := Metric.continuousAt_iff.mp (Real.continuous_cosh.continuousAt (x := 0))
    (1/2) (by norm_num)
  refine ⟨min (d/4) 1,lt_min (by positivity) zero_lt_one,min_le_right _ _,?_⟩
  intro v hv
  have hlt : dist v 0<d := by
    rw [Real.dist_eq,sub_zero]
    have hm := min_le_left (d/4) (1 : ℝ)
    linarith
  have h := hb hlt
  rw [Real.dist_eq,Real.cosh_zero] at h
  linarith [le_abs_self (Real.cosh v-1)]

end DirichletWeylBound.ShortSinhReciprocal
