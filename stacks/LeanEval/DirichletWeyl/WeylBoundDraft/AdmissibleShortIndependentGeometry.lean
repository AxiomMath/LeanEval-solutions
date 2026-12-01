module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AdmissibleShortResidualPhase
public import LeanEval.DirichletWeyl.WeylBoundDraft.AdmissibleShortLogPacketDecay

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
open Complex Real Set
open scoped ContDiff
namespace DirichletWeylBound.AdmissibleShortIndependentGeometry
open TriplePhaseStationaryAmplitude

/-- Independent physical spectral variable, stationary configuration, and scaled spectral variable. -/
abbrev Domain := ℝ × (Config × ℝ)

def movingConfig (p : Domain) : Config :=
  (AdmissibleShortResidualPhase.moving p.2.1.1 p.1,p.2.1.2)

def inverse (p : Domain) : TriplePhaseGeometry.Vector := smoothInverse (movingConfig p)

def base (p : Domain) : ShortPacketJoint.Domain :=
  (Real.log (RescaledMinusJets.first (inverse p)),
    Real.log (RescaledMinusJets.second (inverse p)),p.2.2)

/-- External AFE scales enter only as constant logarithmic translations. -/
def geometry (Y₁ Y₂ : ℝ) (p : Domain) : ShortPacketJoint.Domain :=
  (Real.log Y₁,Real.log Y₂,0)+base p

/-- The literal stationary partition, Jacobian, and compact spatial cutoff. -/
def multiplier (p : Domain) : ℂ :=
  (StationaryFrequencyCutoff.theta (movingConfig p).1:ℂ)*
    TriplePhaseStationaryAmplitude.multiplier (movingConfig p)*
    (DyadicRescale.profile (inverse p):ℂ)

lemma contDiff_movingConfig : ContDiff ℝ ∞ movingConfig := by
  apply ContDiff.prodMk _ ((contDiff_snd.comp contDiff_fst).comp contDiff_snd)
  apply contDiff_pi.mpr
  intro i
  have hc : ContDiff ℝ ∞ (fun p : Domain => p.2.1.1 i) :=
    (contDiff_apply ℝ (fun _ => ℝ) i).comp ((contDiff_fst.comp contDiff_fst).comp contDiff_snd)
  have hv : ContDiff ℝ ∞ (fun p : Domain => p.1) := contDiff_fst
  exact hc.div (Real.contDiff_cosh.comp hv) (fun p => (Real.cosh_pos _).ne')

lemma contDiff_inverse : ContDiff ℝ ∞ inverse := contDiff_smoothInverse.comp contDiff_movingConfig

lemma contDiff_base : ContDiff ℝ ∞ base := by
  have h₁ := (RescaledMinusJets.contDiff_first.comp contDiff_inverse).log
    (fun p => (RescaledMinusJets.first_pos _).ne')
  have h₂ := (RescaledMinusJets.contDiff_second.comp contDiff_inverse).log
    (fun p => (RescaledMinusJets.second_pos _).ne')
  exact h₁.prodMk (h₂.prodMk (contDiff_snd.comp contDiff_snd))

lemma contDiff_geometry (Y₁ Y₂ : ℝ) : ContDiff ℝ ∞ (geometry Y₁ Y₂) :=
  contDiff_const.add contDiff_base

lemma contDiff_multiplier : ContDiff ℝ ∞ multiplier := by
  have hθ := Complex.ofRealCLM.contDiff.comp
    (StationaryFrequencyCutoff.contDiff_theta.comp (contDiff_fst.comp contDiff_movingConfig))
  have hJ := TriplePhaseStationaryAmplitude.contDiff_multiplier.comp contDiff_movingConfig
  have hΨ := Complex.ofRealCLM.contDiff.comp (DyadicRescale.contDiff_profile.comp contDiff_inverse)
  exact (hθ.mul hJ).mul hΨ

lemma geometry_jets (Y₁ Y₂ : ℝ) {n : ℕ} (hn : n≠0) (p : Domain) :
    iteratedFDeriv ℝ n (geometry Y₁ Y₂) p=iteratedFDeriv ℝ n base p := by
  have hc : ContDiff ℝ ∞ (fun _ : Domain => (Real.log Y₁,Real.log Y₂,(0:ℝ))) := contDiff_const
  unfold geometry
  rw [fun_iteratedFDeriv_add_apply (hc.contDiffAt.of_le (by simp))
    (contDiff_base.contDiffAt.of_le (by simp)),iteratedFDeriv_const_of_ne hn]
  simp

/-- True moving-chart derivatives are uniform over arbitrary external positive scales. -/
theorem exists_geometry_bound {K : Set Domain} (hK : IsCompact K) (N : ℕ) :
    ∃ D : ℝ, 1 ≤ D ∧ ∀ Y₁ Y₂ : ℝ, ∀ n, 1 ≤ n  → n ≤ N  → ∀ p∈K,
      ‖iteratedFDeriv ℝ n (geometry Y₁ Y₂) p‖ ≤ D^n := by
  obtain ⟨D,hD,hb⟩ := CompactJetBounds.exists_jet_bound contDiff_base hK N
  refine ⟨D,hD,?_⟩
  intro Y₁ Y₂ n hn hnN p hp
  rw [geometry_jets Y₁ Y₂ (by omega)]
  exact (hb n hnN p hp).trans (by simpa only [pow_one] using pow_le_pow_right₀ hD hn)

lemma geometry_exp_first {Y₁ Y₂ : ℝ} (hY₁ : 0<Y₁) (p : Domain) :
    Real.exp (geometry Y₁ Y₂ p).1=Y₁*RescaledMinusJets.first (inverse p) := by
  simp [geometry,base,Real.exp_add,Real.exp_log hY₁,Real.exp_log (RescaledMinusJets.first_pos _)]

lemma geometry_exp_second {Y₁ Y₂ : ℝ} (hY₂ : 0<Y₂) (p : Domain) :
    Real.exp (geometry Y₁ Y₂ p).2.1=Y₂*RescaledMinusJets.second (inverse p) := by
  simp [geometry,base,Real.exp_add,Real.exp_log hY₂,Real.exp_log (RescaledMinusJets.second_pos _)]

/-- Remove only the scaled spectral coordinate. -/
def project (p : Domain) : Domain := (p.1,p.2.1,0)

def shift (w : ℝ) : Domain := (0,0,w)

lemma project_add_shift (p : Domain) : project p+shift p.2.2=p := by
  ext <;> simp [project,shift]

lemma base_add_shift (p : Domain) (w : ℝ) : base (p+shift w)=base p+(0,0,w) := by
  simp [base,inverse,movingConfig,shift]

lemma multiplier_add_shift (p : Domain) (w : ℝ) : multiplier (p+shift w)=multiplier p := by
  simp [multiplier,inverse,movingConfig,shift]

lemma multiplier_jets_project (n : ℕ) (p : Domain) :
    iteratedFDeriv ℝ n multiplier p=iteratedFDeriv ℝ n multiplier (project p) := by
  conv_lhs => rw [← project_add_shift p]
  rw [← iteratedFDeriv_comp_add_right]
  simp_rw [multiplier_add_shift]

lemma base_jets_project {n : ℕ} (hn : n≠0) (p : Domain) :
    iteratedFDeriv ℝ n base p=iteratedFDeriv ℝ n base (project p) := by
  conv_lhs => rw [← project_add_shift p]
  rw [← iteratedFDeriv_comp_add_right]
  simp_rw [base_add_shift]
  have hc : ContDiff ℝ ∞ (fun _ : Domain => ((0:ℝ),(0:ℝ),p.2.2)) := contDiff_const
  rw [fun_iteratedFDeriv_add_apply (contDiff_base.contDiffAt.of_le (by simp))
    (hc.contDiffAt.of_le (by simp)),iteratedFDeriv_const_of_ne hn]
  simp only [Pi.zero_apply,add_zero]

/-- Geometry jets are controlled on a fixed compact projection, with no bound on w. -/
theorem exists_geometry_bound_project {K : Set Domain} (hK : IsCompact K) (N : ℕ) :
    ∃ D : ℝ, 1 ≤ D ∧ ∀ Y₁ Y₂ : ℝ, ∀ n, 1 ≤ n → n ≤ N → ∀ p,
      project p∈K → ‖iteratedFDeriv ℝ n (geometry Y₁ Y₂) p‖ ≤ D^n := by
  obtain ⟨D,hD,hb⟩ := exists_geometry_bound hK N
  refine ⟨D,hD,?_⟩
  intro Y₁ Y₂ n hn hnN p hp
  rw [geometry_jets Y₁ Y₂ (by omega),base_jets_project (by omega),
    ← geometry_jets Y₁ Y₂ (by omega)]
  exact hb Y₁ Y₂ n hn hnN (project p) hp

/-- The literal geometric multiplier has uniformly bounded jets for all w. -/
theorem exists_multiplier_bound_project {K : Set Domain} (hK : IsCompact K) (N : ℕ) :
    ∃ D : ℝ, 1 ≤ D ∧ ∀ n ≤ N, ∀ p, project p∈K →
      ‖iteratedFDeriv ℝ n multiplier p‖ ≤ D := by
  obtain ⟨D,hD,hb⟩ := CompactJetBounds.exists_jet_bound contDiff_multiplier hK N
  refine ⟨D,hD,?_⟩
  intro n hn p hp
  rw [multiplier_jets_project]
  exact hb n hn (project p) hp

end DirichletWeylBound.AdmissibleShortIndependentGeometry
