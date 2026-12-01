module

public import LeanEval.DirichletWeyl.WeylBoundDraft.SinhCompactification
public import LeanEval.DirichletWeyl.WeylBoundDraft.AdmissibleShortIndependentGeometry
public import LeanEval.DirichletWeyl.WeylBoundDraft.AdmissibleShortSinhResidualPhase

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
open Complex Real Set
open scoped ContDiff
namespace DirichletWeylBound.SinhShellGeometry
open TriplePhaseStationaryAmplitude CoupledPoissonDomination

/-- Independent shell radius r, shell coordinate w, stationary scale a, spatial z and packet W. -/
abbrev Domain := (ℝ×ℝ)×(Config×ℝ)

def shell (p : Domain) : ℝ := positiveClip (1/2) p.1.2

def physical (p : Domain) : ℝ := p.1.1*shell p

def denominator (p : Domain) : ℝ := shell p*SinhCompactification.quotient (physical p)

def parameters (p : Domain) : Fin 3→ℝ := fun i=>p.2.1.1 i*Real.cosh (physical p)/denominator p

/-- Smooth map to the existing independent Gaussian geometry, exact on a positive sinh shell. -/
def geometry (p : Domain) : AdmissibleShortIndependentGeometry.Domain :=
  (physical p,((parameters p,p.2.1.2),p.2.2))

lemma shell_pos (p : Domain) : 0<shell p := by
  have h := positiveClip_lower (by norm_num : (0:ℝ)<1/2) p.1.2
  change 0<positiveClip (1/2) p.1.2
  linarith

lemma denominator_pos (p : Domain) : 0<denominator p :=
  mul_pos (shell_pos p) (zero_lt_one.trans_le (SinhCompactification.quotient_one_le _))

lemma contDiff_shell : ContDiff ℝ ∞ shell :=
  (contDiff_positiveClip (1/2)).comp (contDiff_snd.comp contDiff_fst)

lemma contDiff_physical : ContDiff ℝ ∞ physical :=
  (contDiff_fst.comp contDiff_fst).mul contDiff_shell

lemma contDiff_denominator : ContDiff ℝ ∞ denominator :=
  contDiff_shell.mul (SinhCompactification.contDiff_quotient.comp contDiff_physical)

lemma contDiff_parameters : ContDiff ℝ ∞ parameters := by
  apply contDiff_pi.mpr
  intro i
  have ha : ContDiff ℝ ∞ (fun p : Domain=>p.2.1.1 i) :=
    (contDiff_apply ℝ (fun _ => ℝ) i).comp ((contDiff_fst.comp contDiff_fst).comp contDiff_snd)
  exact (ha.mul (Real.contDiff_cosh.comp contDiff_physical)).div contDiff_denominator
    (fun p=>(denominator_pos p).ne')

lemma contDiff_geometry : ContDiff ℝ ∞ geometry :=
  contDiff_physical.prodMk ((contDiff_parameters.prodMk
    ((contDiff_snd.comp contDiff_fst).comp contDiff_snd)).prodMk (contDiff_snd.comp contDiff_snd))

lemma shell_eq {p : Domain}(hp : 1/2≤p.1.2) : shell p=p.1.2 :=
  positiveClip_eq (by norm_num) hp

lemma moving_eq {p : Domain}(hr : p.1.1≠0)(hw : 1/2≤p.1.2) :
    AdmissibleShortResidualPhase.moving (parameters p) (physical p)=
      AdmissibleShortSinhResidualPhase.moving (fun i=>p.1.1*p.2.1.1 i) (p.1.1*p.1.2) := by
  have hw0 : p.1.2≠0 := by linarith
  have hs := Real.sinh_ne_zero.mpr (mul_ne_zero hr hw0)
  have hden : denominator p=Real.sinh (p.1.1*p.1.2)/p.1.1 := by
    rw [denominator,physical,shell_eq hw]
    exact SinhCompactification.scaled_eq hr p.1.2
  funext i
  simp only [AdmissibleShortResidualPhase.moving,parameters,physical,shell_eq hw,hden,
    AdmissibleShortSinhResidualPhase.moving]
  field_simp [(Real.cosh_pos (p.1.1*p.1.2)).ne']

def project (p : Domain) : Domain := (p.1,p.2.1,0)
def shift (W : ℝ) : Domain := (0,0,W)

lemma project_add_shift (p : Domain) : project p+shift p.2.2=p := by
  ext <;> simp [project,shift]

lemma geometry_add_shift (p : Domain)(W : ℝ) :
    geometry (p+shift W)=geometry p+AdmissibleShortIndependentGeometry.shift W := by
  ext i <;> simp [geometry,parameters,physical,denominator,shell,shift,AdmissibleShortIndependentGeometry.shift]

lemma projected_geometry (p : Domain) :
    AdmissibleShortIndependentGeometry.project (geometry p)=
      AdmissibleShortIndependentGeometry.project (geometry (project p)) := rfl

lemma jets_project {n : ℕ}(hn : n≠0)(p : Domain) :
    iteratedFDeriv ℝ n geometry p=iteratedFDeriv ℝ n geometry (project p) := by
  conv_lhs => rw [←project_add_shift p]
  rw [←iteratedFDeriv_comp_add_right]
  simp_rw [geometry_add_shift]
  have hc : ContDiff ℝ ∞ (fun _ : Domain=>AdmissibleShortIndependentGeometry.shift p.2.2) := contDiff_const
  rw [fun_iteratedFDeriv_add_apply (contDiff_geometry.contDiffAt.of_le (by simp))
    (hc.contDiffAt.of_le (by simp)),iteratedFDeriv_const_of_ne hn]
  simp only [Pi.zero_apply,add_zero]

/-- Derivatives are uniform through the limiting face r=0 and on the entire independent W-line. -/
lemma exists_geometry_jets {K : Set Domain}(hK : IsCompact K)(N : ℕ) :
    ∃D : ℝ,1≤D ∧ ∀n,1≤n → n≤N → ∀p,project p∈K →
      ‖iteratedFDeriv ℝ n geometry p‖≤D^n := by
  obtain ⟨D,hD,hb⟩ := CompactJetBounds.exists_jet_bound contDiff_geometry hK N
  refine ⟨D,hD,?_⟩
  intro n hn hnN p hp
  rw [jets_project (by omega)]
  exact (hb n hnN (project p) hp).trans (by simpa only [pow_one] using pow_le_pow_right₀ hD hn)

end DirichletWeylBound.SinhShellGeometry
