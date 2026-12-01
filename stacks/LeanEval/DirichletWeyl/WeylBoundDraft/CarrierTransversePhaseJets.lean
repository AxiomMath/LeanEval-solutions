module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AdmissibleShortTransverseGeometry
public import LeanEval.DirichletWeyl.WeylBoundDraft.FourierProfileCalculus
public import LeanEval.DirichletWeyl.WeylBoundDraft.CompactJetBounds
public import LeanEval.DirichletWeyl.WeylBoundDraft.PartialJetNorm

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
open Complex Real Set
open scoped ContDiff
namespace DirichletWeylBound.CarrierTransversePhaseJets
open AdmissibleShortTransverseGeometry

/-- The fixed exact phase geometry before its signed frequency multiplier. -/
def geometry (p : Space×ℝ) : ℝ :=
  2*Real.pi*CubicPhaseMellin.ratio (ProductMellin.expPoint p.1)*CoshResidualPhase.shape p.2

def phase (σ x v : ℝ) (z : Space) : ℂ :=
  CoshResidualPhase.factor (σ*(x*CubicPhaseMellin.ratio (ProductMellin.expPoint z))) v

lemma contDiff_geometry : ContDiff ℝ ∞ geometry := by
  have hlin : ContDiff ℝ ∞ CubicPhaseMellin.linearRatio := by
    unfold CubicPhaseMellin.linearRatio
    exact (((ProductMellin.contDiff_coordinate 0).add (ProductMellin.contDiff_coordinate 1)).add
      (ProductMellin.contDiff_coordinate 2)).sub (ProductMellin.contDiff_coordinate 3)
  have hr : ContDiff ℝ ∞ (fun z : Space => CubicPhaseMellin.ratio (ProductMellin.expPoint z)) := by
    simp_rw [CubicPhaseMellin.ratio_expPoint]
    exact Real.contDiff_exp.comp hlin.neg
  exact (contDiff_const.mul (hr.comp contDiff_fst)).mul (CoshResidualPhase.contDiff_shape.comp contDiff_snd)

lemma phase_eq (σ x v : ℝ) (z : Space) :
    phase σ x v z=Complex.exp (I*((σ*x*geometry (z,v):ℝ):ℂ)) := by
  unfold phase geometry CoshResidualPhase.factor
  congr 2
  push_cast
  ring

lemma contDiff_joint_phase (σ x : ℝ) : ContDiff ℝ ∞ (fun p : Space×ℝ => phase σ x p.2 p.1) := by
  simp_rw [phase_eq]
  exact (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp (contDiff_const.mul contDiff_geometry))).cexp

/-- On an actual fixed compact transverse/v chart, every phase jet has only polynomial
frequency loss. The oscillatory exponential is kept exact. -/
theorem exists_bound {K : Set Space} (hK : IsCompact K) (v₀ v₁ : ℝ) (N : ℕ) :
    ∃ C : ℝ,0<C ∧ ∀σ x v : ℝ, σ^2=1 → v∈Icc v₀ v₁ → ∀n≤N,∀z∈K,
      ‖iteratedFDeriv ℝ n (phase σ x v) z‖≤C*(1+|x|)^n := by
  obtain ⟨D,hD,hb⟩ := CompactJetBounds.exists_jet_bound contDiff_geometry
    (hK.prod (isCompact_Icc : IsCompact (Icc v₀ v₁))) N
  refine ⟨(N.factorial:ℝ)*D^N,by positivity,?_⟩
  intro σ x v hσ hv n hn z hz
  have hs : |σ|=1 := by rcases sq_eq_one_iff.mp hσ with h|h <;> rw [h] <;> norm_num
  have hg : ContDiff ℝ ∞ (fun z : Space => geometry (z,v)) :=
    contDiff_geometry.comp (contDiff_id.prodMk contDiff_const)
  have hfreq : 1≤D*(1+|x|) := by nlinarith [abs_nonneg x]
  have hh := FourierProfileCalculus.exp_jet_bound (contDiff_const.mul hg) n z
    (D := D*(1+|x|)) (by
      intro i hi hin
      rw [show (fun z : Space => σ*x*geometry (z,v))=(fun z => (σ*x) • geometry (z,v)) by rfl,
        iteratedFDeriv_const_smul_apply' (hg.contDiffAt.of_le (by simp)),norm_smul,
        Real.norm_eq_abs,abs_mul,hs,one_mul]
      calc
        _ ≤ |x| * D := mul_le_mul_of_nonneg_left
          ((PartialJetNorm.norm_slice_le contDiff_geometry i z v).trans (hb i (hin.trans hn) (z,v) ⟨hz,hv⟩)) (abs_nonneg _)
        _ ≤ D*(1+|x|) := by nlinarith
        _ ≤ (D*(1+|x|))^i := by simpa only [pow_one] using pow_le_pow_right₀ hfreq hi)
  have he : phase σ x v=(fun z => Complex.exp (I*((σ*x*geometry (z,v):ℝ):ℂ))) := funext (phase_eq σ x v)
  rw [←he] at hh
  apply hh.trans
  rw [mul_pow,mul_assoc]
  gcongr

end DirichletWeylBound.CarrierTransversePhaseJets
