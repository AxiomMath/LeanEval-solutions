module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AdmissibleShortPacketMixed

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
open Complex Real Set MeasureTheory
open scoped ContDiff
namespace DirichletWeylBound.AdmissibleShortLogPacket
open ShortPacketJoint AdmissibleShortPacketEnvelope

/-- Logarithmic spatial scales and the natural Delta-rescaled spectral coordinate. -/
def point (Δ : ℝ) (p : Domain) : Domain := (Real.exp p.1,Real.exp p.2.1,p.2.2/Δ)

def weight (l m : ℕ) (p : Domain) : ℂ :=
  Complex.exp (((l:ℝ)*p.1+(m:ℝ)*p.2.1:ℝ):ℂ)

/-- Actual corrected normalized jet with all natural powers of Delta removed. -/
def logJet {q : ℕ} (χ : DirichletCharacter ℂ q) (j l m : ℕ)
    (s T Δ b : ℝ) (p : Domain) : ℂ :=
  weight l m p/(Δ:ℂ)^j*jet χ j l m s T Δ b (point Δ p).1 (point Δ p).2.1 (point Δ p).2.2

lemma weight_eq (l m : ℕ) (p : Domain) :
    weight l m p=(Real.exp p.1:ℂ)^l*(Real.exp p.2.1:ℂ)^m := by
  rw [weight,← Complex.ofReal_exp,Real.exp_add,Real.exp_nat_mul,Real.exp_nat_mul]
  push_cast
  rfl

lemma logJet_eq_normalized {q : ℕ} (χ : DirichletCharacter ℂ q) (j l m : ℕ)
    (s T Δ b : ℝ) (p : Domain) :
    logJet χ j l m s T Δ b p=
      normalizedJet χ j l m s T Δ b (Real.exp p.1) (Real.exp p.2.1) (p.2.2/Δ)/(Δ:ℂ)^j := by
  unfold logJet point normalizedJet
  rw [weight_eq]
  ring

lemma contDiff_point (Δ : ℝ) : ContDiff ℝ ∞ (point Δ) := by
  unfold point
  fun_prop

lemma point_mem (Δ : ℝ) (p : Domain) : point Δ p∈region :=
  ⟨Real.exp_pos _,Real.exp_pos _⟩

lemma contDiff_weight (l m : ℕ) : ContDiff ℝ ∞ (weight l m) := by
  have h : ContDiff ℝ ∞ (fun p : Domain => (l:ℝ)*p.1+(m:ℝ)*p.2.1) := by fun_prop
  exact (Complex.ofRealCLM.contDiff.comp h).cexp

/-- The actual rescaled logarithmic packet is globally smooth. -/
theorem contDiff_logJet {q : ℕ} (χ : DirichletCharacter ℂ q) (j l m : ℕ)
    {s T Δ b : ℝ} (hs : s^2=1) (hΔ : 1≤Δ) (hDT : Δ≤T) (hb : |b|≤T) :
    ContDiff ℝ ∞ (logJet χ j l m s T Δ b) := by
  have hj := (AdmissibleShortPacketJoint.contDiffOn_jet χ j l m hs hΔ hDT hb).comp_contDiff
    (contDiff_point Δ) (point_mem Δ)
  exact ((contDiff_weight l m).mul contDiff_const).mul hj

/-- Uniform zeroth-order bound in all logarithmic and rescaled spectral coordinates. -/
theorem exists_bound (j l m : ℕ) : ∃ C : ℝ, 0<C ∧
    ∀ {q : ℕ} (χ : DirichletCharacter ℂ q) (s T Δ b : ℝ),
      s^2=1 →1≤Δ →Δ≤T →|b|≤T →∀ p : Domain, ‖logJet χ j l m s T Δ b p‖≤C := by
  obtain ⟨C,hC,hb⟩ := exists_normalized_bound j l m
  refine ⟨C,hC,?_⟩
  intro q χ s T Δ b hs hΔ hDT hbt p
  have hΔ0 : 0<Δ := by linarith
  rw [logJet_eq_normalized,norm_div,norm_pow,Complex.norm_of_nonneg hΔ0.le]
  apply (div_le_iff₀ (pow_pos hΔ0 j)).mpr
  exact hb χ s T Δ b (Real.exp p.1) (Real.exp p.2.1) (p.2.2/Δ) hs hΔ hDT hbt
    (Real.exp_pos _) (Real.exp_pos _)

end DirichletWeylBound.AdmissibleShortLogPacket
