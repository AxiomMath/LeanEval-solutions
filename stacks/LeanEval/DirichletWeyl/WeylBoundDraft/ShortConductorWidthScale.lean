module
public import LeanEval.DirichletWeyl.WeylBoundDraft.SmallXPowerAbsorption

set_option maxSynthPendingDepth 3

@[expose] public section
noncomputable section
namespace DirichletWeylBound.ShortConductorWidthScale
open Real

/-- Convert a fixed positive height-width exponent into an analytic-conductor exponent. -/
def exponent (γ ε : ℝ) : ℝ := ε/(1+γ⁻¹)

lemma exponent_pos {γ ε : ℝ} (hγ : 0<γ) (hε : 0<ε) : 0<exponent γ ε := by
  unfold exponent
  positivity

/-- The true width Delta=T^epsilon dominates a fixed positive power of Q=qT
in the actual conductor-threshold range; the new exponent precedes q,T. -/
lemma width_lower {q T γ ε : ℝ} (hq : 0<q) (hT : 1≤T) (hγ : 0<γ) (hε : 0<ε)
    (hhigh : q^γ≤T) : (q*T)^exponent γ ε≤T^ε := by
  have hT0 : 0<T := by linarith
  have hpow := Real.rpow_le_rpow (by positivity : 0≤q*T)
    (SmallXPowerAbsorption.conductor_le hq hT hγ hhigh) (exponent_pos hγ hε).le
  rw [←Real.rpow_mul hT0.le] at hpow
  have he : (1+γ⁻¹)*exponent γ ε=ε := by
    unfold exponent
    field_simp
  simpa only [he] using hpow

/-- The frequency broadening error is harmless at any cutoff at least182,
with no additional conductor or height loss. -/
lemma boundary_le_target {q T η : ℝ} (hq : 1≤q) (hT : 1≤T) (hη : 0<η)
    {M : ℕ} (hM : 182≤M) : (q*T)^(182-(M:ℝ))≤q^η*T^(1+η) := by
  have hM' : (182:ℝ)≤M := by exact_mod_cast hM
  calc
    _ ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (one_le_mul_of_one_le_of_one_le hq hT) (by linarith)
    _ ≤ _ := one_le_mul_of_one_le_of_one_le (Real.one_le_rpow hq hη.le)
      (Real.one_le_rpow hT (by linarith))

/-- A common logarithmic support box supplies a uniform positive lower bound for the
Gaussian phase center; it need not be at least1. -/
lemma center_lower {u z W : ℝ} (hz : z≤W) (hphysical : 0≤u+z) : Real.exp (-W)≤Real.exp u :=
  Real.exp_le_exp.mpr (by linarith)

end DirichletWeylBound.ShortConductorWidthScale
