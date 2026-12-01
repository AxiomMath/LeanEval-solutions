module

public import LeanEval.DirichletWeyl.WeylBoundDraft.CoupledPlusInterior
public import LeanEval.DirichletWeyl.WeylBoundDraft.ShortPacketDensity

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
open Complex Real MeasureTheory Set Filter
open scoped Topology ContDiff
namespace DirichletWeylBound.ShortPacketEnvelope
open ShortPacketDensity CoupledPlusInterior

def phase (s b v t : ℝ) : ℂ := Complex.exp (2*(s : ℂ)*I*((t-b : ℝ) : ℂ)*(v : ℂ))

def integrand {q : ℕ} (χ : DirichletCharacter ℂ q) (j l m : ℕ)
    (s T Δ b y₁ y₂ v t : ℝ) : ℂ :=
  scalar j s T Δ b t * iteratedDeriv l (GL2AFEWeight.weight χ 1 t) y₁ *
    iteratedDeriv m (GL2AFEWeight.weight χ 2 t) y₂ * phase s b v t

def jet {q : ℕ} (χ : DirichletCharacter ℂ q) (j l m : ℕ)
    (s T Δ b y₁ y₂ v : ℝ) : ℂ := ∫ t : ℝ, integrand χ j l m s T Δ b y₁ y₂ v t

/-- Actual centered packet envelope, before extracting its center phase. -/
def envelope {q : ℕ} (χ : DirichletCharacter ℂ q)
    (s T Δ b y₁ y₂ v : ℝ) : ℂ := jet χ 0 0 0 s T Δ b y₁ y₂ v

def normalizedJet {q : ℕ} (χ : DirichletCharacter ℂ q) (j l m : ℕ)
    (s T Δ b y₁ y₂ v : ℝ) : ℂ := (y₁ : ℂ)^l*(y₂ : ℂ)^m*jet χ j l m s T Δ b y₁ y₂ v

lemma norm_phase (s b v t : ℝ) : ‖phase s b v t‖=1 := by
  rw [phase,Complex.norm_exp]
  simp

lemma continuous_integrand {q : ℕ} (χ : DirichletCharacter ℂ q) (j l m : ℕ)
    (s T Δ b v : ℝ) {y₁ y₂ : ℝ} (hy₁ : 0<y₁) (hy₂ : 0<y₂) :
    Continuous (integrand χ j l m s T Δ b y₁ y₂ v) := by
  exact (((continuous_scalar j s T Δ b).mul (continuous_weight_deriv χ 1 (by norm_num) l hy₁)).mul
    (continuous_weight_deriv χ 2 (by norm_num) m hy₂)).mul (by unfold phase;fun_prop)

lemma norm_integrand_le {q : ℕ} (χ : DirichletCharacter ℂ q) (j l m : ℕ)
    (s T Δ b v t : ℝ) {a c y₁ y₂ : ℝ} (ha : 0<a) (hc : 0<c) (hy₁ : a≤y₁) (hy₂ : c≤y₂) :
    ‖integrand χ j l m s T Δ b y₁ y₂ v t‖ ≤
      (weightConstant 1 (by norm_num) l/a^l)*(weightConstant 2 (by norm_num) m/c^m)*‖scalar j s T Δ b t‖ := by
  have h₁ := weightConstant_pos 1 (by norm_num) l
  have h₂ := weightConstant_pos 2 (by norm_num) m
  rw [integrand,norm_mul,norm_phase,mul_one,norm_mul,norm_mul]
  calc
    _ ≤ ‖scalar j s T Δ b t‖*(weightConstant 1 (by norm_num) l/a^l)*
        (weightConstant 2 (by norm_num) m/c^m) := by
      gcongr
      · exact weight_deriv_le χ 1 (by norm_num) l t ha hy₁
      · exact weight_deriv_le χ 2 (by norm_num) m t hc hy₂
    _ = _ := by ring

lemma integrable_integrand {q : ℕ} (χ : DirichletCharacter ℂ q) (j l m : ℕ)
    {s T Δ b y₁ y₂ : ℝ} (hs : s^2=1) (hΔ : 1≤Δ) (hΔT : Δ≤T) (hb : |b|≤T)
    (hy₁ : 0<y₁) (hy₂ : 0<y₂) (v : ℝ) :
    Integrable (integrand χ j l m s T Δ b y₁ y₂ v) := by
  obtain ⟨M,hM,hMb⟩ := exists_scalar_mass j
  apply (((hMb s T Δ b hs hΔ hΔT hb).1).norm.const_mul
    ((weightConstant 1 (by norm_num) l/y₁^l)*(weightConstant 2 (by norm_num) m/y₂^m))).mono'
    (continuous_integrand χ j l m s T Δ b v hy₁ hy₂).aestronglyMeasurable
  exact Eventually.of_forall (fun t => norm_integrand_le χ j l m s T Δ b v t hy₁ hy₂ le_rfl le_rfl)

lemma norm_normalized_integrand_le {q : ℕ} (χ : DirichletCharacter ℂ q) (j l m : ℕ)
    (s T Δ b v t : ℝ) {y₁ y₂ : ℝ} (hy₁ : 0<y₁) (hy₂ : 0<y₂) :
    ‖(y₁ : ℂ)^l*(y₂ : ℂ)^m*integrand χ j l m s T Δ b y₁ y₂ v t‖ ≤
      weightConstant 1 (by norm_num) l * weightConstant 2 (by norm_num) m * ‖scalar j s T Δ b t‖ := by
  have h := norm_integrand_le χ j l m s T Δ b v t hy₁ hy₂ le_rfl le_rfl
  rw [norm_mul,norm_mul,norm_pow,norm_pow,Complex.norm_real,Complex.norm_real,
    Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos hy₁,abs_of_pos hy₂]
  apply (mul_le_mul_of_nonneg_left h (by positivity)).trans_eq
  have hn₁ : y₁^l≠0 := pow_ne_zero _ hy₁.ne'
  have hn₂ : y₂^m≠0 := pow_ne_zero _ hy₂.ne'
  field_simp

/-- Genuine centered moments with the actual GL2 normalized parameter jets. -/
theorem exists_normalized_mass (j l m : ℕ) : ∃ C : ℝ,0<C ∧
    ∀ {q : ℕ} (χ : DirichletCharacter ℂ q) (s T Δ b y₁ y₂ v : ℝ),
      s^2=1 →1≤Δ →Δ≤T →|b|≤T →0<y₁ →0<y₂ →
      Integrable (fun t => (y₁ : ℂ)^l*(y₂ : ℂ)^m*integrand χ j l m s T Δ b y₁ y₂ v t) ∧
      (∫ t : ℝ, ‖(y₁ : ℂ)^l*(y₂ : ℂ)^m*integrand χ j l m s T Δ b y₁ y₂ v t‖) ≤ C*Δ^j := by
  obtain ⟨M,hM,hMb⟩ := exists_scalar_mass j
  have h₁ := weightConstant_pos 1 (by norm_num) l
  have h₂ := weightConstant_pos 2 (by norm_num) m
  refine ⟨weightConstant 1 (by norm_num) l*weightConstant 2 (by norm_num) m*M,by positivity,?_⟩
  intro q χ s T Δ b y₁ y₂ v hs hΔ hΔT hb hy₁ hy₂
  have hi := (integrable_integrand χ j l m hs hΔ hΔT hb hy₁ hy₂ v).const_mul ((y₁ : ℂ)^l*(y₂ : ℂ)^m)
  refine ⟨hi,?_⟩
  calc
    _ ≤ ∫ t : ℝ, weightConstant 1 (by norm_num) l * weightConstant 2 (by norm_num) m * ‖scalar j s T Δ b t‖ :=
      integral_mono hi.norm (((hMb s T Δ b hs hΔ hΔT hb).1).norm.const_mul _)
        (fun t => norm_normalized_integrand_le χ j l m s T Δ b v t hy₁ hy₂)
    _ = (weightConstant 1 (by norm_num) l * weightConstant 2 (by norm_num) m)*∫ t : ℝ, ‖scalar j s T Δ b t‖ := integral_const_mul _ _
    _ ≤ (weightConstant 1 (by norm_num) l * weightConstant 2 (by norm_num) m)*(M*Δ^j) :=
      mul_le_mul_of_nonneg_left (hMb s T Δ b hs hΔ hΔT hb).2 (by positivity)
    _ = _ := by ring

theorem exists_normalized_bound (j l m : ℕ) : ∃ C : ℝ,0<C ∧
    ∀ {q : ℕ} (χ : DirichletCharacter ℂ q) (s T Δ b y₁ y₂ v : ℝ),
      s^2=1 →1≤Δ →Δ≤T →|b|≤T →0<y₁ →0<y₂ →
      ‖normalizedJet χ j l m s T Δ b y₁ y₂ v‖≤C*Δ^j := by
  obtain ⟨C,hC,hCb⟩ := exists_normalized_mass j l m
  refine ⟨C,hC,?_⟩
  intro q χ s T Δ b y₁ y₂ v hs hΔ hΔT hb hy₁ hy₂
  rw [normalizedJet,jet,← integral_const_mul]
  exact (norm_integral_le_integral_norm _).trans (hCb χ s T Δ b y₁ y₂ v hs hΔ hΔT hb hy₁ hy₂).2

end DirichletWeylBound.ShortPacketEnvelope
