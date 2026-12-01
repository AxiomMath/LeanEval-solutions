module

public import LeanEval.DirichletWeyl.WeylBoundDraft.ShortPacketRescale
public import LeanEval.DirichletWeyl.WeylBoundDraft.GrowingPacketMajorant

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.GrowingPacketRemote
open Complex Real MeasureTheory Set Filter ShortPacketEnvelope ShortPacketDensity
open CenteredExponentialMoments
open scoped Topology

/-- The original normalized mixed spectral integrand; no weight is replaced. -/
def integrand {q : ℕ} (χ : DirichletCharacter ℂ q) (j l m : ℕ)
    (s T Δ b y₁ y₂ v t : ℝ) : ℂ :=
  (y₁:ℂ)^l*(y₂:ℂ)^m*ShortPacketEnvelope.integrand χ j l m s T Δ b y₁ y₂ v t

def near (T b : ℝ) : Set ℝ := {t | |t-b|≤T/2}

lemma measurableSet_near (T b : ℝ) : MeasurableSet (near T b) :=
  (isClosed_le (continuous_abs.comp (continuous_id.sub continuous_const)) continuous_const).measurableSet

lemma exists_integrand_bound (j l m : ℕ) : ∃ C : ℝ,0<C ∧
    ∀ {q : ℕ} (χ : DirichletCharacter ℂ q) (s T Δ b y₁ y₂ v t : ℝ),
      s^2=1 →1≤Δ →Δ≤T →|b|≤T →0<y₁ →0<y₂ →
      ‖integrand χ j l m s T Δ b y₁ y₂ v t‖≤C*(Δ^j/Δ)*base (j+1) ((t-b)/Δ) := by
  let W := CoupledPlusInterior.weightConstant 1 (by norm_num) l *
    CoupledPlusInterior.weightConstant 2 (by norm_num) m
  have hW : 0<W := mul_pos (CoupledPlusInterior.weightConstant_pos 1 (by norm_num) l)
    (CoupledPlusInterior.weightConstant_pos 2 (by norm_num) m)
  refine ⟨W*2^(j+2),by positivity,?_⟩
  intro q χ s T Δ b y₁ y₂ v t hs hΔ hΔT hb hy₁ hy₂
  have hT0 : 0<T := by linarith
  have hΔ0 : 0<Δ := by linarith
  calc
    _ ≤ W*‖scalar j s T Δ b t‖ := norm_normalized_integrand_le χ j l m s T Δ b v t hy₁ hy₂
    _ ≤ W*((2^(j+1)/(Δ*T))*ShortCenteredMoments.moment b Δ j t) :=
      mul_le_mul_of_nonneg_left (norm_scalar_le hT0 hΔ0 j hs b t) hW.le
    _ ≤ W*((2^(j+1)/(Δ*T))*(2*T*Δ^j*base (j+1) ((t-b)/Δ))) := by
      gcongr
      exact ShortCenteredMoments.moment_le_rescaled (hΔ.trans hΔT) hΔ0 hΔT hb j t
    _ = _ := by rw [show j+2=(j+1)+1 by omega,pow_succ];field_simp;ring

lemma integral_eq_normalizedJet {q : ℕ} (χ : DirichletCharacter ℂ q) (j l m : ℕ)
    (s T Δ b y₁ y₂ v : ℝ) :
    (∫ t : ℝ,integrand χ j l m s T Δ b y₁ y₂ v t)=normalizedJet χ j l m s T Δ b y₁ y₂ v := by
  change (∫ t : ℝ, (y₁:ℂ)^l*(y₂:ℂ)^m*ShortPacketEnvelope.integrand χ j l m s T Δ b y₁ y₂ v t)=_
  rw [integral_const_mul]
  rfl

lemma integrable_integrand {q : ℕ} (χ : DirichletCharacter ℂ q) (j l m : ℕ)
    {s T Δ b y₁ y₂ : ℝ} (hs : s^2=1) (hΔ : 1≤Δ) (hΔT : Δ≤T) (hb : |b|≤T)
    (hy₁ : 0<y₁) (hy₂ : 0<y₂) (v : ℝ) :
    Integrable (integrand χ j l m s T Δ b y₁ y₂ v) :=
  (ShortPacketEnvelope.integrable_integrand χ j l m hs hΔ hΔT hb hy₁ hy₂ v).const_mul _

lemma split {q : ℕ} (χ : DirichletCharacter ℂ q) (j l m : ℕ)
    {s T Δ b y₁ y₂ : ℝ} (hs : s^2=1) (hΔ : 1≤Δ) (hΔT : Δ≤T) (hb : |b|≤T)
    (hy₁ : 0<y₁) (hy₂ : 0<y₂) (v : ℝ) :
    normalizedJet χ j l m s T Δ b y₁ y₂ v=
      (∫ t : ℝ,(near T b).indicator (integrand χ j l m s T Δ b y₁ y₂ v) t)+
      ∫ t : ℝ,(near T b)ᶜ.indicator (integrand χ j l m s T Δ b y₁ y₂ v) t := by
  have hi := integrable_integrand χ j l m hs hΔ hΔT hb hy₁ hy₂ v
  rw [← integral_eq_normalizedJet,← integral_add (hi.indicator (measurableSet_near T b))
    (hi.indicator (measurableSet_near T b).compl)]
  apply integral_congr_ae
  filter_upwards [] with t
  by_cases ht : t∈near T b <;> simp [ht]

/-- Uniform exponentially small mass of the literal remote component, for all mixed jets. -/
theorem exists_remote_mass (j l m : ℕ) : ∃ C : ℝ,0<C ∧
    ∀ {q : ℕ} (χ : DirichletCharacter ℂ q) (s T Δ b y₁ y₂ v : ℝ),
      s^2=1 →1≤Δ →Δ≤T →|b|≤T →0<y₁ →0<y₂ →
      (∫ t : ℝ,‖(near T b)ᶜ.indicator (integrand χ j l m s T Δ b y₁ y₂ v) t‖)≤
        C*Δ^j*Real.exp (-T/(4*Δ)) := by
  obtain ⟨C,hC,hbound⟩ := exists_integrand_bound j l m
  let M := (∫ u : ℝ,base (j+1) u)+1
  have hM : 0<M := by
    have h0 : (0:ℝ)≤∫ u : ℝ,base (j+1) u := MeasureTheory.integral_nonneg (fun u => base_nonneg (j+1) u)
    dsimp [M]
    linarith
  refine ⟨C*2^(j+1)*2*M,by positivity,?_⟩
  intro q χ s T Δ b y₁ y₂ v hs hΔ hΔT hb hy₁ hy₂
  have hΔ0 : 0<Δ := by linarith
  let K := C*(Δ^j/Δ)*2^(j+1)*Real.exp (-T/(4*Δ))
  have hK : 0≤K := by dsimp [K];positivity
  have hi := (integrable_integrand χ j l m hs hΔ hΔT hb hy₁ hy₂ v).indicator (measurableSet_near T b).compl
  have hbnd (t : ℝ) : ‖(near T b)ᶜ.indicator (integrand χ j l m s T Δ b y₁ y₂ v) t‖≤
      K*base (j+1) ((t-b)/(2*Δ)) := by
    by_cases ht : t∈near T b
    · simp only [Set.indicator_of_notMem (show t∉(near T b)ᶜ by simpa using ht),norm_zero]
      exact mul_nonneg hK (base_nonneg _ _)
    · rw [Set.indicator_of_mem (show t∈(near T b)ᶜ from ht)]
      have hu : T/(2*Δ)≤|(t-b)/Δ| := by
        rw [abs_div,abs_of_pos hΔ0,show T/(2*Δ)=(T/2)/Δ by ring]
        apply div_le_div_of_nonneg_right _ hΔ0.le
        exact (lt_of_not_ge ht).le
      have htail := GrowingPacketMajorant.base_remote_le (j+1) hu
      apply (hbound χ s T Δ b y₁ y₂ v t hs hΔ hΔT hb hy₁ hy₂).trans
      apply (mul_le_mul_of_nonneg_left htail (by positivity : 0≤C*(Δ^j/Δ))).trans_eq
      dsimp [K]
      rw [show -(T/(2*Δ))/2= -T/(4*Δ) by ring,show (t-b)/Δ/2=(t-b)/(2*Δ) by ring]
      ring
  calc
    _ ≤ ∫ t : ℝ,K*base (j+1) ((t-b)/(2*Δ)) :=
      integral_mono hi.norm ((GrowingPacketMajorant.integrable_scaled (j+1) b (by positivity : 0<2*Δ)).const_mul K) hbnd
    _ = K*((2*Δ)*∫ u : ℝ,base (j+1) u) := by rw [integral_const_mul,integral_rescaled_base (by positivity : 0<2*Δ)]
    _ ≤ K*((2*Δ)*M) := by apply mul_le_mul_of_nonneg_left _ hK;apply mul_le_mul_of_nonneg_left _ (by positivity);dsimp [M];linarith
    _ = _ := by dsimp [K];field_simp

end DirichletWeylBound.GrowingPacketRemote
