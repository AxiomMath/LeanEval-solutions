module

public import LeanEval.DirichletWeyl.WeylBoundDraft.ShortPacketDerivatives
public import LeanEval.DirichletWeyl.WeylBoundDraft.ShortCoshMixedJets

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
open Complex Real MeasureTheory Set Filter
open scoped Topology ContDiff
namespace DirichletWeylBound.ShortPacketIdentity
open ShortPacketDensity ShortPacketEnvelope

def centerPhase (s b v : ℝ) : ℂ := Complex.exp (2*(s : ℂ)*I*(b : ℂ)*(v : ℂ))

lemma center_phase (s b v t : ℝ) : centerPhase s b v * phase s b v t=phase s 0 v t := by
  rw [centerPhase,phase,phase,← Complex.exp_add]
  congr 1
  push_cast
  ring

lemma center_mul_integrand {q : ℕ} (χ : DirichletCharacter ℂ q) (l m : ℕ)
    (s T Δ b y₁ y₂ v t : ℝ) :
    centerPhase s b v * integrand χ 0 l m s T Δ b y₁ y₂ v t =
      (density T Δ b t : ℂ)*iteratedDeriv l (GL2AFEWeight.weight χ 1 t) y₁ *
        iteratedDeriv m (GL2AFEWeight.weight χ 2 t) y₂ * phase s 0 v t := by
  simp only [integrand,scalar,pow_zero,one_mul]
  rw [show centerPhase s b v * ((density T Δ b t : ℂ)*
      iteratedDeriv l (GL2AFEWeight.weight χ 1 t) y₁ * iteratedDeriv m (GL2AFEWeight.weight χ 2 t) y₂ * phase s b v t)=
    (density T Δ b t : ℂ)*iteratedDeriv l (GL2AFEWeight.weight χ 1 t) y₁ *
      iteratedDeriv m (GL2AFEWeight.weight χ 2 t) y₂ * (centerPhase s b v*phase s b v t) by ring,
    center_phase]

lemma integrand_neg_center {q : ℕ} (χ : DirichletCharacter ℂ q) (j l m : ℕ)
    (s T Δ b y₁ y₂ v t : ℝ) :
    integrand χ j l m s T Δ (-b) y₁ y₂ v (-t)=integrand χ j l m (-s) T Δ b y₁ y₂ v t := by
  have hw (r : ℕ) : GL2AFEWeight.weight χ r (-t)=GL2AFEWeight.weight χ r t :=
    funext (GL2AFEWeight.weight_neg χ r t)
  have he : 2*(s : ℂ)*I*((-t- -b : ℝ) : ℂ)=2*((-s : ℝ) : ℂ)*I*((t-b : ℝ) : ℂ) := by
    push_cast
    ring
  simp only [integrand,scalar,phase,density_neg,hw,he]

lemma jet_neg_center {q : ℕ} (χ : DirichletCharacter ℂ q) (j l m : ℕ)
    (s T Δ b y₁ y₂ v : ℝ) :
    jet χ j l m s T Δ (-b) y₁ y₂ v=jet χ j l m (-s) T Δ b y₁ y₂ v := by
  rw [jet,← integral_neg_eq_self (fun t => integrand χ j l m s T Δ (-b) y₁ y₂ v t)]
  simp_rw [integrand_neg_center]
  rfl

lemma centerPhase_neg (s b v : ℝ) : centerPhase s (-b) v=centerPhase (-s) b v := by
  unfold centerPhase
  congr 1
  push_cast
  ring

lemma realIntegrand_split {q : ℕ} (χ : DirichletCharacter ℂ q) (l m : ℕ)
    (T Δ y₁ y₂ v t : ℝ) :
    ShortCoshMixedJets.realIntegrand χ 0 l m T Δ y₁ y₂ v t =
      centerPhase (-1) T v*integrand χ 0 l m (-1) T Δ T y₁ y₂ v t+
      centerPhase (-1) (-T) v*integrand χ 0 l m (-1) T Δ (-T) y₁ y₂ v t := by
  rw [center_mul_integrand,center_mul_integrand]
  have he : phase (-1) 0 v t=Complex.exp (-2*((t : ℂ)*I)*(v : ℂ)) := by
    unfold phase
    congr 1
    push_cast
    ring
  rw [he]
  rw [show (density T Δ T t : ℂ)*iteratedDeriv l (GL2AFEWeight.weight χ 1 t) y₁*
      iteratedDeriv m (GL2AFEWeight.weight χ 2 t) y₂*Complex.exp (-2*((t : ℂ)*I)*(v : ℂ))+
      (density T Δ (-T) t : ℂ)*iteratedDeriv l (GL2AFEWeight.weight χ 1 t) y₁*
      iteratedDeriv m (GL2AFEWeight.weight χ 2 t) y₂*Complex.exp (-2*((t : ℂ)*I)*(v : ℂ))=
    ((density T Δ T t+density T Δ (-T) t : ℝ) : ℂ)*iteratedDeriv l (GL2AFEWeight.weight χ 1 t) y₁*
      iteratedDeriv m (GL2AFEWeight.weight χ 2 t) y₂*Complex.exp (-2*((t : ℂ)*I)*(v : ℂ)) by push_cast;ring,
    density_add]
  rw [ShortCoshMixedJets.realIntegrand,ShortCoshSpectral.spectralBase_real]
  simp only [pow_zero,one_mul]
  ring

lemma realJet_two_packets {q : ℕ} (χ : DirichletCharacter ℂ q) (l m : ℕ)
    {T Δ y₁ y₂ : ℝ} (hΔ : 1≤Δ) (hΔT : Δ≤T) (hy₁ : 0<y₁) (hy₂ : 0<y₂) (v : ℝ) :
    ShortCoshMixedJets.realJet χ 0 l m T Δ y₁ y₂ v =
      centerPhase (-1) T v*jet χ 0 l m (-1) T Δ T y₁ y₂ v+
      centerPhase (-1) (-T) v*jet χ 0 l m (-1) T Δ (-T) y₁ y₂ v := by
  have hT : 0<T := by linarith
  have hp := integrable_integrand χ 0 l m (by norm_num : (-1 : ℝ)^2=1) hΔ hΔT
    (by rw [abs_of_pos hT]) hy₁ hy₂ v
  have hm := integrable_integrand χ 0 l m (by norm_num : (-1 : ℝ)^2=1) hΔ hΔT
    (by rw [abs_neg,abs_of_pos hT]) hy₁ hy₂ v
  simp only [ShortCoshMixedJets.realJet]
  simp_rw [realIntegrand_split]
  rw [integral_add (hp.const_mul _) (hm.const_mul _),integral_const_mul,integral_const_mul]
  rfl

/-- Exact four-packet decomposition of the actual normalized mixed-y amplitude.
The factor 1/2 is the cosine-to-exponentials coefficient. -/
theorem normalized_four_packets {q : ℕ} (χ : DirichletCharacter ℂ q) (l m : ℕ)
    {T Δ y₁ y₂ : ℝ} (hΔ : 1≤Δ) (hΔT : Δ≤T) (hy₁ : 0<y₁) (hy₂ : 0<y₂) (v : ℝ) :
    ShortCoshAmplitude.jet χ 0 l m T Δ y₁ y₂ v = (1/2 : ℂ)*
      (centerPhase 1 T v*normalizedJet χ 0 l m 1 T Δ T y₁ y₂ v+
       centerPhase (-1) T v*normalizedJet χ 0 l m (-1) T Δ T y₁ y₂ v+
       centerPhase 1 (-T) v*normalizedJet χ 0 l m 1 T Δ (-T) y₁ y₂ v+
       centerPhase (-1) (-T) v*normalizedJet χ 0 l m (-1) T Δ (-T) y₁ y₂ v) := by
  rw [← ShortCoshMixedJets.scaled_realJet χ 0 l m T Δ v hy₁ hy₂,
    realJet_two_packets χ l m hΔ hΔT hy₁ hy₂]
  simp only [normalizedJet,jet_neg_center,centerPhase_neg,neg_neg]
  ring

theorem amplitude_four_packets {q : ℕ} (χ : DirichletCharacter ℂ q)
    {T Δ y₁ y₂ : ℝ} (hΔ : 1≤Δ) (hΔT : Δ≤T) (hy₁ : 0<y₁) (hy₂ : 0<y₂) (v : ℝ) :
    ShortCoshAmplitude.amplitude χ T Δ y₁ y₂ v = (1/2 : ℂ)*
      (centerPhase 1 T v*envelope χ 1 T Δ T y₁ y₂ v+
       centerPhase (-1) T v*envelope χ (-1) T Δ T y₁ y₂ v+
       centerPhase 1 (-T) v*envelope χ 1 T Δ (-T) y₁ y₂ v+
       centerPhase (-1) (-T) v*envelope χ (-1) T Δ (-T) y₁ y₂ v) := by
  rw [ShortCoshAmplitude.amplitude_eq_jet χ hΔ hΔT hy₁ hy₂]
  simpa only [normalizedJet,pow_zero,one_mul,envelope] using normalized_four_packets χ 0 0 hΔ hΔT hy₁ hy₂ v

end DirichletWeylBound.ShortPacketIdentity
