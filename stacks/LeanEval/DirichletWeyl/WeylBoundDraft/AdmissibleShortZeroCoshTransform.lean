module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AdmissibleShortZeroPacketIdentity
public import LeanEval.DirichletWeyl.WeylBoundDraft.AdmissibleShortZeroCoshPackets
public import LeanEval.DirichletWeyl.WeylBoundDraft.AdmissibleShortHyperbolic

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
open Complex Real Set MeasureTheory Filter
namespace DirichletWeylBound.AdmissibleShortZeroCoshTransform
open AdmissibleShortPacketEnvelope ShortPacketIdentity

/-- Literal corrected mixed-amplitude transform, with its full-real PLUS normalization. -/
def jet {q : ℕ} (χ : DirichletCharacter ℂ q) (l m : ℕ) (T Δ y₁ y₂ x : ℝ) : ℂ :=
  (2/(Real.pi:ℂ))*(Δ:ℂ)*(T:ℂ)*∫v : ℝ,
    (Real.cos (x*Real.cosh v):ℂ)*AdmissibleShortCoshAmplitude.jet χ 0 l m T Δ y₁ y₂ v

lemma zero_eq_actual {q : ℕ} (χ : DirichletCharacter ℂ q) {T Δ y₁ y₂ x : ℝ}
    (hΔ : 1≤Δ) (hDT : Δ≤T) (hy₁ : 0<y₁) (hy₂ : 0<y₂) (hx : 0<x) :
    jet χ 0 0 T Δ y₁ y₂ x=AdmissibleShortTransform.transform χ false T Δ y₁ y₂ x := by
  rw [AdmissibleShortHyperbolic.plus_full χ hΔ hDT hy₁ hy₂ hx]
  simp only [jet,AdmissibleShortCoshAmplitude.amplitude_eq_jet χ hΔ hDT hy₁ hy₂]

/-- Each center retains the exact cosh phase and the corrected normalized packet. -/
def packet {q : ℕ} (χ : DirichletCharacter ℂ q) (l m : ℕ) (T Δ β y₁ y₂ x v : ℝ) : ℂ :=
  (Real.cos (x*Real.cosh v):ℂ)*centerPhase (-1) β v*
    normalizedJet χ 0 l m (-1) T Δ β y₁ y₂ v

lemma integrable_packet {q : ℕ} (χ : DirichletCharacter ℂ q) (l m : ℕ)
    {T Δ β y₁ y₂ : ℝ} (hΔ : 1≤Δ) (hDT : Δ^2≤T) (hβ : |β|=T)
    (hy₁ : 0<y₁) (hy₂ : 0<y₂) (x : ℝ) : Integrable (packet χ l m T Δ β y₁ y₂ x) := by
  have hs : (-1:ℝ)^2=1 := by norm_num
  have hi := AdmissibleShortPacketDecay.integrable_normalized χ l m hs hΔ hDT hβ hy₁ hy₂
  have ha := (AdmissibleShortPacketDerivatives.smooth_normalized χ l m hs hΔ (by nlinarith) hβ.le hy₁ hy₂).continuous
  apply hi.norm.mono' (by
    have hp : Continuous (centerPhase (-1) β) := by unfold centerPhase;fun_prop
    have hc : Continuous (fun v : ℝ => (Real.cos (x*Real.cosh v):ℂ)) := by fun_prop
    exact ((hc.mul hp).mul ha).aestronglyMeasurable)
  filter_upwards [] with v
  have hp : ‖centerPhase (-1) β v‖=1 := by rw [centerPhase,Complex.norm_exp];simp
  rw [packet,norm_mul,norm_mul,hp,Complex.norm_real,Real.norm_eq_abs,mul_one]
  exact mul_le_of_le_one_left (norm_nonneg _) (Real.abs_cos_le_one _)

/-- Genuine corrected mixed-amplitude identity with both original centers and no omitted tails. -/
lemma two_integrals {q : ℕ} (χ : DirichletCharacter ℂ q) (l m : ℕ)
    {T Δ y₁ y₂ : ℝ} (hΔ : 1≤Δ) (hDT : Δ^2≤T) (hy₁ : 0<y₁) (hy₂ : 0<y₂) (x : ℝ) :
    jet χ l m T Δ y₁ y₂ x=(2/(Real.pi:ℂ))*(Δ:ℂ)*(T:ℂ)*
      ((∫v : ℝ,packet χ l m T Δ T y₁ y₂ x v)+
       (∫v : ℝ,packet χ l m T Δ (-T) y₁ y₂ x v)) := by
  have hT : 0≤T := by nlinarith
  have hp := integrable_packet χ l m hΔ hDT (abs_of_nonneg hT) hy₁ hy₂ x
  have hm := integrable_packet χ l m hΔ hDT (by rw [abs_neg,abs_of_nonneg hT]) hy₁ hy₂ x
  have hDT' : Δ≤T := by nlinarith
  rw [jet]
  simp_rw [AdmissibleShortZeroPacketIdentity.jet_two_packets χ l m hΔ hDT' hy₁ hy₂,mul_add,←mul_assoc]
  simpa only [mul_add,packet] using
    congrArg (fun z : ℂ => (2/(Real.pi:ℂ))*(Δ:ℂ)*(T:ℂ)*z) (integral_add hp hm)

/-- True corrected small-argument estimate, retaining both complete packet tails. -/
lemma exists_geometric_bound (n l m : ℕ) : ∃C : ℝ,0<C ∧
    ∀{q : ℕ}(χ : DirichletCharacter ℂ q)(T Δ y₁ y₂ x R : ℝ),1≤Δ → Δ^2≤T → 0<y₁ → 0<y₂ →
      0<R → R≤1 → ‖jet χ l m T Δ y₁ y₂ x‖≤
        C*Δ*T*(R*((1+Δ*R+|x| *R^2)/(T*R))^n+1/Δ/(1+Δ*R)^n) := by
  obtain ⟨C,hC,hc⟩ := AdmissibleShortZeroCoshPackets.exists_cosine_bound n l m
  refine ⟨4*C/Real.pi,by positivity,?_⟩
  intro q χ T Δ y₁ y₂ x R hΔ hDT hy₁ hy₂ hR hR1
  have hT : 0≤T := by nlinarith
  have hD : 0≤Δ := by linarith
  have hp := hc χ (-1) T Δ T y₁ y₂ x R (by norm_num) hΔ hDT (abs_of_nonneg hT) hy₁ hy₂ hR hR1
  have hm := hc χ (-1) T Δ (-T) y₁ y₂ x R (by norm_num) hΔ hDT (by rw [abs_neg,abs_of_nonneg hT]) hy₁ hy₂ hR hR1
  change ‖∫v : ℝ,packet χ l m T Δ T y₁ y₂ x v‖≤_ at hp
  change ‖∫v : ℝ,packet χ l m T Δ (-T) y₁ y₂ x v‖≤_ at hm
  rw [two_integrals χ l m hΔ hDT hy₁ hy₂ x,norm_mul]
  have hn : ‖(2/(Real.pi:ℂ))*(Δ:ℂ)*(T:ℂ)‖=(2/Real.pi)*Δ*T := by
    simp [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hD,abs_of_nonneg hT,abs_of_pos Real.pi_pos]
  rw [hn]
  exact (mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add hp hm)) (by positivity)).trans_eq (by ring)

end DirichletWeylBound.AdmissibleShortZeroCoshTransform
