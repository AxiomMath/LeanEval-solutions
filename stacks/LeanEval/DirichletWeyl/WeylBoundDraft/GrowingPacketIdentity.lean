module

public import LeanEval.DirichletWeyl.WeylBoundDraft.GrowingPacketContour
public import LeanEval.DirichletWeyl.WeylBoundDraft.UnitPacketIdentity
public import LeanEval.DirichletWeyl.WeylBoundDraft.ShortPacketComplete

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.GrowingPacketIdentity
open Complex MeasureTheory Set Filter
open scoped Topology

lemma density_real (T Δ b t : ℝ) :
    GrowingPacketSpectral.density T Δ b ((t:ℂ)*I)=(ShortPacketDensity.density T Δ b t:ℂ) := by
  have ht : -I*((t:ℂ)*I)=(t:ℂ) := by ring_nf;simp [I_sq]
  rw [GrowingPacketSpectral.density,ht,Complex.tan_eq_sin_div_cos,
    show (Real.pi:ℂ)*((t:ℂ)*I)=((Real.pi*t:ℝ):ℂ)*I by push_cast;ring,
    Complex.sin_mul_I,Complex.cos_mul_I]
  simp only [← Complex.ofReal_sinh,← Complex.ofReal_cosh,ShortPacketDensity.density,
    Real.tanh_eq_sinh_div_cosh]
  push_cast
  ring_nf
  simp only [I_sq]
  ring

lemma spectral_real {q : ℕ} (χ : DirichletCharacter ℂ q) (j l m : ℕ)
    (T Δ b v t : ℝ) {y₁ y₂ : ℝ} (hy₁ : 0<y₁) (hy₂ : 0<y₂) :
    GrowingPacketSpectral.spectral χ j l m T Δ b y₁ y₂ v ((t:ℂ)*I)=
      (y₁:ℂ)^l*(y₂:ℂ)^m*ShortPacketEnvelope.integrand χ j l m (-1) T Δ b y₁ y₂ v t := by
  have ht : -I*((t:ℂ)*I)=(t:ℂ) := by ring_nf;simp [I_sq]
  have he : -2*((t:ℂ)*I-(b:ℂ)*I)=2*((-1:ℝ):ℂ)*I*((t-b:ℝ):ℂ) := by push_cast;ring
  simp only [GrowingPacketSpectral.spectral,density_real,ht,he,
    GL2ComplexWeight.scaledJet_real χ 1 (by norm_num) l t hy₁,
    GL2ComplexWeight.scaledJet_real χ 2 (by norm_num) m t hy₂,
    ShortPacketEnvelope.integrand,ShortPacketEnvelope.phase,ShortPacketDensity.scalar]
  ring

lemma jet_eq_normalizedJet {q : ℕ} (χ : DirichletCharacter ℂ q) (j l m : ℕ)
    (T Δ b v : ℝ) {y₁ y₂ : ℝ} (hy₁ : 0<y₁) (hy₂ : 0<y₂) :
    GrowingPacketContour.jet χ j l m T Δ b y₁ y₂ v=
      ShortPacketEnvelope.normalizedJet χ j l m (-1) T Δ b y₁ y₂ v := by
  simp only [GrowingPacketContour.jet,VerticalContour.verticalIntegral,Complex.ofReal_zero,zero_add,
    ShortPacketEnvelope.normalizedJet,ShortPacketEnvelope.jet]
  rw [← integral_const_mul]
  exact integral_congr_ae (Eventually.of_forall (fun t => spectral_real χ j l m T Δ b v t hy₁ hy₂))

/-- A fixed interior shift gives uniform exponential decay, without any height loss. -/
theorem exists_normalizedJet_exp_bound (j l m : ℕ) : ∃ C : ℝ,0<C ∧
    ∀ {q : ℕ} (χ : DirichletCharacter ℂ q) (s T Δ b y₁ y₂ v : ℝ),
      s^2=1 → 1≤Δ → Δ≤T → |b|≤T → 0<y₁ → 0<y₂ →
      ‖ShortPacketEnvelope.normalizedJet χ j l m s T Δ b y₁ y₂ v‖≤C*Δ^j*Real.exp (-|v|/2) := by
  obtain ⟨C,hC,hbound⟩ := GrowingPacketContour.exists_jet_bound_nonneg j l m
  refine ⟨C,hC,?_⟩
  intro q χ s T Δ b y₁ y₂ v hs hΔ hΔT hb hy₁ hy₂
  have hp (s v : ℝ) (hs : s^2=1) (hv : 0≤v) :
      ‖ShortPacketEnvelope.normalizedJet χ j l m s T Δ b y₁ y₂ v‖≤C*Δ^j*Real.exp (-v/2) := by
    have h := hbound χ T Δ b y₁ y₂ v hΔ hΔT hb hy₁ hy₂ hv
    rw [jet_eq_normalizedJet χ j l m T Δ b v hy₁ hy₂] at h
    by_cases hs' : s = -1
    · simpa only [hs'] using h
    · have hs1 : s=1 := (sq_eq_one_iff.mp hs).resolve_right hs'
      have he := congrArg norm (ShortPacketSymmetry.normalizedJet_conj χ j l m (-1) T Δ b v hy₁ hy₂)
      simp only [norm_conj,neg_neg] at he
      simpa only [hs1,← he] using h
  by_cases hv : 0≤v
  · simpa only [abs_of_nonneg hv] using hp s v hs hv
  · have h := hp (-s) (-v) (by nlinarith) (by linarith)
    have he := UnitPacketIdentity.normalizedJet_neg_v χ j l m (-s) T Δ b y₁ y₂ v
    rw [he] at h
    simp only [neg_neg,norm_mul,norm_pow,norm_neg,norm_one,one_pow,one_mul] at h
    simpa only [abs_of_neg (lt_of_not_ge hv),neg_neg] using h

end DirichletWeylBound.GrowingPacketIdentity
