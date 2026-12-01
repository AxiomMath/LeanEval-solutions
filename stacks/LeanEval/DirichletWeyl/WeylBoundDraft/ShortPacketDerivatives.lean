module

public import LeanEval.DirichletWeyl.WeylBoundDraft.ShortPacketEnvelope

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
open Complex Real MeasureTheory Set Filter
open scoped Topology ContDiff
namespace DirichletWeylBound.ShortPacketDerivatives
open ShortPacketDensity ShortPacketEnvelope CoupledPlusInterior

lemma hasDerivAt_integrand_v {q : ℕ} (χ : DirichletCharacter ℂ q) (j l m : ℕ)
    (s T Δ b y₁ y₂ v t : ℝ) :
    HasDerivAt (fun v => integrand χ j l m s T Δ b y₁ y₂ v t)
      (integrand χ (j+1) l m s T Δ b y₁ y₂ v t) v := by
  have h := (((hasDerivAt_id v).ofReal_comp.const_mul (2*(s : ℂ)*I*((t-b : ℝ) : ℂ))).cexp).const_mul
    (scalar j s T Δ b t * iteratedDeriv l (GL2AFEWeight.weight χ 1 t) y₁ * iteratedDeriv m (GL2AFEWeight.weight χ 2 t) y₂)
  convert h using 1 <;> first | rfl | (simp only [ShortPacketEnvelope.integrand,phase,scalar,pow_succ,id_eq,Complex.ofReal_one,mul_one]; ring)

lemma hasDerivAt_integrand_y1 {q : ℕ} (χ : DirichletCharacter ℂ q) (j l m : ℕ)
    (s T Δ b y₂ v t : ℝ) {y₁ : ℝ} (hy₁ : 0<y₁) :
    HasDerivAt (fun y₁ => integrand χ j l m s T Δ b y₁ y₂ v t)
      (integrand χ j (l+1) m s T Δ b y₁ y₂ v t) y₁ := by
  exact (((hasDerivAt_weight_deriv χ 1 (by norm_num) l t hy₁).const_mul _).mul_const _).mul_const _

lemma hasDerivAt_integrand_y2 {q : ℕ} (χ : DirichletCharacter ℂ q) (j l m : ℕ)
    (s T Δ b y₁ v t : ℝ) {y₂ : ℝ} (hy₂ : 0<y₂) :
    HasDerivAt (fun y₂ => integrand χ j l m s T Δ b y₁ y₂ v t)
      (integrand χ j l (m+1) s T Δ b y₁ y₂ v t) y₂ := by
  exact ((hasDerivAt_weight_deriv χ 2 (by norm_num) m t hy₂).const_mul _).mul_const _

lemma hasDerivAt_jet_v {q : ℕ} (χ : DirichletCharacter ℂ q) (j l m : ℕ)
    {s T Δ b y₁ y₂ : ℝ} (hs : s^2=1) (hΔ : 1≤Δ) (hΔT : Δ≤T) (hb : |b|≤T)
    (hy₁ : 0<y₁) (hy₂ : 0<y₂) (v : ℝ) :
    HasDerivAt (fun v => jet χ j l m s T Δ b y₁ y₂ v)
      (jet χ (j+1) l m s T Δ b y₁ y₂ v) v := by
  obtain ⟨M,hM,hMb⟩ := exists_scalar_mass (j+1)
  have hm : ∀ᶠ z in 𝓝 v, AEStronglyMeasurable (integrand χ j l m s T Δ b y₁ y₂ z) volume :=
    Eventually.of_forall (fun z => (continuous_integrand χ j l m s T Δ b z hy₁ hy₂).aestronglyMeasurable)
  have hbound : ∀ᵐ t : ℝ, ∀ z ∈ (univ : Set ℝ), ‖integrand χ (j+1) l m s T Δ b y₁ y₂ z t‖ ≤
      (weightConstant 1 (by norm_num) l/y₁^l)*(weightConstant 2 (by norm_num) m/y₂^m)*‖scalar (j+1) s T Δ b t‖ :=
    Eventually.of_forall (fun t z _ => norm_integrand_le χ (j+1) l m s T Δ b z t hy₁ hy₂ le_rfl le_rfl)
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (univ_mem : (univ : Set ℝ) ∈ 𝓝 v) hm
    (integrable_integrand χ j l m hs hΔ hΔT hb hy₁ hy₂ v)
    (continuous_integrand χ (j+1) l m s T Δ b v hy₁ hy₂).aestronglyMeasurable hbound
    (((hMb s T Δ b hs hΔ hΔT hb).1).norm.const_mul _)
    (Eventually.of_forall (fun t z _ => hasDerivAt_integrand_v χ j l m s T Δ b y₁ y₂ z t))).2

lemma hasDerivAt_jet_y1 {q : ℕ} (χ : DirichletCharacter ℂ q) (j l m : ℕ)
    {s T Δ b y₁ y₂ : ℝ} (hs : s^2=1) (hΔ : 1≤Δ) (hΔT : Δ≤T) (hb : |b|≤T)
    (hy₁ : 0<y₁) (hy₂ : 0<y₂) (v : ℝ) :
    HasDerivAt (fun y₁ => jet χ j l m s T Δ b y₁ y₂ v)
      (jet χ j (l+1) m s T Δ b y₁ y₂ v) y₁ := by
  obtain ⟨M,hM,hMb⟩ := exists_scalar_mass j
  have hn : Ioi (y₁/2) ∈ 𝓝 y₁ := Ioi_mem_nhds (by linarith)
  have hm : ∀ᶠ z in 𝓝 y₁, AEStronglyMeasurable (integrand χ j l m s T Δ b z y₂ v) volume := by
    filter_upwards [hn] with z hz
    exact (continuous_integrand χ j l m s T Δ b v (by simp only [mem_Ioi] at hz;linarith) hy₂).aestronglyMeasurable
  have hbound : ∀ᵐ t : ℝ, ∀ z ∈ Ioi (y₁/2), ‖integrand χ j (l+1) m s T Δ b z y₂ v t‖ ≤
      (weightConstant 1 (by norm_num) (l+1)/(y₁/2)^(l+1))*(weightConstant 2 (by norm_num) m/y₂^m)*‖scalar j s T Δ b t‖ :=
    Eventually.of_forall (fun t z hz => norm_integrand_le χ j (l+1) m s T Δ b v t (by positivity) hy₂ hz.le le_rfl)
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le hn hm
    (integrable_integrand χ j l m hs hΔ hΔT hb hy₁ hy₂ v)
    (continuous_integrand χ j (l+1) m s T Δ b v hy₁ hy₂).aestronglyMeasurable hbound
    (((hMb s T Δ b hs hΔ hΔT hb).1).norm.const_mul _)
    (Eventually.of_forall (fun t z hz => hasDerivAt_integrand_y1 χ j l m s T Δ b y₂ v t
      (by simp only [mem_Ioi] at hz;linarith)))).2

lemma hasDerivAt_jet_y2 {q : ℕ} (χ : DirichletCharacter ℂ q) (j l m : ℕ)
    {s T Δ b y₁ y₂ : ℝ} (hs : s^2=1) (hΔ : 1≤Δ) (hΔT : Δ≤T) (hb : |b|≤T)
    (hy₁ : 0<y₁) (hy₂ : 0<y₂) (v : ℝ) :
    HasDerivAt (fun y₂ => jet χ j l m s T Δ b y₁ y₂ v)
      (jet χ j l (m+1) s T Δ b y₁ y₂ v) y₂ := by
  obtain ⟨M,hM,hMb⟩ := exists_scalar_mass j
  have hn : Ioi (y₂/2) ∈ 𝓝 y₂ := Ioi_mem_nhds (by linarith)
  have hm : ∀ᶠ z in 𝓝 y₂, AEStronglyMeasurable (integrand χ j l m s T Δ b y₁ z v) volume := by
    filter_upwards [hn] with z hz
    exact (continuous_integrand χ j l m s T Δ b v hy₁ (by simp only [mem_Ioi] at hz;linarith)).aestronglyMeasurable
  have hbound : ∀ᵐ t : ℝ, ∀ z ∈ Ioi (y₂/2), ‖integrand χ j l (m+1) s T Δ b y₁ z v t‖ ≤
      (weightConstant 1 (by norm_num) l/y₁^l)*(weightConstant 2 (by norm_num) (m+1)/(y₂/2)^(m+1))*‖scalar j s T Δ b t‖ :=
    Eventually.of_forall (fun t z hz => norm_integrand_le χ j l (m+1) s T Δ b v t hy₁ (by positivity) le_rfl hz.le)
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le hn hm
    (integrable_integrand χ j l m hs hΔ hΔT hb hy₁ hy₂ v)
    (continuous_integrand χ j l (m+1) s T Δ b v hy₁ hy₂).aestronglyMeasurable hbound
    (((hMb s T Δ b hs hΔ hΔT hb).1).norm.const_mul _)
    (Eventually.of_forall (fun t z hz => hasDerivAt_integrand_y2 χ j l m s T Δ b y₁ v t
      (by simp only [mem_Ioi] at hz;linarith)))).2

lemma iteratedDeriv_jet_v {q : ℕ} (χ : DirichletCharacter ℂ q) (j l m : ℕ)
    {s T Δ b y₁ y₂ : ℝ} (hs : s^2=1) (hΔ : 1≤Δ) (hΔT : Δ≤T) (hb : |b|≤T)
    (hy₁ : 0<y₁) (hy₂ : 0<y₂) :
    iteratedDeriv j (fun v => jet χ 0 l m s T Δ b y₁ y₂ v)=fun v => jet χ j l m s T Δ b y₁ y₂ v := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [iteratedDeriv_succ,ih]
    exact funext (fun v => (hasDerivAt_jet_v χ j l m hs hΔ hΔT hb hy₁ hy₂ v).deriv)

lemma iteratedDeriv_jet_y1 {q : ℕ} (χ : DirichletCharacter ℂ q) (j l m : ℕ)
    {s T Δ b y₁ y₂ : ℝ} (hs : s^2=1) (hΔ : 1≤Δ) (hΔT : Δ≤T) (hb : |b|≤T)
    (hy₁ : 0<y₁) (hy₂ : 0<y₂) (v : ℝ) :
    iteratedDeriv l (fun y₁ => jet χ j 0 m s T Δ b y₁ y₂ v) y₁=jet χ j l m s T Δ b y₁ y₂ v :=
  iteratedDeriv_sequence (fun l y₁ => jet χ j l m s T Δ b y₁ y₂ v)
    (fun l _ hy₁ => hasDerivAt_jet_y1 χ j l m hs hΔ hΔT hb hy₁ hy₂ v) l hy₁

lemma iteratedDeriv_jet_mixed {q : ℕ} (χ : DirichletCharacter ℂ q) (j l m : ℕ)
    {s T Δ b y₁ y₂ : ℝ} (hs : s^2=1) (hΔ : 1≤Δ) (hΔT : Δ≤T) (hb : |b|≤T)
    (hy₁ : 0<y₁) (hy₂ : 0<y₂) (v : ℝ) :
    iteratedDeriv m (fun y₂ => iteratedDeriv l
      (fun y₁ => jet χ j 0 0 s T Δ b y₁ y₂ v) y₁) y₂=jet χ j l m s T Δ b y₁ y₂ v := by
  have he : (fun y₂ => iteratedDeriv l (fun y₁ => jet χ j 0 0 s T Δ b y₁ y₂ v) y₁)=ᶠ[𝓝 y₂]
      fun y₂ => jet χ j l 0 s T Δ b y₁ y₂ v := by
    filter_upwards [Ioi_mem_nhds hy₂] with z hz
    exact iteratedDeriv_jet_y1 χ j l 0 hs hΔ hΔT hb hy₁ hz v
  rw [he.iteratedDeriv_eq]
  exact iteratedDeriv_sequence (fun m y₂ => jet χ j l m s T Δ b y₁ y₂ v)
    (fun m _ hy₂ => hasDerivAt_jet_y2 χ j l m hs hΔ hΔT hb hy₁ hy₂ v) m hy₂

lemma envelope_mixed_deriv {q : ℕ} (χ : DirichletCharacter ℂ q) (j l m : ℕ)
    {s T Δ b y₁ y₂ : ℝ} (hs : s^2=1) (hΔ : 1≤Δ) (hΔT : Δ≤T) (hb : |b|≤T)
    (hy₁ : 0<y₁) (hy₂ : 0<y₂) (v : ℝ) :
    iteratedDeriv j (fun v => iteratedDeriv m (fun y₂ => iteratedDeriv l
      (fun y₁ => envelope χ s T Δ b y₁ y₂ v) y₁) y₂) v=jet χ j l m s T Δ b y₁ y₂ v := by
  unfold envelope
  simp_rw [iteratedDeriv_jet_mixed χ 0 l m hs hΔ hΔT hb hy₁ hy₂]
  rw [iteratedDeriv_jet_v χ j l m hs hΔ hΔT hb hy₁ hy₂]

/-- Actual mixed envelope derivatives have short scale Delta^j, not center scale T^j. -/
theorem exists_envelope_mixed_bound (j l m : ℕ) : ∃ C : ℝ,0<C ∧
    ∀ {q : ℕ} (χ : DirichletCharacter ℂ q) (s T Δ b y₁ y₂ v : ℝ),
      s^2=1 →1≤Δ →Δ≤T →|b|≤T →0<y₁ →0<y₂ →
      ‖(y₁ : ℂ)^l*(y₂ : ℂ)^m*iteratedDeriv j (fun v => iteratedDeriv m (fun y₂ => iteratedDeriv l
        (fun y₁ => envelope χ s T Δ b y₁ y₂ v) y₁) y₂) v‖≤C*Δ^j := by
  obtain ⟨C,hC,hCb⟩ := exists_normalized_bound j l m
  refine ⟨C,hC,?_⟩
  intro q χ s T Δ b y₁ y₂ v hs hΔ hΔT hb hy₁ hy₂
  rw [envelope_mixed_deriv χ j l m hs hΔ hΔT hb hy₁ hy₂]
  exact hCb χ s T Δ b y₁ y₂ v hs hΔ hΔT hb hy₁ hy₂

end DirichletWeylBound.ShortPacketDerivatives
