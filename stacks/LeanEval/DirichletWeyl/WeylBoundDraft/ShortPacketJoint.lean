module

public import LeanEval.DirichletWeyl.WeylBoundDraft.ShortPacketDerivatives
public import Mathlib.Analysis.Normed.Operator.Prod

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
open Complex Real MeasureTheory Set Filter
open scoped Topology ContDiff
namespace DirichletWeylBound.ShortPacketJoint
open ShortPacketDensity ShortPacketEnvelope ShortPacketDerivatives CoupledPlusInterior

abbrev Domain := ℝ × (ℝ × ℝ)
def region : Set Domain := {p | 0<p.1 ∧ 0<p.2.1}
def coord1 : Domain →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ (ℝ×ℝ)
def coord2 : Domain →L[ℝ] ℝ := (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ×ℝ))
def coord3 : Domain →L[ℝ] ℝ := (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ×ℝ))
def derivativeMap (z₁ z₂ z₃ : ℂ) : Domain →L[ℝ] ℂ :=
  coord1.smulRight z₁+coord2.smulRight z₂+coord3.smulRight z₃

lemma isOpen_region : IsOpen region :=
  (isOpen_lt continuous_const continuous_fst).inter
    (isOpen_lt continuous_const (continuous_fst.comp continuous_snd))

lemma norm_coords : ‖coord1‖≤1 ∧ ‖coord2‖≤1 ∧ ‖coord3‖≤1 := by
  have h (A : (ℝ×ℝ) →L[ℝ] ℝ) (hA : ‖A‖≤1) :
      ‖A.comp (ContinuousLinearMap.snd ℝ ℝ (ℝ×ℝ))‖≤1 := by
    apply (ContinuousLinearMap.opNorm_comp_le _ _).trans
    exact (mul_le_mul hA (ContinuousLinearMap.norm_snd_le _ _ _) (norm_nonneg _) (by norm_num)).trans_eq (by norm_num)
  exact ⟨ContinuousLinearMap.norm_fst_le _ _ _,h _ (ContinuousLinearMap.norm_fst_le _ _ _),
    h _ (ContinuousLinearMap.norm_snd_le _ _ _)⟩

lemma norm_derivativeMap (z₁ z₂ z₃ : ℂ) : ‖derivativeMap z₁ z₂ z₃‖≤‖z₁‖+‖z₂‖+‖z₃‖ := by
  unfold derivativeMap
  apply (norm_add_le _ _).trans
  apply add_le_add
  · apply (norm_add_le _ _).trans
    apply add_le_add
    · rw [ContinuousLinearMap.norm_smulRight_apply]
      exact mul_le_of_le_one_left (norm_nonneg _) norm_coords.1
    · rw [ContinuousLinearMap.norm_smulRight_apply]
      exact mul_le_of_le_one_left (norm_nonneg _) norm_coords.2.1
  · rw [ContinuousLinearMap.norm_smulRight_apply]
    exact mul_le_of_le_one_left (norm_nonneg _) norm_coords.2.2

lemma hasFDerivAt_integrand {q : ℕ} (χ : DirichletCharacter ℂ q) (j l m : ℕ)
    (s T Δ b t : ℝ) {p : Domain} (hp : p∈region) :
    HasFDerivAt (fun p : Domain => integrand χ j l m s T Δ b p.1 p.2.1 p.2.2 t)
      (derivativeMap (integrand χ j (l+1) m s T Δ b p.1 p.2.1 p.2.2 t)
        (integrand χ j l (m+1) s T Δ b p.1 p.2.1 p.2.2 t)
        (integrand χ (j+1) l m s T Δ b p.1 p.2.1 p.2.2 t)) p := by
  have h₁ := (hasDerivAt_weight_deriv χ 1 (by norm_num) l t hp.1).hasFDerivAt.comp p coord1.hasFDerivAt
  have h₂ := (hasDerivAt_weight_deriv χ 2 (by norm_num) m t hp.2).hasFDerivAt.comp p coord2.hasFDerivAt
  have h₃ : HasDerivAt (fun v => phase s b v t)
      (phase s b p.2.2 t*(2*(s : ℂ)*I*((t-b : ℝ) : ℂ))) p.2.2 := by
    simpa only [phase,id_eq,Complex.ofReal_one,mul_one] using
      (((hasDerivAt_id p.2.2).ofReal_comp.const_mul (2*(s : ℂ)*I*((t-b : ℝ) : ℂ))).cexp)
  have hh := (((h₁.const_mul (scalar j s T Δ b t)).mul h₂).mul (h₃.hasFDerivAt.comp p coord3.hasFDerivAt))
  convert hh using 1 <;> try rfl
  apply ContinuousLinearMap.ext
  intro z
  simp [derivativeMap,coord1,coord2,coord3,ShortPacketEnvelope.integrand,scalar,pow_succ,smul_eq_mul]
  ring

lemma continuous_integrand_derivativeMap {q : ℕ} (χ : DirichletCharacter ℂ q) (j l m : ℕ)
    (s T Δ b : ℝ) {p : Domain} (hp : p∈region) :
    Continuous (fun t => derivativeMap (integrand χ j (l+1) m s T Δ b p.1 p.2.1 p.2.2 t)
        (integrand χ j l (m+1) s T Δ b p.1 p.2.1 p.2.2 t)
        (integrand χ (j+1) l m s T Δ b p.1 p.2.1 p.2.2 t)) := by
  exact (((ContinuousLinearMap.smulRightL ℝ Domain ℂ coord1).continuous.comp
    (continuous_integrand χ j (l+1) m s T Δ b p.2.2 hp.1 hp.2)).add
    ((ContinuousLinearMap.smulRightL ℝ Domain ℂ coord2).continuous.comp
    (continuous_integrand χ j l (m+1) s T Δ b p.2.2 hp.1 hp.2))).add
    ((ContinuousLinearMap.smulRightL ℝ Domain ℂ coord3).continuous.comp
    (continuous_integrand χ (j+1) l m s T Δ b p.2.2 hp.1 hp.2))

lemma integral_derivativeMap {f g h : ℝ → ℂ} (hf : Integrable f) (hg : Integrable g) (hh : Integrable h) :
    (∫ t : ℝ, derivativeMap (f t) (g t) (h t))=
      derivativeMap (∫ t : ℝ, f t) (∫ t : ℝ, g t) (∫ t : ℝ, h t) := by
  let L₁ := ContinuousLinearMap.smulRightL ℝ Domain ℂ coord1
  let L₂ := ContinuousLinearMap.smulRightL ℝ Domain ℂ coord2
  let L₃ := ContinuousLinearMap.smulRightL ℝ Domain ℂ coord3
  change (∫ t : ℝ, L₁ (f t)+L₂ (g t)+L₃ (h t))=_
  have hsum := integral_add ((L₁.integrable_comp hf).add (L₂.integrable_comp hg)) (L₃.integrable_comp hh)
  simp only [Pi.add_apply] at hsum
  rw [hsum,integral_add (L₁.integrable_comp hf) (L₂.integrable_comp hg),
    L₁.integral_comp_comm hf,L₂.integral_comp_comm hg,L₃.integral_comp_comm hh]
  rfl

lemma hasFDerivAt_jet {q : ℕ} (χ : DirichletCharacter ℂ q) (j l m : ℕ)
    {s T Δ b : ℝ} (hs : s^2=1) (hΔ : 1≤Δ) (hΔT : Δ≤T) (hb : |b|≤T)
    {p : Domain} (hp : p∈region) :
    HasFDerivAt (fun p : Domain => jet χ j l m s T Δ b p.1 p.2.1 p.2.2)
      (derivativeMap (jet χ j (l+1) m s T Δ b p.1 p.2.1 p.2.2)
        (jet χ j l (m+1) s T Δ b p.1 p.2.1 p.2.2)
        (jet χ (j+1) l m s T Δ b p.1 p.2.1 p.2.2)) p := by
  let U : Set Domain := {z | p.1/2<z.1 ∧ p.2.1/2<z.2.1}
  have hu : IsOpen U := (isOpen_lt continuous_const continuous_fst).inter
    (isOpen_lt continuous_const (continuous_fst.comp continuous_snd))
  have hn : U∈𝓝 p := hu.mem_nhds ⟨by linarith [hp.1],by linarith [hp.2]⟩
  have hup {z : Domain} (hz : z∈U) : z∈region := ⟨by linarith [hp.1,hz.1],by linarith [hp.2,hz.2]⟩
  let B (l m : ℕ) : ℝ := (weightConstant 1 (by norm_num) l/(p.1/2)^l)*
    (weightConstant 2 (by norm_num) m/(p.2.1/2)^m)
  let g₁ (t : ℝ) := B (l+1) m * ‖scalar j s T Δ b t‖
  let g₂ (t : ℝ) := B l (m+1) * ‖scalar j s T Δ b t‖
  let g₃ (t : ℝ) := B l m * ‖scalar (j+1) s T Δ b t‖
  obtain ⟨M,hM,hMb⟩ := exists_scalar_mass j
  obtain ⟨N,hN,hNb⟩ := exists_scalar_mass (j+1)
  have hi : Integrable (fun t => g₁ t+g₂ t+g₃ t) :=
    (((hMb s T Δ b hs hΔ hΔT hb).1.norm.const_mul _).add
      ((hMb s T Δ b hs hΔ hΔT hb).1.norm.const_mul _)).add
      ((hNb s T Δ b hs hΔ hΔT hb).1.norm.const_mul _)
  have hm : ∀ᶠ z in 𝓝 p, AEStronglyMeasurable
      (fun t => integrand χ j l m s T Δ b z.1 z.2.1 z.2.2 t) volume := by
    filter_upwards [hn] with z hz
    exact (continuous_integrand χ j l m s T Δ b z.2.2 (hup hz).1 (hup hz).2).aestronglyMeasurable
  have hbound : ∀ᵐ t : ℝ, ∀ z∈U,
      ‖derivativeMap (integrand χ j (l+1) m s T Δ b z.1 z.2.1 z.2.2 t)
        (integrand χ j l (m+1) s T Δ b z.1 z.2.1 z.2.2 t)
        (integrand χ (j+1) l m s T Δ b z.1 z.2.1 z.2.2 t)‖≤g₁ t+g₂ t+g₃ t := by
    filter_upwards [] with t z hz
    apply (norm_derivativeMap _ _ _).trans
    apply add_le_add
    · apply add_le_add
      · exact norm_integrand_le χ j (l+1) m s T Δ b z.2.2 t (by linarith [hp.1]) (by linarith [hp.2]) hz.1.le hz.2.le
      · exact norm_integrand_le χ j l (m+1) s T Δ b z.2.2 t (by linarith [hp.1]) (by linarith [hp.2]) hz.1.le hz.2.le
    · exact norm_integrand_le χ (j+1) l m s T Δ b z.2.2 t (by linarith [hp.1]) (by linarith [hp.2]) hz.1.le hz.2.le
  have hd := hasFDerivAt_integral_of_dominated_of_fderiv_le hn hm
    (integrable_integrand χ j l m hs hΔ hΔT hb hp.1 hp.2 p.2.2)
    (continuous_integrand_derivativeMap χ j l m s T Δ b hp).aestronglyMeasurable hbound hi
    (Eventually.of_forall (fun t z hz => hasFDerivAt_integrand χ j l m s T Δ b t (hup hz)))
  rw [integral_derivativeMap
    (integrable_integrand χ j (l+1) m hs hΔ hΔT hb hp.1 hp.2 p.2.2)
    (integrable_integrand χ j l (m+1) hs hΔ hΔT hb hp.1 hp.2 p.2.2)
    (integrable_integrand χ (j+1) l m hs hΔ hΔT hb hp.1 hp.2 p.2.2)] at hd
  exact hd

lemma contDiffOn_jet_finite {q : ℕ} (χ : DirichletCharacter ℂ q) (n j l m : ℕ)
    {s T Δ b : ℝ} (hs : s^2=1) (hΔ : 1≤Δ) (hΔT : Δ≤T) (hb : |b|≤T) :
    ContDiffOn ℝ n (fun p : Domain => jet χ j l m s T Δ b p.1 p.2.1 p.2.2) region := by
  induction n generalizing j l m with
  | zero =>
    rw [Nat.cast_zero,contDiffOn_zero]
    intro p hp
    exact (hasFDerivAt_jet χ j l m hs hΔ hΔT hb hp).continuousAt.continuousWithinAt
  | succ n ih =>
    rw [show ((n+1 : ℕ) : ℕ∞ω)=(n : ℕ∞ω)+1 by simp,contDiffOn_succ_iff_fderiv_of_isOpen isOpen_region]
    refine ⟨fun p hp => (hasFDerivAt_jet χ j l m hs hΔ hΔT hb hp).differentiableAt.differentiableWithinAt,by simp,?_⟩
    have h₁ := (ContinuousLinearMap.smulRightL ℝ Domain ℂ coord1).contDiff.comp_contDiffOn (ih j (l+1) m)
    have h₂ := (ContinuousLinearMap.smulRightL ℝ Domain ℂ coord2).contDiff.comp_contDiffOn (ih j l (m+1))
    have h₃ := (ContinuousLinearMap.smulRightL ℝ Domain ℂ coord3).contDiff.comp_contDiffOn (ih (j+1) l m)
    exact ((h₁.add h₂).add h₃).congr (fun p hp => (hasFDerivAt_jet χ j l m hs hΔ hΔT hb hp).fderiv)

/-- Joint smoothness follows from actual full Frechet derivatives of the envelope integrals. -/
theorem contDiffOn_jet {q : ℕ} (χ : DirichletCharacter ℂ q) (j l m : ℕ)
    {s T Δ b : ℝ} (hs : s^2=1) (hΔ : 1≤Δ) (hΔT : Δ≤T) (hb : |b|≤T) :
    ContDiffOn ℝ ∞ (fun p : Domain => jet χ j l m s T Δ b p.1 p.2.1 p.2.2) region := by
  rw [contDiffOn_infty]
  exact fun n => contDiffOn_jet_finite χ n j l m hs hΔ hΔT hb

theorem contDiffOn_envelope {q : ℕ} (χ : DirichletCharacter ℂ q)
    {s T Δ b : ℝ} (hs : s^2=1) (hΔ : 1≤Δ) (hΔT : Δ≤T) (hb : |b|≤T) :
    ContDiffOn ℝ ∞ (fun p : Domain => envelope χ s T Δ b p.1 p.2.1 p.2.2) region :=
  contDiffOn_jet χ 0 0 0 hs hΔ hΔT hb

end DirichletWeylBound.ShortPacketJoint
