module

public import LeanEval.DirichletWeyl.WeylBoundDraft.CompactReflectedLaplace
public import LeanEval.DirichletWeyl.WeylBoundDraft.UniformCompactFourier

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.CompactLaplaceDecay
open Complex MeasureTheory Set CompactRealLaplace CompactReflectedLaplace ReflectedFourierPair
open scoped ContDiff FourierTransform ComplexConjugate

lemma contDiff_joint_tilt {g : ℝ → ℂ} (hg : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ (fun p : ℝ × ℝ=>tilt g p.2 p.1) := by
  unfold tilt
  exact (Complex.ofRealCLM.contDiff.comp (Real.contDiff_exp.comp (contDiff_snd.neg.mul contDiff_fst))).mul
    (hg.comp contDiff_fst)

/-- Rapid decay of the genuine compact Laplace integral, uniform on every bounded real strip. -/
lemma uniform_decay {g : ℝ → ℂ} (hg : ContDiff ℝ ∞ g) (hgc : HasCompactSupport g)
    (u v : ℝ) (N : ℕ) : ∃ C : ℝ, 0<C ∧ ∀ σ ∈ Icc u v, ∀ t : ℝ,
      (1+|t|)^N*‖transform g ((σ:ℂ)+I*(t:ℂ))‖≤C := by
  obtain ⟨D,hD,hd⟩ := UniformCompactFourier.uniform_fourier_decay (contDiff_joint_tilt hg)
    hgc.isCompact isCompact_Icc (fun α x hx=>by
      have hz : g x=0 := image_eq_zero_of_notMem_tsupport hx
      simp [tilt,hz]) N
  refine ⟨(1+2*Real.pi)^N*D,by positivity,?_⟩
  intro σ hσ t
  have he : ((σ:ℂ)+I*(t:ℂ))=((σ:ℂ)+I*((2*Real.pi*(t/(2*Real.pi)):ℝ):ℂ)) := by
    congr 2
    field_simp
  rw [he,transform_fourier]
  have hb := hd σ hσ (t/(2*Real.pi))
  have ha : |t|=(2*Real.pi)*|t/(2*Real.pi)| := by
    rw [abs_div,abs_of_pos (by positivity : (0:ℝ)<2*Real.pi)]
    field_simp
  have hp : 1+|t|≤(1+2*Real.pi)*(1+|t/(2*Real.pi)|) := by
    rw [ha]
    nlinarith [abs_nonneg (t/(2*Real.pi)),Real.pi_pos]
  calc
    _ ≤ ((1+2*Real.pi)*(1+|t/(2*Real.pi)|))^N*‖𝓕 (tilt g σ) (t/(2*Real.pi))‖ := by gcongr
    _ = (1+2*Real.pi)^N*((1+|t/(2*Real.pi)|)^N*‖𝓕 (tilt g σ) (t/(2*Real.pi))‖) := by rw [mul_pow,mul_assoc]
    _ ≤ _ := mul_le_mul_of_nonneg_left (by simpa only [Real.norm_eq_abs] using hb) (by positivity)

lemma uniform_majorant {g : ℝ → ℂ} (hg : ContDiff ℝ ∞ g) (hgc : HasCompactSupport g)
    (u v : ℝ) (N : ℕ) : ∃ C : ℝ, 0<C ∧ ∀ σ ∈ Icc u v, ∀ t : ℝ,
      ‖transform g ((σ:ℂ)+I*(t:ℂ))‖≤C/(1+|t|)^N := by
  obtain ⟨C,hC,hb⟩ := uniform_decay hg hgc u v N
  refine ⟨C,hC,fun σ hσ t=>?_⟩
  apply (le_div_iff₀ (by positivity : (0:ℝ)<(1+|t|)^N)).mpr
  simpa only [mul_comm] using hb σ hσ t

/-- The actual reflected pair has rapid decay with both exponent signs preserved. -/
lemma uniform_pair_decay {g h : ℝ → ℂ} (hg : ContDiff ℝ ∞ g) (hgc : HasCompactSupport g)
    (hh : ContDiff ℝ ∞ h) (hhc : HasCompactSupport h) (u v : ℝ) (N : ℕ) :
    ∃ C : ℝ, 0<C ∧ ∀ σ ∈ Icc u v, ∀ t : ℝ,
      (1+|t|)^N*‖pair g h ((σ:ℂ)+I*(t:ℂ))‖≤C := by
  have hconj : ContDiff ℝ ∞ (fun x=>conj (g x)) := Complex.conjCLE.toContinuousLinearEquiv.contDiff.comp hg
  have hcc : HasCompactSupport (fun x=>conj (g x)) := hgc.comp_left (map_zero _)
  obtain ⟨C,hC,hb⟩ := uniform_decay hh hhc (u-1/2) (v-1/2) N
  obtain ⟨D,hD,hd⟩ := uniform_decay hconj hcc (u-1/2) (v-1/2) 0
  refine ⟨C*D,mul_pos hC hD,?_⟩
  intro σ hσ t
  have hσ' : σ-1/2 ∈ Icc (u-1/2) (v-1/2) := ⟨by linarith [hσ.1],by linarith [hσ.2]⟩
  have he : ((σ:ℂ)+I*(t:ℂ))-1/2=((σ-1/2:ℝ):ℂ)+I*(t:ℂ) := by push_cast; ring
  rw [pair,he,norm_mul,←mul_assoc]
  exact mul_le_mul (hb _ hσ' t) (by simpa using hd _ hσ' t) (norm_nonneg _) hC.le

end DirichletWeylBound.CompactLaplaceDecay
