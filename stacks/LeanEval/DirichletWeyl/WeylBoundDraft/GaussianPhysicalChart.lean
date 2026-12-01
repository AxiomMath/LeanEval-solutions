module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AdmissibleShortFullLogGaussianPhysical

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
open Complex Real Set
open scoped ContDiff
namespace DirichletWeylBound.GaussianPhysicalChart
open AdmissibleShortFullLogGaussianPhysical AdmissibleShortFullLogGaussianParameters
abbrev Target := ℝ × AdmissibleShortFullLogGaussianAmplitude.Param

/-- The free logX/logY coordinates are projected away only for bounding chart derivatives. -/
def project (x : Space) : Space := WithLp.toLp 2 ![0,x 1,x 2,x 3,x 4,0,0]
def shift (x : Space) : Space := WithLp.toLp 2 ![x 0,0,0,0,0,x 5,x 6]
def offset (x : Space) : Target := (x 0,parameters 0 (fun _ => 0) 0 (x 5) (x 6))

lemma project_add_shift (x : Space) : project x+shift x=x := by
  ext i
  fin_cases i <;> simp [project,shift]

lemma path_add_shift (x z : Space) : path 1 (z+shift x)=path 1 z+offset x := by
  apply Prod.ext
  · simp [path,shift,offset]
    ring
  · ext i
    fin_cases i <;> simp [path,shift,offset,parameters,stationary]

/-- Genuine higher derivatives of the physical chart are uniformly bounded independently
of all three additive logarithmic-scale coordinates. -/
theorem exists_base_bound {K : Set Space} (hK : IsCompact K) (N : ℕ) :
    ∃D : ℝ,1 ≤ D ∧ ∀n,1 ≤ n → n ≤ N → ∀x,project x∈K →
      ‖iteratedFDeriv ℝ n (path 1) x‖ ≤ D^n :=
  TranslationProjectedJets.exists_positive_bound (contDiff_path 1) hK project shift offset
    project_add_shift path_add_shift N

/-- Fixed unit vector in the true scaled-spectral parameter coordinate. -/
def spectralVector : Target := (0,WithLp.toLp 2 ![0,0,0,0,1,0,0])
def spectralProjection : Target →L[ℝ] ℝ :=
  (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 7 => ℝ) 4).comp (ContinuousLinearMap.snd ℝ ℝ _)
def spectralCorrection : Target →L[ℝ] Target := spectralProjection.smulRight spectralVector

def dilation (Δ : ℝ) : Target →L[ℝ] Target := ContinuousLinearMap.id ℝ Target+(Δ-1) • spectralCorrection

lemma norm_spectralVector : ‖spectralVector‖=1 := by
  simp [spectralVector,Prod.norm_def,EuclideanSpace.norm_eq,Fin.sum_univ_succ]

lemma norm_spectralProjection : ‖spectralProjection‖ ≤ 1 := by
  refine spectralProjection.opNorm_le_bound zero_le_one ?_
  intro x
  change ‖x.2 4‖ ≤ 1*‖x‖
  rw [one_mul]
  have ha : ‖x.2 4‖ ≤ ‖x.2‖ := PiLp.norm_apply_le (p := 2) (β := fun _ : Fin 7 => ℝ) x.2 4
  exact ha.trans (show ‖x.2‖ ≤ ‖x‖ from le_max_right _ _)

lemma norm_dilation {Δ : ℝ} (hΔ : 1 ≤ Δ) : ‖dilation Δ‖ ≤ Δ := by
  have hc : ‖spectralCorrection‖ ≤ 1 := by
    rw [spectralCorrection,ContinuousLinearMap.norm_smulRight_apply,norm_spectralVector,mul_one]
    exact norm_spectralProjection
  calc
    _ ≤ ‖ContinuousLinearMap.id ℝ Target‖+‖(Δ-1) • spectralCorrection‖ := norm_add_le _ _
    _ ≤ 1 + |Δ - 1| * 1 := by
      rw [norm_smul,Real.norm_eq_abs]
      gcongr
      exact ContinuousLinearMap.norm_id_le
    _ = Δ := by rw [abs_of_nonneg (by linarith : 0 ≤ Δ-1)];ring

lemma dilation_path (Δ : ℝ) (x : Space) : dilation Δ (path 1 x)=path Δ x := by
  apply Prod.ext
  · simp [dilation,spectralCorrection,spectralProjection,spectralVector,path]
  · ext i
    fin_cases i <;> simp [dilation,spectralCorrection,spectralProjection,spectralVector,path,parameters,stationary]
    ring

/-- Every order of the actual physical chart costs at most one Delta per derivative. -/
theorem exists_path_bound {K : Set Space} (hK : IsCompact K) (N : ℕ) :
    ∃D : ℝ,1 ≤ D ∧ ∀Δ,1 ≤ Δ → ∀n,1 ≤ n → n ≤ N → ∀x,project x∈K →
      ‖iteratedFDeriv ℝ n (path Δ) x‖ ≤ (D*Δ)^n := by
  obtain ⟨D,hD,hb⟩ := exists_base_bound hK N
  refine ⟨D,hD,?_⟩
  intro Δ hΔ n hn hnN x hx
  have he : path Δ=(dilation Δ) ∘ path 1 := funext (fun x => (dilation_path Δ x).symm)
  rw [he]
  have h := (dilation Δ).norm_iteratedFDeriv_comp_left (x := x) (contDiff_path 1).contDiffAt (by simp : (n:ℕ∞ω) ≤ ∞)
  apply h.trans
  calc
    _ ≤ Δ*D^n := mul_le_mul (norm_dilation hΔ) (hb n hn hnN x hx) (norm_nonneg _) (by linarith)
    _ ≤ Δ^n*D^n := mul_le_mul_of_nonneg_right (by simpa using pow_le_pow_right₀ hΔ hn) (by positivity)
    _ = _ := by rw [mul_pow];ring

end DirichletWeylBound.GaussianPhysicalChart
