module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AllCuspWeightedCompactGram

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.AllCuspSchwartzSynthesis
open Classical Complex MeasureTheory Filter Topology CompactSmoothL2Tests AllCuspLogPackets
open AllCuspCompactSynthesis AllCuspWeightedCompactGram AllCuspWeightedMatrix SchwartzCompactCutoff
variable {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)

def tests (g : SingularCusp χ→SchwartzMap ℝ ℂ) (n : ℕ) : SingularCusp χ→space :=
  fun i=>⟨(approx (g i) n).val,((approx (g i) n).val.smooth ⊤),(approx (g i) n).property⟩

def data (g : SingularCusp χ→SchwartzMap ℝ ℂ) : SingularCusp χ→SchwartzWeightedL2.H :=
  fun i=>SchwartzWeightedL2.value (g i)

def compactData (g : SingularCusp χ→SchwartzMap ℝ ℂ) (n : ℕ) : SingularCusp χ→SchwartzWeightedL2.H :=
  fun i=>weighted (tests χ g n i)

lemma schwartz_tests (g : SingularCusp χ→SchwartzMap ℝ ℂ) (n : ℕ) (i : SingularCusp χ) :
    schwartz (tests χ g n i)=(approx (g i) n).val := by ext t; rfl

lemma tendsto_compactData (g : SingularCusp χ→SchwartzMap ℝ ℂ) :
    Tendsto (compactData χ g) atTop (𝓝 (data χ g)) := by
  apply tendsto_pi_nhds.mpr
  intro i
  simpa only [compactData,weighted,schwartz_tests,data] using SchwartzWeightedL2.tendsto_approx (g i)

/-- Literal compact Poincare approximants in the original quotient Hilbert space. -/
def approximant (g : SingularCusp χ→SchwartzMap ℝ ℂ) (n : ℕ) : CompactQuotientL2.DomainL2 q :=
  synthesis χ (tests χ g n)

lemma norm_difference (hχ : χ^2≠1) (g : SingularCusp χ→SchwartzMap ℝ ℂ) (m n : ℕ) :
    ‖approximant χ g m-approximant χ g n‖^2=
      ((2*Real.pi)⁻¹ • form χ (compactData χ g m-compactData χ g n)
        (compactData χ g m-compactData χ g n)).re := by
  have he := AllCuspWeightedCompactGram.gram χ hχ (tests χ g m-tests χ g n) (tests χ g m-tests χ g n)
  rw [map_sub] at he
  have hj : (fun i=>weighted ((tests χ g m-tests χ g n) i))=compactData χ g m-compactData χ g n := by
    funext i
    exact weightedLinear.map_sub (tests χ g m i) (tests χ g n i)
  rw [hj] at he
  exact (norm_sq_eq_re_inner (𝕜:=ℂ) _).trans (congrArg Complex.re he)

/-- The actual compact wave sequence is Cauchy by the proved continuous matrix Gram. -/
lemma cauchySeq_approximant (hχ : χ^2≠1) (g : SingularCusp χ→SchwartzMap ℝ ℂ) :
    CauchySeq (approximant χ g) := by
  have hf : Tendsto (fun p : ℕ×ℕ=>compactData χ g p.1) atTop (𝓝 (data χ g)) := by
    rw [←prod_atTop_atTop_eq]
    exact (tendsto_compactData χ g).comp tendsto_fst
  have hg : Tendsto (fun p : ℕ×ℕ=>compactData χ g p.2) atTop (𝓝 (data χ g)) := by
    rw [←prod_atTop_atTop_eq]
    exact (tendsto_compactData χ g).comp tendsto_snd
  have hd := hf.sub hg
  simp only [sub_self] at hd
  have hh := (continuous_form χ).continuousAt.tendsto.comp (hd.prodMk_nhds hd)
  have hr := Complex.continuous_re.continuousAt.tendsto.comp
    (hh.const_smul ((2*Real.pi)⁻¹))
  have hs : Tendsto (fun p : ℕ×ℕ=>‖approximant χ g p.1-approximant χ g p.2‖^2) atTop (𝓝 (0:ℝ)) := by
    simpa only [Function.comp_def,form_zero_zero,smul_zero,zero_re,←norm_difference χ hχ g] using hr
  apply cauchySeq_iff_tendsto_dist_atTop_0.mpr
  simpa only [Real.sqrt_sq_eq_abs,abs_norm,Real.sqrt_zero,dist_eq_norm] using hs.sqrt

/-- The genuine Schwartz wave is the limit of its actual compact Poincare approximants. -/
def wave (g : SingularCusp χ→SchwartzMap ℝ ℂ) : CompactQuotientL2.DomainL2 q :=
  limUnder atTop (approximant χ g)

lemma tendsto_wave (hχ : χ^2≠1) (g : SingularCusp χ→SchwartzMap ℝ ℂ) :
    Tendsto (approximant χ g) atTop (𝓝 (wave χ g)) :=
  (cauchySeq_approximant χ hχ g).tendsto_limUnder

/-- Exact original Schwartz synthesis Gram, obtained by limits of proved compact identities. -/
lemma wave_gram (hχ : χ^2≠1) (g h : SingularCusp χ→SchwartzMap ℝ ℂ) :
    inner ℂ (wave χ g) (wave χ h)=(2*Real.pi)⁻¹ • form χ (data χ g) (data χ h) := by
  have hl := (tendsto_wave χ hχ g).inner (𝕜:=ℂ) (tendsto_wave χ hχ h)
  have hr := ((continuous_form χ).continuousAt.tendsto.comp
    ((tendsto_compactData χ g).prodMk_nhds (tendsto_compactData χ h))).const_smul ((2*Real.pi)⁻¹)
  have he (n : ℕ) : inner ℂ (approximant χ g n) (approximant χ h n)=
      (2*Real.pi)⁻¹ • form χ (compactData χ g n) (compactData χ h n) :=
    AllCuspWeightedCompactGram.gram χ hχ (tests χ g n) (tests χ h n)
  exact tendsto_nhds_unique (hl.congr' (Filter.Eventually.of_forall he)) hr

end DirichletWeylBound.AllCuspSchwartzSynthesis
