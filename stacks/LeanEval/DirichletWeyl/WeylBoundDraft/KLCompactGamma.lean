module
public import LeanEval.DirichletWeyl.WeylBoundDraft.GammaImaginaryNorm

set_option maxSynthPendingDepth 3

@[expose] public section
noncomputable section
namespace DirichletWeylBound.KLCompactGamma
open Complex Set Filter
open scoped Topology

/-- The actual squared Gamma factor, including zero Mellin damping away from its pole. -/
def factor (e y : ℝ) : ℝ := ‖Gamma ((e:ℂ)+I*y)‖^2

lemma continuousAt_factor {p : ℝ×ℝ} (hp : 0<p.2) :
    ContinuousAt (fun p:ℝ×ℝ => factor p.1 p.2) p := by
  have hg : ContinuousAt Gamma ((p.1:ℂ)+I*p.2) := by
    apply Complex.continuousAt_Gamma
    intro n hn
    have h := congrArg Complex.im hn
    simp at h
    linarith
  exact (hg.comp (f := fun q:ℝ×ℝ => (q.1:ℂ)+I*q.2) (by fun_prop)).norm.pow 2

lemma continuousOn_factor {a b : ℝ} (ha : 0<a) :
    ContinuousOn (fun p:ℝ×ℝ => factor p.1 p.2) (Icc 0 1 ×ˢ Icc a b) := by
  intro p hp
  exact (continuousAt_factor (ha.trans_le hp.2.1)).continuousWithinAt

lemma exists_uniform_bound {a b : ℝ} (ha : 0<a) :
    ∃ C : ℝ,0<C ∧ ∀e:ℝ,0≤e→e≤1→∀y:ℝ,a≤y→y≤b→factor e y≤C := by
  obtain ⟨C,hC⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn (continuousOn_factor (b := b) ha)
  refine ⟨max 1 C,lt_of_lt_of_le zero_lt_one (le_max_left _ _),?_⟩
  intro e he he1 y hay hyb
  exact (le_abs_self _).trans ((hC (e,y) ⟨⟨he,he1⟩,⟨hay,hyb⟩⟩).trans (le_max_right _ _))

/-- Uniform convergence in the actual positive spectral interval, including the imaginary-axis limit. -/
theorem tendsto_uniformly {a b : ℝ} (ha : 0<a) :
    TendstoUniformlyOn factor (factor 0) (𝓝[>] (0:ℝ)) (Icc a b) := by
  have hu : UniformContinuousOn (fun p:ℝ×ℝ => factor p.1 p.2) (Icc 0 1 ×ˢ Icc a b) :=
    (isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous (continuousOn_factor ha)
  have ht := hu.tendstoUniformlyOn (F := factor) (show (0:ℝ)∈Icc 0 1 by constructor <;> norm_num)
  have hf : (𝓝[>] (0:ℝ))≤𝓝[Icc 0 1] 0 := by
    rw [nhdsWithin]
    apply le_inf nhdsWithin_le_nhds
    apply le_principal_iff.mpr
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0:ℝ)<1)] with e he
    exact ⟨he.1.le,he.2.le⟩
  intro u hu
  exact (ht u hu).filter_mono hf

lemma factor_zero {y : ℝ} (hy : 0<y) : factor 0 y=Real.pi/(y*Real.sinh (Real.pi*y)) := by
  simpa [factor] using GammaImaginaryNorm.norm_sq_imaginary hy

end DirichletWeylBound.KLCompactGamma
