module

public import LeanEval.DirichletWeyl.WeylBoundDraft.PositiveHalfLineL2
public import LeanEval.DirichletWeyl.WeylBoundDraft.AllCuspCompactFrequency
public import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.PositiveSmoothL2Density
open scoped ContDiff
open Classical Complex MeasureTheory Set Filter Topology CompactSmoothL2Tests AllCuspCompactFrequency

/-- The original compact positive amplitudes embedded in actual half-line L2. -/
def data : positiveSpace→ₗ[ℂ] PositiveHalfLineL2.space where
  toFun g := ⟨toLp g.val,by
    apply (PositiveHalfLineL2.mem_space_iff _).mpr
    filter_upwards [toLp_ae g.val] with t ht
    intro hle
    rw [ht]
    exact g.property t hle⟩
  map_add' g h := by apply Subtype.ext; exact toLp.map_add g.val h.val
  map_smul' c g := by apply Subtype.ext; exact toLp.map_smul c g.val

lemma data_ae (g : positiveSpace) : ((data g).val : ℝ→ℂ)=ᵐ[volume] g.val.val := toLp_ae g.val

lemma orthogonal_range : (LinearMap.range data)ᗮ=⊥ := by
  apply bot_unique
  intro F hF
  have hp : ∀ᵐ t ∂volume,t∈Ioi (0:ℝ) → F.val t=0 := by
    apply IsOpen.ae_eq_zero_of_integral_contDiff_smul_eq_zero isOpen_Ioi
      (((Lp.memLp F.val).locallyIntegrable (by norm_num)).locallyIntegrableOn _)
    intro φ hφ hc hs
    let g : positiveSpace := ⟨ofReal φ hφ hc,by
      intro t ht
      have hz : φ t=0 := by
        by_contra hn
        have hh := hs (subset_tsupport φ hn)
        exact (not_lt_of_ge ht) hh
      change (φ t:ℂ)=0
      rw [hz,ofReal_zero]⟩
    have hi := (Submodule.mem_orthogonal _ _).mp hF (data g) (LinearMap.mem_range_self data g)
    change inner ℂ (toLp (ofReal φ hφ hc)) F.val=0 at hi
    rw [CompactSmoothL2Tests.inner_ofReal F.val φ hφ hc] at hi
    exact hi
  have he : F.val=0 := by
    apply Lp.ext
    filter_upwards [hp,PositiveHalfLineL2.zero_nonpositive F,
      Lp.coeFn_zero (E:=ℂ) (p:=(2:ENNReal)) (μ:=(volume:Measure ℝ))] with t ht hn hz
    apply Eq.trans _ hz.symm
    by_cases h : 0<t
    · exact ht h
    · exact hn (le_of_not_gt h)
  have hzero : F=0 := Subtype.ext he
  exact hzero ▸ Submodule.zero_mem _

lemma denseRange_data : DenseRange data := by
  have h : (LinearMap.range data).topologicalClosure=⊤ :=
    Submodule.topologicalClosure_eq_top_iff.mpr orthogonal_range
  change Dense (Set.range data)
  rw [dense_iff_closure_eq]
  have he := congrArg (fun S : Submodule ℂ PositiveHalfLineL2.space=>(S : Set PositiveHalfLineL2.space)) h
  simpa only [Submodule.topologicalClosure_coe,Submodule.top_coe,LinearMap.coe_range] using he

lemma exists_approx (F : PositiveHalfLineL2.space) (n : ℕ) :
    ∃ g : positiveSpace,dist (data g) F<1/((n:ℝ)+1) :=
  by simpa only [dist_comm] using denseRange_data.exists_dist_lt F (ε:=1/((n:ℝ)+1)) (by positivity)

/-- Actual smooth compact positive amplitudes approximating a given actual half-line L2 class. -/
def approx (F : PositiveHalfLineL2.space) (n : ℕ) : positiveSpace := (exists_approx F n).choose

lemma approx_dist (F : PositiveHalfLineL2.space) (n : ℕ) :
    dist (data (approx F n)) F<1/((n:ℝ)+1) := (exists_approx F n).choose_spec

lemma approx_smooth (F : PositiveHalfLineL2.space) (n : ℕ) :
    ContDiff ℝ ∞ (approx F n).val.val := smooth (approx F n).val

lemma approx_compact (F : PositiveHalfLineL2.space) (n : ℕ) :
    HasCompactSupport (approx F n).val.val := compact (approx F n).val

lemma approx_positive (F : PositiveHalfLineL2.space) (n : ℕ) (t : ℝ) (ht : t≤0) :
    (approx F n).val.val t=0 := (approx F n).property t ht

lemma tendsto_approx (F : PositiveHalfLineL2.space) :
    Tendsto (fun n=>data (approx F n)) atTop (𝓝 F) := by
  apply tendsto_iff_dist_tendsto_zero.mpr
  exact squeeze_zero (fun n=>dist_nonneg) (fun n=>(approx_dist F n).le)
    tendsto_one_div_add_atTop_nhds_zero_nat

end DirichletWeylBound.PositiveSmoothL2Density
