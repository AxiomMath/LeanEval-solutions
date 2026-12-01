module

public import LeanEval.DirichletWeyl.WeylBoundDraft.PositiveSmoothL2Density

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.StrictPositiveSmoothL2
open Classical Complex MeasureTheory Set Filter Topology CompactSmoothL2Tests
open scoped ContDiff

/-- Actual smooth compact frequency amplitudes whose closed support lies strictly above zero. -/
def space : Submodule ℂ CompactSmoothL2Tests.space where
  carrier := {g | tsupport g.val⊆Ioi (0:ℝ)}
  zero_mem' := by simp
  add_mem' := fun hg hh=>(tsupport_add _ _).trans (union_subset hg hh)
  smul_mem' := fun c g hg=>(tsupport_smul_subset_right (fun _ : ℝ=>c) g.val).trans hg

/-- Retain the original positive amplitude type, deriving its support property. -/
def positive (g : space) : AllCuspCompactFrequency.positiveSpace :=
  ⟨g.val,by
    intro t ht
    apply image_eq_zero_of_notMem_tsupport
    intro hm
    exact (not_lt_of_ge ht) (g.property hm)⟩

def positiveLinear : space→ₗ[ℂ] AllCuspCompactFrequency.positiveSpace where
  toFun := positive
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The strict compact amplitudes embedded into the same genuine positive-half-line L2 space. -/
def data : space→ₗ[ℂ] PositiveHalfLineL2.space := PositiveSmoothL2Density.data.comp positiveLinear

lemma data_ae (g : space) : ((data g).val : ℝ→ℂ)=ᵐ[volume] g.val.val :=
  CompactSmoothL2Tests.toLp_ae g.val

lemma orthogonal_range : (LinearMap.range data)ᗮ=⊥ := by
  apply bot_unique
  intro F hF
  have hp : ∀ᵐ t ∂volume,t∈Ioi (0:ℝ) → F.val t=0 := by
    apply IsOpen.ae_eq_zero_of_integral_contDiff_smul_eq_zero isOpen_Ioi
      (((Lp.memLp F.val).locallyIntegrable (by norm_num)).locallyIntegrableOn _)
    intro φ hφ hc hs
    let g : space := ⟨ofReal φ hφ hc,by
      change closure {x | (φ x:ℂ)≠0}⊆Ioi (0:ℝ)
      simpa only [tsupport,Function.support,Complex.ofReal_ne_zero] using hs⟩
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

/-- Strict separation from threshold still gives a dense family in the original half-line L2. -/
lemma denseRange_data : DenseRange data := by
  have h : (LinearMap.range data).topologicalClosure=⊤ :=
    Submodule.topologicalClosure_eq_top_iff.mpr orthogonal_range
  change Dense (Set.range data)
  rw [dense_iff_closure_eq]
  have he := congrArg (fun S : Submodule ℂ PositiveHalfLineL2.space=>(S : Set PositiveHalfLineL2.space)) h
  simpa only [Submodule.topologicalClosure_coe,Submodule.top_coe,LinearMap.coe_range] using he

lemma exists_approx (F : PositiveHalfLineL2.space) (n : ℕ) :
    ∃ g : space,dist (data g) F<1/((n:ℝ)+1) :=
  by simpa only [dist_comm] using denseRange_data.exists_dist_lt F (ε:=1/((n:ℝ)+1)) (by positivity)

def approx (F : PositiveHalfLineL2.space) (n : ℕ) : space := (exists_approx F n).choose

lemma approx_dist (F : PositiveHalfLineL2.space) (n : ℕ) :
    dist (data (approx F n)) F<1/((n:ℝ)+1) := (exists_approx F n).choose_spec

lemma tendsto_approx (F : PositiveHalfLineL2.space) :
    Tendsto (fun n=>data (approx F n)) atTop (𝓝 F) := by
  apply tendsto_iff_dist_tendsto_zero.mpr
  exact squeeze_zero (fun n=>dist_nonneg) (fun n=>(approx_dist F n).le)
    tendsto_one_div_add_atTop_nhds_zero_nat

end DirichletWeylBound.StrictPositiveSmoothL2
