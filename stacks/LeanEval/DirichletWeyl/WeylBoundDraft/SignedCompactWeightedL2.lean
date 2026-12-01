module
public import LeanEval.DirichletWeyl.WeylBoundDraft.CompactSmoothL2Tests
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff

set_option maxSynthPendingDepth 3

@[expose] public section
noncomputable section
namespace DirichletWeylBound.SignedCompactWeightedL2
open Classical Complex Set MeasureTheory Filter Topology CompactSmoothL2Tests
open scoped ContDiff ComplexConjugate

/-- Genuine compact positive-frequency amplitudes. -/
def positive : Submodule ℂ CompactSmoothL2Tests.space where
  carrier := {g | ∀t : ℝ,t≤0 → g.val t=0}
  zero_mem' := by intro t ht; rfl
  add_mem' := by intro g h hg hh t ht; change g.val t+h.val t=0; rw [hg t ht,hh t ht,zero_add]
  smul_mem' := by intro c g hg t ht; change c*g.val t=0; rw [hg t ht,mul_zero]

/-- Genuine compact negative-frequency amplitudes. -/
def negative : Submodule ℂ CompactSmoothL2Tests.space where
  carrier := {g | ∀t : ℝ,0≤t → g.val t=0}
  zero_mem' := by intro t ht; rfl
  add_mem' := by intro g h hg hh t ht; change g.val t+h.val t=0; rw [hg t ht,hh t ht,zero_add]
  smul_mem' := by intro c g hg t ht; change c*g.val t=0; rw [hg t ht,mul_zero]

abbrev Signed := positive×negative

/-- Add the two literal compact amplitudes. -/
def amplitude : Signed→ₗ[ℂ] CompactSmoothL2Tests.space where
  toFun p := p.1.val+p.2.val
  map_add' p r := by ext t; change (p.1.val.val t+r.1.val.val t)+(p.2.val.val t+r.2.val.val t)=(p.1.val.val t+p.2.val.val t)+(r.1.val.val t+r.2.val.val t); ring
  map_smul' c p := by ext t; change c*p.1.val.val t+c*p.2.val.val t=c*(p.1.val.val t+p.2.val.val t); ring

variable (w : ℝ→ℝ) (hw : Continuous w)

include hw in
lemma memLp (p : Signed) : MemLp (fun t : ℝ=>(w t:ℂ)*(amplitude p).val t) 2 volume :=
  ((Complex.continuous_ofReal.comp hw).mul ((smooth (amplitude p)).continuous)).memLp_of_hasCompactSupport
    (compact (amplitude p)).mul_left

/-- Actual weighted Lebesgue L2 class, without a prior spectral assumption. -/
def value (p : Signed) : CompactSmoothL2Tests.H :=
  (memLp w hw p).toLp (fun t : ℝ=>(w t:ℂ)*(amplitude p).val t)

lemma value_ae (p : Signed) : (value w hw p : ℝ→ℂ)=ᵐ[volume]
    fun t=>(w t:ℂ)*(amplitude p).val t := (memLp w hw p).coeFn_toLp

def data : Signed→ₗ[ℂ] CompactSmoothL2Tests.H where
  toFun := value w hw
  map_add' p r := by
    apply Lp.ext
    filter_upwards [value_ae w hw (p+r),value_ae w hw p,value_ae w hw r,
      Lp.coeFn_add (value w hw p) (value w hw r)] with t hpr hp hr ha
    rw [hpr,ha,Pi.add_apply,hp,hr,amplitude.map_add]
    change (w t:ℂ)*((amplitude p).val t+(amplitude r).val t)=_
    ring
  map_smul' c p := by
    apply Lp.ext
    filter_upwards [value_ae w hw (c•p),value_ae w hw p,Lp.coeFn_smul c (value w hw p)] with t hcp hp hs
    change (value w hw (c•p)) t=(c•value w hw p) t
    rw [hcp,hs,Pi.smul_apply,hp,amplitude.map_smul]
    change (w t:ℂ)*(c*(amplitude p).val t)=c*((w t:ℂ)*(amplitude p).val t)
    ring

lemma inner_data (F : CompactSmoothL2Tests.H) (p : Signed) :
    inner ℂ (data w hw p) F=∫t : ℝ,conj ((amplitude p).val t)*((w t:ℂ)*F t) := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [value_ae w hw p] with t ht
  change (value w hw p) t=(w t:ℂ)*(amplitude p).val t at ht
  change inner ℂ ((value w hw p) t) (F t)=_
  rw [ht,RCLike.inner_apply,map_mul,conj_ofReal]
  ring

lemma positive_test (F : CompactSmoothL2Tests.H) (hF : F∈(LinearMap.range (data w hw))ᗮ)
    (φ : ℝ→ℝ) (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) (hs : tsupport φ⊆Ioi (0:ℝ)) :
    (∫t : ℝ,φ t • ((w t:ℂ)*F t))=0 := by
  let a : positive := ⟨ofReal φ hφ hc,by
    intro t ht
    have hz : φ t=0 := by
      by_contra hn
      exact (not_lt_of_ge ht) (hs (subset_tsupport φ hn))
    change (φ t:ℂ)=0
    rw [hz,ofReal_zero]⟩
  have h := (Submodule.mem_orthogonal _ _).mp hF _ (LinearMap.mem_range_self (data w hw) (a,0))
  rw [inner_data] at h
  simpa only [amplitude,LinearMap.coe_mk,AddHom.coe_mk,a,CompactSmoothL2Tests.ofReal,Submodule.coe_add,Pi.add_apply,
    Submodule.coe_zero,Pi.zero_apply,add_zero,conj_ofReal,Complex.real_smul] using h

lemma negative_test (F : CompactSmoothL2Tests.H) (hF : F∈(LinearMap.range (data w hw))ᗮ)
    (φ : ℝ→ℝ) (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) (hs : tsupport φ⊆Iio (0:ℝ)) :
    (∫t : ℝ,φ t • ((w t:ℂ)*F t))=0 := by
  let a : negative := ⟨ofReal φ hφ hc,by
    intro t ht
    have hz : φ t=0 := by
      by_contra hn
      exact (not_lt_of_ge ht) (hs (subset_tsupport φ hn))
    change (φ t:ℂ)=0
    rw [hz,ofReal_zero]⟩
  have h := (Submodule.mem_orthogonal _ _).mp hF _ (LinearMap.mem_range_self (data w hw) (0,a))
  rw [inner_data] at h
  simpa only [amplitude,LinearMap.coe_mk,AddHom.coe_mk,a,CompactSmoothL2Tests.ofReal,Submodule.coe_add,Pi.add_apply,
    Submodule.coe_zero,Pi.zero_apply,zero_add,conj_ofReal,Complex.real_smul] using h

/-- Both open half-lines separate L2; the remaining threshold point has measure zero. -/
lemma orthogonal_range (hw0 : ∀t,w t≠0) : (LinearMap.range (data w hw))ᗮ=⊥ := by
  apply bot_unique
  intro F hF
  have hl : LocallyIntegrable (fun t : ℝ=>(w t:ℂ)*F t) volume :=
    LocallyIntegrable.continuous_mul (Complex.continuous_ofReal.comp hw)
      ((Lp.memLp F).locallyIntegrable (by norm_num))
  have hp : ∀ᵐ t ∂volume,t∈Ioi (0:ℝ) → (w t:ℂ)*F t=0 :=
    IsOpen.ae_eq_zero_of_integral_contDiff_smul_eq_zero isOpen_Ioi (hl.locallyIntegrableOn _)
      (positive_test w hw F hF)
  have hn : ∀ᵐ t ∂volume,t∈Iio (0:ℝ) → (w t:ℂ)*F t=0 :=
    IsOpen.ae_eq_zero_of_integral_contDiff_smul_eq_zero isOpen_Iio (hl.locallyIntegrableOn _)
      (negative_test w hw F hF)
  have he : F=0 := by
    apply Lp.ext
    filter_upwards [hp,hn,volume.ae_ne (0:ℝ),
      Lp.coeFn_zero (E:=ℂ) (p:=(2:ENNReal)) (μ:=(volume:Measure ℝ))] with t hp hn ht hz
    apply Eq.trans _ hz.symm
    have hwc : (w t:ℂ)≠0 := ofReal_ne_zero.mpr (hw0 t)
    apply (mul_eq_zero.mp ?_).resolve_left hwc
    rcases lt_or_gt_of_ne ht with ht | ht
    · exact hn ht
    · exact hp ht
  exact he ▸ Submodule.zero_mem _

lemma denseRange_data (hw0 : ∀t,w t≠0) : DenseRange (data w hw) := by
  have h : (LinearMap.range (data w hw)).topologicalClosure=⊤ :=
    Submodule.topologicalClosure_eq_top_iff.mpr (orthogonal_range w hw hw0)
  exact Submodule.dense_iff_topologicalClosure_eq_top.mpr h

lemma exists_approx (hw0 : ∀t,w t≠0) (F : CompactSmoothL2Tests.H) (n : ℕ) :
    ∃ p : Signed,dist (data w hw p) F<1/((n:ℝ)+1) := by
  simpa only [dist_comm] using (denseRange_data w hw hw0).exists_dist_lt F
    (ε:=1/((n:ℝ)+1)) (by positivity)

def approx (hw0 : ∀t,w t≠0) (F : CompactSmoothL2Tests.H) (n : ℕ) : Signed :=
  (exists_approx w hw hw0 F n).choose

lemma tendsto_approx (hw0 : ∀t,w t≠0) (F : CompactSmoothL2Tests.H) :
    Tendsto (fun n=>data w hw (approx w hw hw0 F n)) atTop (𝓝 F) := by
  apply tendsto_iff_dist_tendsto_zero.mpr
  exact squeeze_zero (fun n=>dist_nonneg)
    (fun n=>(exists_approx w hw hw0 F n).choose_spec.le)
    tendsto_one_div_add_atTop_nhds_zero_nat

end DirichletWeylBound.SignedCompactWeightedL2
