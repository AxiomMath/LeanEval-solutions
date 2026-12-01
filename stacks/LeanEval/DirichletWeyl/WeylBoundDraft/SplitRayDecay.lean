module

public import LeanEval.DirichletWeyl.WeylBoundDraft.TernaryThetaRamifiedSplitPeriod
public import LeanEval.DirichletWeyl.WeylBoundDraft.MaassMellinProfile
public import Mathlib.Analysis.MellinTransform

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.SplitRayDecay
open UpperHalfPlane Complex MeasureTheory Set Filter Asymptotics
open OriginalSplitCoordinates TernaryThetaRamifiedSplitPeriod
open scoped Topology MatrixGroups

lemma continuous_ray (s : ℝ) : ContinuousOn (ray s) (Ioi 0) := by
  have h : Continuous (fun y : ℝ=>(⟨s*y,y⟩:ℂ)) :=
    (show Continuous (fun y : ℝ=>((s*y:ℝ):ℂ)+(y:ℂ)*Complex.I) by fun_prop).congr
      (fun y=>by apply Complex.ext <;> simp)
  simp only [continuousOn_iff_continuous_domRestrict,continuous_induced_rng]
  apply (h.comp continuous_subtype_val).congr
  intro y
  change (⟨s*y.val,y.val⟩:ℂ)=((UpperHalfPlane.ofComplex (⟨s*y.val,y.val⟩:ℂ):ℍ):ℂ)
  rw [UpperHalfPlane.ofComplex_apply_of_im_pos (z:=(⟨s*y.val,y.val⟩:ℂ)) y.property]

/-- Inversion exchanges the two literal slanted rays, with the exact angular factor. -/
lemma inversion (s : ℝ) {y : ℝ} (hy : 0<y) :
    ModularGroup.S • ray s y=ray (-s) (1/((1+s^2)*y)) := by
  have hs : 0<1+s^2 := by positivity
  have ht : 0<1/((1+s^2)*y) := by positivity
  have hr : ((ray s y:ℍ):ℂ).re=s*y := ray_re s hy
  have hi : ((ray s y:ℍ):ℂ).im=y := ray_im s hy
  rw [UpperHalfPlane.modular_S_smul]
  apply UpperHalfPlane.ext
  apply Complex.ext
  · simp only [Complex.inv_re,Complex.neg_re,Complex.normSq_neg]
    change -(ray s y).re/Complex.normSq ((ray s y:ℍ):ℂ)=(ray (-s) (1/((1+s^2)*y))).re
    rw [ray_re s hy,ray_re (-s) ht]
    simp only [Complex.normSq_apply,hr,hi]
    field_simp
    ring
  · simp only [Complex.inv_im,Complex.neg_im,neg_neg,Complex.normSq_neg]
    change (ray s y).im/Complex.normSq ((ray s y:ℍ):ℂ)=(ray (-s) (1/((1+s^2)*y))).im
    rw [ray_im s hy,ray_im (-s) ht]
    simp only [Complex.normSq_apply,hr,hi]
    field_simp
    ring

lemma cusp_ray_exp (F : ℍ→ℂ) (hd : TernaryThetaDomainPairing.AllCuspDecay F)
    (g : SL(2,ℤ)) (s : ℝ) : ∃b : ℝ,0<b ∧
      (fun y : ℝ=>F (g • ray s y))=O[atTop] (fun y : ℝ=>Real.exp (-b*y)) := by
  obtain ⟨A,_hA,b,hb,Y,h⟩ := hd g
  refine ⟨b,hb,IsBigO.of_bound A ?_⟩
  filter_upwards [eventually_ge_atTop Y,eventually_gt_atTop (0:ℝ)] with y hy hyp
  simpa only [ray_im s hyp,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)] using
    h (ray s y) (by simpa only [ray_im s hyp] using hy)

lemma cusp_ray_rapid (F : ℍ→ℂ) (hd : TernaryThetaDomainPairing.AllCuspDecay F)
    (g : SL(2,ℤ)) (s r : ℝ) :
    (fun y : ℝ=>F (g • ray s y))=O[atTop] (fun y : ℝ=>y^r) := by
  obtain ⟨b,hb,h⟩ := cusp_ray_exp F hd g s
  exact MaassMellinProfile.rapid_of_exp hb h r

lemma ray_top (F : ℍ→ℂ) (hd : TernaryThetaDomainPairing.AllCuspDecay F) (s r : ℝ) :
    (fun y : ℝ=>F (ray s y))=O[atTop] (fun y : ℝ=>y^r) := by
  simpa only [one_smul] using cusp_ray_rapid F hd 1 s r

/-- Actual cusp-S decay supplies integrability at the lower end of every slanted ray. -/
lemma ray_zero (F : ℍ→ℂ) (hd : TernaryThetaDomainPairing.AllCuspDecay F) (s : ℝ) :
    (fun y : ℝ=>F (ray s y))=O[𝓝[>] (0:ℝ)] (fun y : ℝ=>y) := by
  have hs : 0<1+s^2 := by positivity
  have ht : Tendsto (fun y : ℝ=>1/((1+s^2)*y)) (𝓝[>] 0) atTop := by
    have h := tendsto_inv_nhdsGT_zero.atTop_div_const hs
    simpa only [one_div,mul_inv,div_eq_mul_inv,mul_comm,one_mul] using h
  obtain ⟨C,hC,hb⟩ := (cusp_ray_rapid F hd ModularGroup.S (-s) (-1)).exists_pos
  apply IsBigO.of_bound (C*(1+s^2))
  filter_upwards [ht.eventually hb.bound,self_mem_nhdsWithin] with y hy hyp
  have hyp' : 0<y := hyp
  have he : ModularGroup.S • ray (-s) (1/((1+s^2)*y))=ray s y := by
    rw [inversion (-s) (by positivity),neg_neg,neg_sq]
    congr 1
    field_simp
  rw [he] at hy
  have hp : 0<1/((1+s^2)*y) := by positivity
  rw [Real.norm_eq_abs,Real.rpow_neg_one,abs_of_pos (inv_pos.mpr hp)] at hy
  rw [Real.norm_eq_abs,abs_of_pos hyp']
  convert hy using 1
  field_simp

/-- Every actual slanted source period converges absolutely at both cusps. -/
lemma integrable_ray (F : ℍ→ℂ) (hF : Continuous F)
    (hd : TernaryThetaDomainPairing.AllCuspDecay F) (s : ℝ) :
    IntegrableOn (fun y : ℝ=>(y:ℂ)⁻¹*F (ray s y)) (Ioi 0) := by
  have ht := ray_top F hd s (-1)
  have hb := ray_zero F hd s
  have hb' : (fun y : ℝ=>F (ray s y))=O[𝓝[>] (0:ℝ)] (fun y : ℝ=>y^(-(-1:ℝ))) := by
    simpa using hb
  have hm := mellinConvergent_of_isBigO_rpow
    ((hF.comp_continuousOn (continuous_ray s)).locallyIntegrableOn measurableSet_Ioi)
    ht (by norm_num : (0:ℂ).re<1) hb' (by norm_num : (-1:ℝ)<(0:ℂ).re)
  simpa only [MellinConvergent,zero_sub,Complex.cpow_neg_one,smul_eq_mul,Function.comp_apply] using hm

end DirichletWeylBound.SplitRayDecay
