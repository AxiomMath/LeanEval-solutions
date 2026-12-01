module
public import LeanEval.DirichletWeyl.WeylBoundDraft.PositiveWeightedL2Core
public import Mathlib.Topology.ContinuousMap.Weierstrass

set_option maxSynthPendingDepth 3

@[expose] public noncomputable section
namespace DirichletWeylBound.KLLaplaceCoordinates
open Complex Set PositiveWeightedL2Core

@[expose] def coordinate (x : ℝ) : ℝ := Real.exp (-x)
@[expose] def weight (x : ℝ) : ℝ := Real.exp (-x)-Real.exp (-2*x)

lemma weight_pos {x : ℝ} (hx : 0<x) : 0<weight x := by
  unfold weight
  exact sub_pos.mpr (Real.exp_lt_exp.mpr (by linarith))

lemma continuous_weight : Continuous weight := by unfold weight;fun_prop
lemma coordinate_mem (x : Positive) : coordinate x∈Ioo (0:ℝ) 1 :=
  ⟨Real.exp_pos _,Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr x.property)⟩

/-- The exact positive-axis compactifying coordinate u=exp(-x). -/
@[expose] def unitHomeomorph : Positive ≃ₜ Ioo (0:ℝ) 1 where
  toFun x := ⟨coordinate x,coordinate_mem x⟩
  invFun y := ⟨-Real.log y,neg_pos.mpr (Real.log_neg y.property.1 y.property.2)⟩
  left_inv x := by apply Subtype.ext;simp [coordinate]
  right_inv y := by apply Subtype.ext;simp [coordinate,Real.exp_log y.property.1]
  continuous_toFun := by
    apply Continuous.subtype_mk
    unfold coordinate
    fun_prop
  continuous_invFun := by
    apply Continuous.subtype_mk
    exact (continuous_subtype_val.log (fun y => y.property.1.ne')).neg

@[expose] def quotient (g : core) (u : Ioo (0:ℝ) 1) : ℂ :=
  g.val (unitHomeomorph.symm u)/(weight (unitHomeomorph.symm u):ℂ)

lemma continuous_quotient (g : core) : Continuous (quotient g) := by
  exact ((continuous g).comp unitHomeomorph.symm.continuous).div
    (Complex.continuous_ofReal.comp (continuous_weight.comp (continuous_subtype_val.comp unitHomeomorph.symm.continuous)))
    (fun u => Complex.ofReal_ne_zero.mpr (weight_pos (unitHomeomorph.symm u).property).ne')

lemma compact_quotient (g : core) : HasCompactSupport (quotient g) := by
  have h := (compact g).comp_homeomorph unitHomeomorph.symm
  have he : quotient g = (fun u => g.val (unitHomeomorph.symm u)*(weight (unitHomeomorph.symm u):ℂ)⁻¹) := by
    funext u
    exact div_eq_mul_inv _ _
  rw [he]
  exact h.mul_right

@[expose] def extension (g : core) : ℝ→ℂ := Subtype.val.extend (quotient g) 0
lemma continuous_extension (g : core) : Continuous (extension g) :=
  HasCompactSupport.continuous_extend_zero isOpen_Ioo (continuous_quotient g) (compact_quotient g)

lemma extension_sample (g : core) (x : Positive) :
    extension g (coordinate x)=g.val x/(weight x:ℂ) := by
  have h := Subtype.val_injective.extend_apply (quotient g) (0:ℝ→ℂ) (unitHomeomorph x)
  change extension g (coordinate x)=quotient g (unitHomeomorph x) at h
  rw [h,quotient,unitHomeomorph.symm_apply_apply]

/-- Weighted uniform polynomial approximation of every genuine compact spatial test. -/
theorem approximation (g : core) {ε : ℝ} (hε : 0<ε) : ∃p q : Polynomial ℝ,∀x : Positive,
    ‖(weight x:ℂ)*(((p.eval (coordinate x):ℝ):ℂ)+I*((q.eval (coordinate x):ℝ):ℂ))-g.val x‖<ε*weight x := by
  obtain ⟨p,hp⟩ := exists_polynomial_near_of_continuousOn 0 1
    (fun u => (extension g u).re) ((Complex.continuous_re.comp (continuous_extension g)).continuousOn)
    (ε/2) (half_pos hε)
  obtain ⟨q,hq⟩ := exists_polynomial_near_of_continuousOn 0 1
    (fun u => (extension g u).im) ((Complex.continuous_im.comp (continuous_extension g)).continuousOn)
    (ε/2) (half_pos hε)
  refine ⟨p,q,fun x => ?_⟩
  have hx := coordinate_mem x
  have hpr := hp (coordinate x) ⟨hx.1.le,hx.2.le⟩
  have hqi := hq (coordinate x) ⟨hx.1.le,hx.2.le⟩
  have he : ‖(((p.eval (coordinate x):ℝ):ℂ)+I*((q.eval (coordinate x):ℝ):ℂ))-extension g (coordinate x)‖<ε := by
    apply (Complex.norm_le_abs_re_add_abs_im _).trans_lt
    simp only [sub_re,add_re,mul_re,I_re,I_im,ofReal_re,ofReal_im,zero_mul,one_mul,sub_zero,
      sub_im,add_im,mul_im,mul_zero,zero_add,add_zero]
    linarith
  have hw : (weight x:ℂ)*extension g (coordinate x)=g.val x := by
    rw [extension_sample]
    field_simp [Complex.ofReal_ne_zero.mpr (weight_pos x.property).ne']
  calc
    _ = ‖(weight x:ℂ)*((((p.eval (coordinate x):ℝ):ℂ)+I*((q.eval (coordinate x):ℝ):ℂ))-extension g (coordinate x))‖ := by
      rw [mul_sub,hw]
    _ = weight x*‖(((p.eval (coordinate x):ℝ):ℂ)+I*((q.eval (coordinate x):ℝ):ℂ))-extension g (coordinate x)‖ := by
      rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (weight_pos x.property)]
    _ < _ := by nlinarith [weight_pos x.property]

end DirichletWeylBound.KLLaplaceCoordinates
