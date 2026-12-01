module
public import LeanEval.DirichletWeyl.WeylBoundDraft.TernaryThetaCoordinates
public import LeanEval.DirichletWeyl.WeylBoundDraft.TernaryThetaInvariant

set_option maxSynthPendingDepth 3

@[expose] public section
noncomputable section
namespace DirichletWeylBound.TernaryThetaCuspCoercivity
open Matrix UpperHalfPlane TernaryTraceZero TernaryThetaMajorant TernaryThetaCoordinates
open TernaryThetaInvariant TernaryThetaCoercivity Set
open scoped MatrixGroups

/-- A compact height-one horizontal slice, used only for its genuine positive coercivity. -/
def unitPoint (x : ℝ) : ℍ := ⟨⟨x,1⟩,zero_lt_one⟩

lemma continuous_unitPoint : Continuous unitPoint := by
  have he : unitPoint=(fun x => logPoint (x,0)) := by
    funext x
    apply UpperHalfPlane.ext
    simp [unitPoint,logPoint]
  rw [he]
  exact continuous_logPoint.comp (continuous_id.prodMk continuous_const)

lemma height_comparison (z : ℍ) (hy : 1≤z.im) (w : Fin 3→ℝ) :
    majorant (unitPoint z.re) w≤z.im^2*majorant z w := by
  have hy2 : 1≤z.im^2 := one_le_pow₀ hy
  rw [majorant_coordinates,majorant_coordinates]
  change (w 0-z.re*w 2)^2+(w 1+2*z.re*w 0-z.re^2*w 2)^2/(2*1^2)+1^2*w 2^2/2≤_
  have h0 := mul_le_mul_of_nonneg_right hy2 (sq_nonneg (w 0-z.re*w 2))
  have h2 := mul_le_mul_of_nonneg_right (one_le_pow₀ hy2 (n:=2)) (sq_nonneg (w 2))
  have he : z.im^2*((w 0-z.re*w 2)^2+
      (w 1+2*z.re*w 0-z.re^2*w 2)^2/(2*z.im^2)+z.im^2*w 2^2/2)=
      z.im^2*(w 0-z.re*w 2)^2+(w 1+2*z.re*w 0-z.re^2*w 2)^2/2+z.im^4*w 2^2/2 := by
    field_simp [z.im_ne_zero]
  rw [he]
  nlinarith

lemma translate_height_comparison (σ : SL(2,ℤ)) (z : ℍ) (hy : 1≤z.im) (w : Fin 3→ℝ) :
    majorant (σ • unitPoint z.re) w≤z.im^2*majorant (σ • z) w := by
  let g := realMatrix σ
  have h (u : ℍ) : majorant (σ • u) w=majorant u (conjugate g⁻¹ w) := by
    have he : conjugate g (conjugate g⁻¹ w)=w := by rw [←conjugate_mul,mul_inv_cancel,conjugate_one]
    rw [←realMatrix_smul]
    simpa only [he] using TernaryThetaMajorant.invariant g u (conjugate g⁻¹ w)
  rw [h,h]
  exact height_comparison z hy _

/-- Every actual integral cusp tile has an explicit polynomial loss y² in coercivity. -/
lemma tile_lower (σ : SL(2,ℤ)) :
    ∃c : ℝ,0<c ∧ ∀z : ℍ,|z.re|≤1/2 → 1≤z.im → ∀w : Fin 3→ℝ,
      c*‖w‖^2≤z.im^2*majorant (σ • z) w := by
  let K := (fun x : ℝ => σ • unitPoint x) '' Icc (-1/2:ℝ) (1/2)
  have hc : Continuous (fun x : ℝ => σ • unitPoint x) := by
    simp_rw [←realMatrix_smul]
    exact (continuous_const_smul (realMatrix σ)).comp continuous_unitPoint
  have hK : IsCompact K := isCompact_Icc.image hc
  obtain ⟨c,hc,h⟩ := compact_lower hK
  refine ⟨c,hc,?_⟩
  intro z hx hy w
  exact (h (σ • unitPoint z.re) ⟨z.re,by have hh := abs_le.mp hx; constructor <;> linarith [hh.1,hh.2],rfl⟩ w).trans
    (translate_height_comparison σ z hy w)

end DirichletWeylBound.TernaryThetaCuspCoercivity
