module
public import LeanEval.DirichletWeyl.WeylBoundDraft.TernaryTraceZero
public import Mathlib.Analysis.Complex.UpperHalfPlane.FixedPoints

set_option maxSynthPendingDepth 3

@[expose] public section
noncomputable section
namespace DirichletWeylBound.TernaryThetaMajorant
open Matrix UpperHalfPlane TernaryTraceZero
open scoped MatrixGroups

/-- One half of the squared Frobenius norm of the actual tracezero matrix. -/
def base (v : Fin 3→ℝ) : ℝ := v 0^2+(v 1^2+v 2^2)/2

lemma base_frobenius (v : Fin 3→ℝ) : base v=(∑i : Fin 2,∑j : Fin 2,(matrix v i j)^2)/2 := by
  simp [base,matrix,Fin.sum_univ_two]
  ring

lemma base_nonneg (v : Fin 3→ℝ) : 0≤base v := by unfold base; positivity

lemma base_zero_iff (v : Fin 3→ℝ) : base v=0 ↔ v=0 := by
  constructor
  · intro h
    have h0 : v 0=0 := by unfold base at h; nlinarith [sq_nonneg (v 1),sq_nonneg (v 2),sq_nonneg (v 0)]
    have h1 : v 1=0 := by unfold base at h; nlinarith [sq_nonneg (v 1),sq_nonneg (v 2),sq_nonneg (v 0)]
    have h2 : v 2=0 := by unfold base at h; nlinarith [sq_nonneg (v 1),sq_nonneg (v 2),sq_nonneg (v 0)]
    funext i
    fin_cases i <;> assumption
  · rintro rfl
    norm_num [base]

lemma abs_quadratic_le (v : Fin 3→ℝ) : |quadratic v|≤base v := by
  apply abs_le.mpr
  unfold base quadratic
  constructor <;> nlinarith [sq_nonneg (v 0),sq_nonneg (v 1+v 2),sq_nonneg (v 1-v 2)]

lemma stabilizer_entries (g : SL(2,ℝ)) (hg : g • UpperHalfPlane.I=UpperHalfPlane.I) :
    g 0 0=g 1 1 ∧ g 0 1= -g 1 0 := by
  have h := (UpperHalfPlane.gl_smul_I_eq_I_iff_of_pos
    (g:=Matrix.SpecialLinearGroup.mapGL ℝ g) (by simp)).mp hg
  simpa [Matrix.SpecialLinearGroup.mapGL_coe_matrix] using h

/-- Orthogonal stabilizer invariance of the genuine Frobenius majorant. -/
lemma base_stabilizer (g : SL(2,ℝ)) (hg : g • UpperHalfPlane.I=UpperHalfPlane.I) (v : Fin 3→ℝ) :
    base (conjugate g v)=base v := by
  obtain ⟨ha,hb⟩ := stabilizer_entries g hg
  have hd : g 1 1^2+g 1 0^2=1 := by
    have h := g.property
    rw [Matrix.det_fin_two,ha,hb] at h
    nlinarith
  calc
    _ = (g 1 1^2+g 1 0^2)^2*base v := by
      simp [base,conjugate,ha,hb]
      ring
    _ = base v := by rw [hd];ring

/-- Actual positive majorant at z, using the canonical SL2(R) matrix sending i to z. -/
def majorant (z : ℍ) (v : Fin 3→ℝ) : ℝ := base (conjugate z.toSL2R⁻¹ v)

lemma nonneg (z : ℍ) (v : Fin 3→ℝ) : 0≤majorant z v := base_nonneg _

lemma conjugate_zero (g : SL(2,ℝ)) : conjugate g (0 : Fin 3→ℝ)=0 := by
  funext i
  fin_cases i <;> simp [conjugate]

lemma zero_iff (z : ℍ) (v : Fin 3→ℝ) : majorant z v=0 ↔ v=0 := by
  rw [majorant,base_zero_iff]
  constructor
  · intro h
    have hh := congrArg (conjugate z.toSL2R) h
    simpa only [←conjugate_mul,mul_inv_cancel,conjugate_one,conjugate_zero] using hh
  · rintro rfl
    exact conjugate_zero _

lemma positive (z : ℍ) {v : Fin 3→ℝ} (hv : v≠0) : 0<majorant z v :=
  lt_of_le_of_ne (nonneg z v) (fun h => hv ((zero_iff z v).mp h.symm))

lemma controls_quadratic (z : ℍ) (v : Fin 3→ℝ) : |quadratic v|≤majorant z v := by
  have h := abs_quadratic_le (conjugate z.toSL2R⁻¹ v)
  rwa [quadratic_conjugate] at h

/-- Simultaneous actual SL2(R) invariance, proved through the orthogonal stabilizer of i. -/
lemma invariant (g : SL(2,ℝ)) (z : ℍ) (v : Fin 3→ℝ) :
    majorant (g • z) (conjugate g v)=majorant z v := by
  let k : SL(2,ℝ) := (g • z).toSL2R⁻¹*g*z.toSL2R
  have hk : k • UpperHalfPlane.I=UpperHalfPlane.I := by
    dsimp [k]
    rw [mul_smul,mul_smul,toSL2R_smul_I]
    exact inv_smul_eq_iff.mpr (toSL2R_smul_I (g • z)).symm
  have h := base_stabilizer k hk (conjugate z.toSL2R⁻¹ v)
  simpa only [majorant,k,←conjugate_mul,mul_assoc,mul_inv_cancel,mul_one] using h

end DirichletWeylBound.TernaryThetaMajorant
