module

public import LeanEval.DirichletWeyl.WeylBoundDraft.BinaryGaussianCompactBounds
public import LeanEval.DirichletWeyl.WeylBoundDraft.BinaryThetaDecay
public import Mathlib.Analysis.Normed.Group.FunctionSeries

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.BinaryThetaSpatial
open Complex UpperHalfPlane Set Filter Topology
open BinaryGaussianCoordinates BinaryPeriodicTheta BinaryGaussianCompactBounds MultidimensionalPoisson
variable (q : ℕ) [NeZero q]

lemma quadratic_I (v : Space) : quadratic UpperHalfPlane.I v=‖v‖^2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [quadratic,Fin.sum_univ_two,Real.norm_eq_abs,sq_abs]

/-- The actual summable Euclidean Gaussian majorant with the original finite residue weights. -/
def majorant (A : (Fin 2→Fin q)→ℂ) (a : ℝ) (n : Fin 2→ℤ) : ℝ :=
  ‖A (residues 2 q n)‖*Real.exp (-(Real.pi*a*‖latticePoint 2 1 n‖^2))

lemma summable_majorant (A : (Fin 2→Fin q)→ℂ) {a : ℝ} (ha : 0<a) :
    Summable (majorant q A a) := by
  have h := (summable_theta q A UpperHalfPlane.I ha).norm
  apply h.congr
  intro n
  simp only [majorant,norm_mul,Complex.norm_exp,mul_re,neg_re,ofReal_re,ofReal_im,
    mul_zero,sub_zero,quadratic_I,neg_mul]

lemma norm_term_le (A : (Fin 2→Fin q)→ℂ) {a c t : ℝ} (ha : 0≤a) (_hc : 0≤c)
    (ht : a≤t) {z : ℍ} (hz : ∀ v : Space,c*‖v‖^2≤quadratic z v) (n : Fin 2→ℤ) :
    ‖A (residues 2 q n)*Complex.exp
      (-((Real.pi*t:ℝ):ℂ)*(quadratic z (latticePoint 2 1 n):ℂ))‖≤majorant q A (a*c) n := by
  rw [norm_mul,Complex.norm_exp]
  simp only [mul_re,neg_re,ofReal_re,ofReal_im,mul_zero,sub_zero,majorant]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  apply Real.exp_le_exp.mpr
  have hQ : 0≤quadratic z (latticePoint 2 1 n) := by rw [←norm_coordinates];positivity
  have h1 := mul_le_mul_of_nonneg_left (hz (latticePoint 2 1 n)) ha
  have h2 := mul_le_mul_of_nonneg_right ht hQ
  nlinarith [Real.pi_pos]

/-- Joint spatial/positive-parameter continuity, first on a genuine compact spatial set. -/
lemma continuousOn_compact (A : (Fin 2→Fin q)→ℂ) {K : Set ℍ} (hK : IsCompact K)
    {a : ℝ} (ha : 0<a) :
    ContinuousOn (fun p : ℍ×ℝ=>theta q A p.1 p.2) (K×ˢIci a) := by
  obtain ⟨c,hc,hbound⟩ := compact_lower hK
  unfold theta
  apply continuousOn_tsum (u:=majorant q A (a*c))
  · intro n
    apply Continuous.continuousOn
    unfold quadratic
    fun_prop (disch := intro z;exact z.1.im_pos.ne')
  · exact summable_majorant q A (mul_pos ha hc)
  · intro n p hp
    exact norm_term_le q A ha.le hc.le hp.2 (hbound p.1 hp.1) n

lemma continuousAt_joint (A : (Fin 2→Fin q)→ℂ) (z : ℍ) {t : ℝ} (ht : 0<t) :
    ContinuousAt (fun p : ℍ×ℝ=>theta q A p.1 p.2) (z,t) := by
  obtain ⟨K,hK,hz⟩ := exists_compact_mem_nhds z
  exact (continuousOn_compact q A hK (by linarith : 0<t/2)).continuousAt
    (by simpa only [nhds_prod_eq] using
      Filter.prod_mem_prod hz (Ici_mem_nhds (by linarith : t/2<t)))

lemma continuous_spatial (A : (Fin 2→Fin q)→ℂ) {t : ℝ} (ht : 0<t) :
    Continuous (fun z : ℍ=>theta q A z t) := by
  apply continuous_iff_continuousAt.mpr
  intro z
  have hg : ContinuousAt (fun w : ℍ=>(w,t)) z := continuousAt_id.prodMk continuousAt_const
  exact ContinuousAt.comp (f:=fun w : ℍ=>(w,t)) (continuousAt_joint q A z ht) hg

end DirichletWeylBound.BinaryThetaSpatial
