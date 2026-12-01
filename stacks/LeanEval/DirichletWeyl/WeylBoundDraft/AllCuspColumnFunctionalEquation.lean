module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AllCuspConnectionNormalization

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.AllCuspColumnFunctionalEquation
open Classical Complex AllCuspLogPackets AllCuspCellCode AllCuspThetaConnection
open AllCuspNormalizedContinuation AllCuspBoundaryMatrix
open scoped ComplexConjugate
variable {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)

def point (t : ℝ) : ℂ := (1/2:ℂ)+I*t

lemma point_re (t : ℝ) : (point t).re=1/2 := by simp [point]
lemma point_neg (t : ℝ) : point (-t)=conj (point t) := by
  simp only [point,map_add,map_div₀,map_one,map_ofNat,map_mul,conj_I,conj_ofReal,ofReal_neg]
  ring
lemma one_sub_point (t : ℝ) : 1-point t=point (-t) := by simp only [point,ofReal_neg];ring
lemma point_ne_half {t : ℝ} (ht : t≠0) : point t≠1/2 := by
  intro he
  have hi := congrArg Complex.im he
  exact ht (by simpa [point] using hi)
lemma point_ne_one (t : ℝ) : point t≠1 := by intro he;have h:=point_re t;rw [he,one_re] at h;norm_num at h

/-- The actual finite theta connection is the literal original patched scattering entry. -/
lemma entry_critical (i j : SingularCusp χ) {t : ℝ} (ht : t≠0) :
    entry χ i j (point t)=patched χ i j (point (-t)) := by
  rw [AllCuspConnectionNormalization.entry_eq χ i j (point t)
      (show cos ((Real.pi:ℂ)*point t)≠0 from ScatteringGammaNormalization.critical_cos_ne_zero ht),
    one_sub_point]
  exact (AllCuspRowFunctionalEquation.critical_eq χ i j (neg_ne_zero.mpr ht)).symm

lemma raw_functional_equation (j : SingularCusp χ) (z : UpperHalfPlane) {t : ℝ} (ht : t≠0) :
    rawColumn χ j z (point (-t))=
      ∑ i : SingularCusp χ,patched χ i j (point (-t))*rawColumn χ i z (point t) := by
  have h := normalized_functional_equation χ j z (point_re t).ge (point_ne_half ht) (point_ne_one t)
  simpa only [one_sub_point,entry_critical χ _ _ ht] using h

lemma factor_conj (j : SingularCusp χ) (s : ℂ) : conj (factor χ j (conj s))=factor χ j s := by
  have hw : conj (width χ j:ℂ)=(width χ j:ℂ) := map_natCast (starRingEnd ℂ) _
  have hq : conj (q:ℂ)=(q:ℂ) := map_natCast (starRingEnd ℂ) _
  have h2 : conj (2:ℂ)=2 := map_ofNat (starRingEnd ℂ) 2
  have ha : (width χ j:ℂ).arg≠Real.pi := by
    rw [show (width χ j:ℂ)=((width χ j:ℝ):ℂ) by simp,
      Complex.arg_ofReal_of_nonneg (show 0≤(width χ j:ℝ) by positivity)]
    exact Real.pi_ne_zero.symm
  unfold factor
  rw [map_mul,map_div₀,map_mul,hw,hq,h2]
  congr 1
  simpa only [hw,map_neg,conj_conj] using (Complex.cpow_conj (width χ j:ℂ) (-(conj s)) ha).symm

lemma column_eq_conj_raw (j : SingularCusp χ) (z : UpperHalfPlane) (s : ℂ) :
    column χ j z s=conj (rawColumn χ j z (conj s)) := by
  unfold column rawColumn AllCuspPrimitiveContinuation.global AllCuspPrimitiveContinuation.corrected
  rw [map_mul,factor_conj]

/-- The literal original-character normalized theta columns obey the original full-cusp scattering
functional equation on the critical line away from zero, with the frozen transpose convention. -/
lemma column_functional_equation (j : SingularCusp χ) (z : UpperHalfPlane) {t : ℝ} (ht : t≠0) :
    column χ j z (point t)=
      ∑ i : SingularCusp χ,AllCuspBoundaryMatrix.matrix χ t i j*column χ i z (point (-t)) := by
  rw [column_eq_conj_raw,←point_neg,raw_functional_equation χ j z ht,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_mul]
  have hm : conj (patched χ i j (point (-t)))=AllCuspBoundaryMatrix.matrix χ t i j := by
    have h := patched_adjoint χ j i t
    change patched χ i j (conj (point t))=conj (patched χ j i (point t)) at h
    rw [point_neg,h,conj_conj]
    rfl
  rw [hm,column_eq_conj_raw,point_neg,conj_conj]

end DirichletWeylBound.AllCuspColumnFunctionalEquation
