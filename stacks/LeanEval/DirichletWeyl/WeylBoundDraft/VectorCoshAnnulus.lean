module

public import LeanEval.DirichletWeyl.WeylBoundDraft.VectorCoshLogMellin
public import LeanEval.DirichletWeyl.WeylBoundDraft.CoshMellinSmoothCutoff

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
open Complex Real Set MeasureTheory
namespace DirichletWeylBound.VectorCoshAnnulus
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [CompleteSpace E] [IsScalarTower ℝ ℂ E]

omit [CompleteSpace E] [IsScalarTower ℝ ℂ E] in
lemma clipped_eq {a : ℝ → E} {c : ℝ} (hc : 0<c)
    (hclip : ∀v∈tsupport a,c≤CoshResidualPhase.shape v) (b y v : ℝ) :
    CoshMellinSmoothCutoff.phase c b y v • a v =
      Complex.exp ((CoshLogMellinPhase.phase (-b) y v:ℂ)*I) • a v := by
  by_cases hv : v∈tsupport a
  · congr 1
    unfold CoshMellinSmoothCutoff.phase CoshLogMellinPhase.phase
    rw [CoupledPoissonDomination.positiveClip_eq hc (hclip v hv)]
    have he : y*Real.log (CoshResidualPhase.shape v)-2*b*v=
        2*(-b)*v+y*Real.log (CoshResidualPhase.shape v) := by ring
    rw [he]
  · simp [image_eq_zero_of_notMem_tsupport hv]

/-- Both components of a genuine compact annulus obey the operator-valued square-root
Mellin bound; the smooth logarithmic clip is removed exactly on actual amplitude support. -/
theorem bound {a : ℝ → E} {c b y r R M V : ℝ}
    (hc : 0<c) (hy : y≠0) (hr : 0<r) (hrR : r<R) (hR1 : R≤1)
    (ha : ContDiff ℝ 1 a) (hac : HasCompactSupport a) (hi : Integrable (deriv a))
    (hclip : ∀v∈tsupport a,c≤CoshResidualPhase.shape v)
    (hs : Function.support a ⊆ Icc (-R) (-r) ∪ Icc r R)
    (hM : 0≤M) (hb : ∀v,‖a v‖≤M) (hV : 0≤V) (hv : (∫v : ℝ,‖deriv a v‖)≤V) :
    ‖∫v : ℝ,CoshMellinSmoothCutoff.phase c b y v • a v‖≤
      16*Real.cosh 1*(M+V)*R/Real.sqrt |y| := by
  let f : ℝ → E := fun v => CoshMellinSmoothCutoff.phase c b y v • a v
  have hfc : Continuous f := (CoshMellinSmoothCutoff.contDiff_phase hc b y).continuous.smul ha.continuous
  have hfs : HasCompactSupport f := hac.smul_left
  have hfi : Integrable f := hfc.integrable_of_hasCompactSupport hfs
  have hzero : ∀v,v∉Icc (-R) (-r) ∪ Icc r R → f v=0 := by
    intro v hv
    have hh : a v=0 := by by_contra hn;exact hv (hs hn)
    simp [f,hh]
  have hdis : Disjoint (Icc (-R) (-r)) (Icc r R) := by
    rw [Set.disjoint_left]
    intro v hn hp
    linarith [hn.2,hp.1]
  have he : (∫v : ℝ,f v)=(∫v in -R..-r,f v)+(∫v in r..R,f v) := by
    rw [←setIntegral_eq_integral_of_forall_compl_eq_zero hzero,
      setIntegral_union hdis measurableSet_Icc (hfi.integrableOn) (hfi.integrableOn),
      integral_Icc_eq_integral_Ioc,integral_Icc_eq_integral_Ioc,
      intervalIntegral.integral_of_le (neg_le_neg hrR.le),intervalIntegral.integral_of_le hrR.le]
  have hne : ∀v∈uIcc (-R) (-r),v≠0 ∧ |v|≤R := by
    intro v hv
    rw [uIcc_of_le (neg_le_neg hrR.le)] at hv
    exact ⟨by linarith [hv.2],by rw [abs_of_nonpos (by linarith [hv.2])];linarith [hv.1]⟩
  have hpos : ∀v∈uIcc r R,v≠0 ∧ |v|≤R := by
    intro v hv
    rw [uIcc_of_le hrR.le] at hv
    exact ⟨by linarith [hv.1],by rw [abs_of_nonneg (by linarith [hv.1])];exact hv.2⟩
  have hn := VectorCoshLogMellin.sqrt_bound (T := -b) hy (hr.trans hrR) hR1
    (neg_lt_neg hrR) hne ha hi hM hb hV hv
  have hp := VectorCoshLogMellin.sqrt_bound (T := -b) hy (hr.trans hrR) hR1 hrR hpos ha hi hM hb hV hv
  have hf : f=fun v => Complex.exp ((CoshLogMellinPhase.phase (-b) y v:ℂ)*I) • a v :=
    funext (clipped_eq hc hclip b y)
  change ‖∫v : ℝ,f v‖≤_
  rw [he]
  apply (norm_add_le _ _).trans
  rw [hf]
  exact (add_le_add hn hp).trans_eq (by ring)

end DirichletWeylBound.VectorCoshAnnulus
