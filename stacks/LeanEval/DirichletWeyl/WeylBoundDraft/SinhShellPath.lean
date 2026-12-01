module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AdmissibleShortSinhShellSupport
public import LeanEval.DirichletWeyl.WeylBoundDraft.ProductDerivativeBound

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
open Complex Real Set
open scoped ContDiff
namespace DirichletWeylBound.SinhShellPath
open CoupledPoissonDomination AdmissibleShortSinhShellIdentity AdmissibleShortSinhShellGaussian

/-- Smooth positive completion of the true sinh shell scale, even at radius zero. -/
def scale (p : ℝ×ℝ) : ℝ :=
  positiveClip (1/2) p.2*SinhCompactification.quotient (p.1*positiveClip (1/2) p.2)

lemma scale_pos (p : ℝ×ℝ) : 0<scale p := by
  have hc := positiveClip_lower (by norm_num : (0:ℝ)<1/2) p.2
  have hq := SinhCompactification.quotient_one_le (p.1*positiveClip (1/2) p.2)
  exact mul_pos (by linarith) (by linarith)

lemma contDiff_scale : ContDiff ℝ ∞ scale := by
  have hc := (contDiff_positiveClip (1/2)).comp (contDiff_snd : ContDiff ℝ ∞ (fun p : ℝ×ℝ=>p.2))
  exact hc.mul (SinhCompactification.contDiff_quotient.comp (contDiff_fst.mul hc))

lemma scale_eq {r w : ℝ}(hw : 1/2≤w) : scale (r,w)=SinhCompactification.scaled (r,w) := by
  simp only [scale,positiveClip_eq (by norm_num : (0:ℝ)<1/2) hw,SinhCompactification.scaled]

lemma scale_lower {r w : ℝ}(hw : 1/2≤w) : 1/2≤scale (r,w) := by
  rw [scale_eq hw,SinhCompactification.scaled]
  have hq := SinhCompactification.quotient_one_le (r*w)
  nlinarith

lemma physical_scale {X r w : ℝ}(hr : r≠0)(hw : 1/2≤w) :
    (X*r)*scale (r,w)=X*Real.sinh (r*w) := by
  rw [scale_eq hw,SinhCompactification.scaled_eq hr]
  field_simp

def logScale (p : ℝ×ℝ) : ℝ := Real.log (scale p)

lemma contDiff_logScale : ContDiff ℝ ∞ logScale :=
  contDiff_scale.log (fun p=>(scale_pos p).ne')

def logVelocity (r w : ℝ) : ℝ := fderiv ℝ logScale (r,w) (0,1)

lemma hasDerivAt_logScale (r w : ℝ) :
    HasDerivAt (fun t=>logScale (r,t)) (logVelocity r w) w := by
  exact (contDiff_logScale.differentiable (by simp) (r,w)).hasFDerivAt.comp_hasDerivAt w
    ((hasDerivAt_const w r).prodMk (hasDerivAt_id w))

lemma hasDerivAt_logPhysical {L : ℝ}(hL : 0<L)(r w : ℝ) :
    HasDerivAt (fun t=>Real.log (L*scale (r,t))) (logVelocity r w) w := by
  have h := (hasDerivAt_logScale r w).const_add (Real.log L)
  have e : (fun t=>Real.log (L*scale (r,t))) = fun t => Real.log L + logScale (r,t) := by
    funext t
    exact Real.log_mul hL.ne' (scale_pos (r,t)).ne'
  rw [e]
  exact h

/-- The true logarithmic scale derivative is uniform through r=0 on the fixed shell chart. -/
lemma exists_logVelocity_bound : ∃D : ℝ,1≤D ∧ ∀r∈Icc (0:ℝ) (1/2),∀w∈Icc (1/2:ℝ) 2,
    |logVelocity r w|≤D := by
  obtain ⟨D,hD,hb⟩ := CompactJetBounds.exists_jet_bound contDiff_logScale
    (isCompact_Icc.prod isCompact_Icc : IsCompact (Icc (0:ℝ) (1/2) ×ˢ Icc (1/2:ℝ) 2)) 1
  refine ⟨D,hD,?_⟩
  intro r hr w hw
  have h := hb 1 le_rfl (r,w) ⟨hr,hw⟩
  rw [norm_iteratedFDeriv_one] at h
  have hh := (fderiv ℝ logScale (r,w)).le_opNorm (0,1)
  simpa only [logVelocity,Real.norm_eq_abs,Prod.norm_def,norm_zero,norm_one,max_eq_right zero_le_one,mul_one] using hh.trans (by simpa using h)

def velocity (V : ℝ) : Param := point 0 1 (fun _=>0) V

lemma point_affine (r V w : ℝ)(a : Fin 3→ℝ) :
    point r w a (V*w)=w • velocity V+point r 0 a 0 := by
  ext i
  fin_cases i <;> simp [point,velocity,mul_comm]

lemma hasDerivAt_point (r V w : ℝ)(a : Fin 3→ℝ) :
    HasDerivAt (fun t=>point r t a (V*t)) (velocity V) w := by
  have h := ((hasDerivAt_id w).smul_const (velocity V)).add_const (point r 0 a 0)
  simpa only [point_affine,one_smul,id_eq] using h

lemma norm_velocity {V : ℝ}(hV : 0≤V) : ‖velocity V‖≤1+V := by
  have hs : ‖velocity V‖^2=1+V^2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    simp [velocity,point,Fin.sum_univ_succ]
  nlinarith [norm_nonneg (velocity V)]

end DirichletWeylBound.SinhShellPath
