module
public import LeanEval.DirichletWeyl.WeylBoundDraft.TernaryThetaCosetZRegularity
public import LeanEval.DirichletWeyl.WeylBoundDraft.PlaneJetSeries
import all LeanEval.DirichletWeyl.WeylBoundDraft.PlaneJetSeries

set_option maxSynthPendingDepth 3

@[expose] public section
noncomputable section
namespace DirichletWeylBound.TernaryThetaCosetTauRegularity
open UpperHalfPlane Complex Set
open TernaryThetaPartialDerivatives TernaryThetaCosetKernel TernaryThetaDiscriminant
open TernaryThetaMajorant EisensteinSpatialKernel
open scoped ContDiff

lemma scalar_gradient (z : ℍ) (w : Fin 3 → ℝ) (p : ℝ × ℝ) :
    HasFDerivAt (fun q : ℝ × ℝ => scalarTerm z q.1 q.2 w)
      (gradient (uFactor w * scalarTerm z p.1 p.2 w)
        (vFactor z w * scalarTerm z p.1 p.2 w)) p := by
  have he : (fun q : ℝ × ℝ => scalarTerm z q.1 q.2 w) =
      Complex.exp ∘ gradient (uFactor w) (vFactor z w) := by
    funext q
    simp only [Function.comp_apply,scalarTerm,gradient_apply]
    congr 1
    ring
  rw [he]
  convert! (gradient (uFactor w) (vFactor z w)).hasFDerivAt.cexp using 1
  apply ContinuousLinearMap.ext
  intro q
  simp only [smul_apply,gradient_apply,smul_eq_mul,scalarTerm]
  ring_nf

def jet (N : ℕ) (r : Residues N) (z : ℍ) (w : Fin 3 → ℤ) (j k : ℕ) (p : ℝ × ℝ) : ℂ :=
  vFactor z (point N r w)^k * uFactor (point N r w)^j * scalarTerm z p.1 p.2 (point N r w)

lemma hasMixedDerivatives (N : ℕ) (r : Residues N) (z : ℍ) :
    PlaneJetSeries.HasMixedDerivatives (jet N r z) := by
  intro w j k p _
  have h := (scalar_gradient z (point N r w) p).const_mul
    (vFactor z (point N r w)^k * uFactor (point N r w)^j)
  convert! h using 1
  apply ContinuousLinearMap.ext
  intro q
  simp only [gradient_apply,smul_apply,smul_eq_mul,jet,pow_succ]
  ring

lemma norm_scalarTerm (z : ℍ) (u v : ℝ) (w : Fin 3 → ℝ) :
    ‖scalarTerm z u v w‖ = Real.exp (-(2*Real.pi*v)*majorant z w) := by
  simp [scalarTerm,uFactor,vFactor,Complex.norm_exp]
  ring

lemma bandBounds (N : ℕ) [NeZero N] (r : Residues N) (z : ℍ) :
    PlaneJetSeries.HasSummableBandBounds (jet N r z) := by
  intro j k δ _ hδ
  obtain ⟨c,hc,hcl⟩ := TernaryThetaCoercivity.compact_lower (isCompact_singleton (x:=z))
  obtain ⟨C,hC,hCu⟩ := TernaryThetaCoercivity.compact_upper (isCompact_singleton (x:=z))
  let A := 2*Real.pi*δ*c
  let D := 2*Real.pi*C
  have hA : 0 < A := by dsimp [A]; positivity
  have hD : 0 ≤ D := by dsimp [D]; positivity
  refine ⟨(fun w => D^(k+j) * ((1+‖point N r w‖)^(2*(k+j)) * Real.exp (-A*‖point N r w‖^2))),
    (TernaryThetaCosetZRegularity.summable_point_polynomial N r hA (2*(k+j))).mul_left _,?_⟩
  intro w p hp
  have hu : ‖uFactor (point N r w)‖ ≤ D*‖point N r w‖^2 :=
    (norm_uFactor_le z _).trans (by dsimp [D]; nlinarith [hCu z (mem_singleton z) (point N r w),Real.pi_pos])
  have hv : ‖vFactor z (point N r w)‖ ≤ D*‖point N r w‖^2 := by
    rw [norm_vFactor]
    dsimp [D]
    nlinarith [hCu z (mem_singleton z) (point N r w),Real.pi_pos]
  have hgauss : Real.exp (-(2*Real.pi*p.2)*majorant z (point N r w)) ≤
      Real.exp (-A*‖point N r w‖^2) := by
    apply Real.exp_le_exp.mpr
    have h1 := mul_le_mul_of_nonneg_left (hcl z (mem_singleton z) (point N r w))
      (show 0 ≤ 2*Real.pi*δ by positivity)
    have h2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp.1
      (show 0 ≤ 2*Real.pi by positivity)) (nonneg z (point N r w))
    dsimp [A]
    nlinarith
  rw [jet,norm_mul,norm_mul,norm_pow,norm_pow,norm_scalarTerm]
  calc
    _ ≤ ((D*‖point N r w‖^2)^k*(D*‖point N r w‖^2)^j)*Real.exp (-A*‖point N r w‖^2) :=
      mul_le_mul (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hv k)
        (pow_le_pow_left₀ (norm_nonneg _) hu j) (by positivity) (by positivity))
        hgauss (by positivity) (by positivity)
    _ = D^(k+j)*‖point N r w‖^(2*(k+j))*Real.exp (-A*‖point N r w‖^2) := by
      rw [←pow_add,mul_pow,←pow_mul]
    _ ≤ _ := by
      dsimp only
      rw [mul_assoc]
      gcongr
      linarith [norm_nonneg (point N r w)]

lemma raw_eq_sumJet (N : ℕ) (r : Residues N) (z τ : ℍ) :
    raw N r z τ = PlaneJetSeries.sumJet (jet N r z) 0 0 (τ.re,τ.im) := by
  simp only [raw,PlaneJetSeries.sumJet,jet,pow_zero,one_mul,term]

lemma contDiffOn_sumJet (N : ℕ) [NeZero N] (r : Residues N) (z : ℍ) (j k : ℕ) :
    ContDiffOn ℝ ∞ (PlaneJetSeries.sumJet (jet N r z) j k) PlaneJetSeries.upper :=
  PlaneJetSeries.contDiffOn_sumJet (bandBounds N r z) (hasMixedDerivatives N r z) j k

lemma iteratedDeriv_x (N : ℕ) [NeZero N] (r : Residues N) (z : ℍ) (m j k : ℕ)
    (u v : ℝ) (hv : 0 < v) :
    iteratedDeriv m (fun t => PlaneJetSeries.sumJet (jet N r z) j k (t,v)) u =
      PlaneJetSeries.sumJet (jet N r z) (j+m) k (u,v) :=
  PlaneJetSeries.iteratedDeriv_sumJet_x (bandBounds N r z) (hasMixedDerivatives N r z) m j k u hv

lemma iteratedDeriv_y (N : ℕ) [NeZero N] (r : Residues N) (z : ℍ) (m j k : ℕ)
    (u v : ℝ) (hv : 0 < v) :
    iteratedDeriv m (fun t => PlaneJetSeries.sumJet (jet N r z) j k (u,t)) v =
      PlaneJetSeries.sumJet (jet N r z) j (k+m) (u,v) :=
  PlaneJetSeries.iteratedDeriv_sumJet_y (bandBounds N r z) (hasMixedDerivatives N r z) m j k u hv

end DirichletWeylBound.TernaryThetaCosetTauRegularity
