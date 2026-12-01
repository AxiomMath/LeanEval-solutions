module

public import LeanEval.DirichletWeyl.WeylBoundDraft.TernaryThetaHalfSourceGradient
public import LeanEval.DirichletWeyl.WeylBoundDraft.TernaryThetaAffineProjectedKernelDifferential
public import LeanEval.DirichletWeyl.WeylBoundDraft.HyperbolicProductBounds
public import LeanEval.DirichletWeyl.WeylBoundDraft.FiniteTilePolynomialGrowth

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.TernaryThetaHalfCoordinateGradient
open UpperHalfPlane Complex Set Filter
open TernaryThetaRectangularDiscriminant TernaryThetaHalfSummandDifferential TernaryThetaHalfZDifferential
open FiniteTileDecayPairing CompactEuclideanGreen CompactQuotientGreen ComplexPlaneLaplacian
open scoped ContDiff Topology
variable (odd : Bool) (M R : ℕ) [NeZero M] [NeZero R] (r : Residues M R)

lemma smooth (τ : ℍ) :
    ContDiffOn ℝ ∞ (coord (fun z => normalized odd M R r z τ)) CompactPoincareSeries.upper :=
  TernaryThetaAffineProjectedKernelDifferential.half_smooth odd M R r τ

lemma D_eq (τ z : ℍ) :
    D (coord (fun w => normalized odd M R r w τ)) 1 z = deriv (fun t => ordinary odd M R r τ (t,z.im)) z.re ∧
    D (coord (fun w => normalized odd M R r w τ)) Complex.I z = deriv (fun t => ordinary odd M R r τ (z.re,t)) z.im := by
  have he : coord (fun w => normalized odd M R r w τ) =ᶠ[nhds (z : ℂ)] planeCoord (ordinary odd M R r τ) := by
    rw [←ordinary_onH]
    filter_upwards [upper_open.mem_nhds z.im_pos] with w hw
    exact coord_onH_eq hw
  have hd : DifferentiableAt ℝ (ordinary odd M R r τ) (z.re,z.im) :=
    differentiableAt_of_upper (contDiffOn_ordinary odd M R r τ) (by simp) z.im_pos
  constructor
  · rw [(MobiusLaplacian.D_eventually he 1).eq_of_nhds,D_planeCoord hd]
    exact (partial_x hd).symm
  · rw [(MobiusLaplacian.D_eventually he Complex.I).eq_of_nhds,D_planeCoord hd]
    exact (partial_y hd).symm

def scaledGradient (τ : ℍ) (v : ℂ) (z : ℍ) : ℂ :=
  (z.im : ℂ) * D (coord (fun w => normalized odd M R r w τ)) v z

lemma continuous_scaledGradient (τ : ℍ) (v : ℂ) :
    Continuous (scaledGradient odd M R r τ v) := by
  have hd : Continuous (fun z : ℍ => D (coord (fun w => normalized odd M R r w τ)) v z) :=
    (smoothOn_D (smooth odd M R r τ) v).continuousOn.comp_continuous continuous_coe (fun z => z.im_pos)
  exact (Complex.continuous_ofReal.comp UpperHalfPlane.continuous_im).mul hd

lemma gradient_growth (τ : ℍ) :
    FiniteTileDecayPairing.PolynomialGrowth (scaledGradient odd M R r τ 1) 6 ∧
    FiniteTileDecayPairing.PolynomialGrowth (scaledGradient odd M R r τ Complex.I) 6 := by
  have h (σ : Matrix.SpecialLinearGroup (Fin 2) ℤ) :=
    TernaryThetaHalfSourceGradient.cusp_first_bound odd M R r σ τ
  constructor
  · intro σ
    obtain ⟨C,hC,hb⟩ := h σ
    refine ⟨C,hC,?_⟩
    intro z hx hy
    rw [scaledGradient,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (σ • z).im_pos,(D_eq odd M R r τ (σ • z)).1]
    exact (hb z hx hy).1
  · intro σ
    obtain ⟨C,hC,hb⟩ := h σ
    refine ⟨C,hC,?_⟩
    intro z hx hy
    rw [scaledGradient,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (σ • z).im_pos,(D_eq odd M R r τ (σ • z)).2]
    exact (hb z hx hy).2

end DirichletWeylBound.TernaryThetaHalfCoordinateGradient
