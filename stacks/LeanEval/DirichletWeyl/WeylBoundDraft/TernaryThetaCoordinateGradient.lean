module

public import LeanEval.DirichletWeyl.WeylBoundDraft.TernaryThetaCosetGradient
public import LeanEval.DirichletWeyl.WeylBoundDraft.TernaryThetaCuspLaplacian
public import LeanEval.DirichletWeyl.WeylBoundDraft.FiniteTileDecayPairing

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.TernaryThetaCoordinateGradient
open UpperHalfPlane Complex Set Filter
open TernaryThetaCosetKernel TernaryThetaDiscriminant TernaryThetaCosetZDifferential
open CompactEuclideanGreen CompactQuotientGreen ComplexPlaneLaplacian
open scoped ContDiff Topology

lemma smooth (N : ℕ) [NeZero N] (r : Residues N) (τ : ℍ) :
    ContDiffOn ℝ ∞ (coord (fun z => normalized N r z τ)) CompactPoincareSeries.upper := by
  rw [←ordinary_onH]
  have h : ContDiffOn ℝ ∞ (planeCoord (ordinary N r τ)) CompactPoincareSeries.upper :=
    (contDiffOn_ordinary N r τ).comp Complex.equivRealProdCLM.contDiff.contDiffOn (fun _ hz => hz)
  exact h.congr (fun _ hz => coord_onH_eq hz)

lemma D_eq (N : ℕ) [NeZero N] (r : Residues N) (τ z : ℍ) :
    D (coord (fun w => normalized N r w τ)) 1 z = deriv (fun t => ordinary N r τ (t,z.im)) z.re ∧
    D (coord (fun w => normalized N r w τ)) Complex.I z = deriv (fun t => ordinary N r τ (z.re,t)) z.im := by
  have he : coord (fun w => normalized N r w τ) =ᶠ[nhds (z : ℂ)] planeCoord (ordinary N r τ) := by
    rw [←ordinary_onH]
    filter_upwards [upper_open.mem_nhds z.im_pos] with w hw
    exact coord_onH_eq hw
  have hd : DifferentiableAt ℝ (ordinary N r τ) (z.re,z.im) :=
    differentiableAt_of_upper (contDiffOn_ordinary N r τ) (by simp) z.im_pos
  constructor
  · rw [(MobiusLaplacian.D_eventually he 1).eq_of_nhds,D_planeCoord hd]
    exact (partial_x hd).symm
  · rw [(MobiusLaplacian.D_eventually he Complex.I).eq_of_nhds,D_planeCoord hd]
    exact (partial_y hd).symm

def scaledGradient (N : ℕ) (r : Residues N) (τ : ℍ) (v : ℂ) (z : ℍ) : ℂ :=
  (z.im : ℂ) * D (coord (fun w => normalized N r w τ)) v z

lemma continuous_scaledGradient (N : ℕ) [NeZero N] (r : Residues N) (τ : ℍ) (v : ℂ) :
    Continuous (scaledGradient N r τ v) := by
  have hd : Continuous (fun z : ℍ => D (coord (fun w => normalized N r w τ)) v z) :=
    (smoothOn_D (smooth N r τ) v).continuousOn.comp_continuous continuous_coe (fun z => z.im_pos)
  exact (Complex.continuous_ofReal.comp UpperHalfPlane.continuous_im).mul hd

lemma gradient_growth (N : ℕ) [NeZero N] (r : Residues N) (τ : ℍ) :
    FiniteTileDecayPairing.PolynomialGrowth (scaledGradient N r τ 1) 6 ∧
    FiniteTileDecayPairing.PolynomialGrowth (scaledGradient N r τ Complex.I) 6 := by
  have h (σ : Matrix.SpecialLinearGroup (Fin 2) ℤ) :=
    TernaryThetaCosetGradient.cusp_first_bound N r σ τ.im_pos τ.im
  constructor
  · intro σ
    obtain ⟨C,hC,hb⟩ := h σ
    refine ⟨C,hC,?_⟩
    intro z hx hy
    rw [scaledGradient,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (σ • z).im_pos,(D_eq N r τ (σ • z)).1]
    exact (hb z hx hy τ le_rfl le_rfl).1
  · intro σ
    obtain ⟨C,hC,hb⟩ := h σ
    refine ⟨C,hC,?_⟩
    intro z hx hy
    rw [scaledGradient,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (σ • z).im_pos,(D_eq N r τ (σ • z)).2]
    exact (hb z hx hy τ le_rfl le_rfl).2

lemma kernel_growth (N : ℕ) [NeZero N] (r : Residues N) (τ : ℍ) :
    FiniteTileDecayPairing.PolynomialGrowth (fun z => normalized N r z τ) 6 := by
  intro σ
  obtain ⟨C,hC,h⟩ := TernaryThetaCuspBound.normalized_bound N r σ τ.im_pos τ.im
  exact ⟨C,hC,fun z hx hy => h z hx hy τ le_rfl le_rfl⟩

lemma laplacian_growth (N : ℕ) [NeZero N] (r : Residues N) (τ : ℍ) :
    FiniteTileDecayPairing.PolynomialGrowth (Delta (fun z => normalized N r z τ)) 6 :=
  fun σ => TernaryThetaCuspLaplacian.cusp_bound N r σ τ

end DirichletWeylBound.TernaryThetaCoordinateGradient
