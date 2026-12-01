module

public import LeanEval.DirichletWeyl.WeylBoundDraft.WeightedQuotientEnergy
public import LeanEval.DirichletWeyl.WeylBoundDraft.CompactQuotientL2
public import LeanEval.DirichletWeyl.WeylBoundDraft.GradientClosability
public import Mathlib.Analysis.InnerProductSpace.ProdL2

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.WeightedGradientL2
open HyperbolicQuotient CompactPoincareSeries CompactEuclideanGreen CompactQuotientGreen
open CompactQuotientL2 WeightedCompactPoincare WeightedQuotientEnergy
open CompactQuotientEnergyCoordinates MeasureTheory Complex Filter
open scoped Topology ContDiff ComplexConjugate
variable {q : ℕ}

/-- Actual compact smooth seeds, before mapping into the dense quotient test domain. -/
def seedSpace : Submodule ℂ (ℂ → ℂ) where
  carrier := {φ | SeedSupport φ ∧ ContDiff ℝ ∞ φ}
  zero_mem' := ⟨⟨HasCompactSupport.zero, by simp⟩, contDiff_const⟩
  add_mem' := by
    intro φ ψ hφ hψ
    exact ⟨⟨hφ.1.1.add hψ.1.1, (tsupport_add φ ψ).trans
      (Set.union_subset hφ.1.2 hψ.1.2)⟩, hφ.2.add hψ.2⟩
  smul_mem' := by
    intro c φ hφ
    refine ⟨⟨?_, ?_⟩, contDiff_const.smul hφ.2⟩
    · exact hφ.1.1.smul_left (f := fun _ => c)
    · exact (tsupport_smul_subset_right (fun _ => c) φ).trans hφ.1.2

abbrev SmoothSeed := seedSpace

def flatMeasure (q : ℕ) : Measure ℂ := volume.restrict (UpperHalfPlane.coe '' gamma0Domain q)

abbrev GradientSpace (q : ℕ) := WithLp 2 (Lp ℂ 2 (flatMeasure q) × Lp ℂ 2 (flatMeasure q))

def value (ρ : effectiveGamma0 q →* ℂ) (hρ : ∀ g, ‖ρ g‖ = 1) (φ : SmoothSeed) : DomainL2 q :=
  testClass ρ hρ φ.property.1 φ.property.2.continuous

def lapValue (ρ : effectiveGamma0 q →* ℂ) (hρ : ∀ g, ‖ρ g‖ = 1) (φ : SmoothSeed) : DomainL2 q :=
  testClass ρ hρ (CompactPoincareLaplacian.support_hypLap φ.property.1)
    (CompactPoincareLaplacian.smooth_hypLap φ.property.2).continuous

theorem flatPair_self (F : UpperHalfPlane → ℂ) (w : ℂ) :
    flatPair F F w = (flatEnergy F w : ℂ) := by
  simp only [flatPair, flatEnergy, Complex.mul_conj', ofReal_add, ofReal_pow]

theorem derivatives_memLp (ρ : effectiveGamma0 q →* ℂ) (hρ : ∀ g, ‖ρ g‖ = 1)
    (φ : SmoothSeed) :
    MemLp (D (coord (wseries ρ φ.val)) 1) 2 (flatMeasure q) ∧
    MemLp (D (coord (wseries ρ φ.val)) I) 2 (flatMeasure q) := by
  have he := (energy_dxdy ρ hρ φ.property.1 φ.property.1 φ.property.2 φ.property.2).2.1
  rw [show flatPair (wseries ρ φ.val) (wseries ρ φ.val) =
    (fun w => (flatEnergy (wseries ρ φ.val) w : ℂ)) from funext (flatPair_self _)] at he
  have he' : Integrable (flatEnergy (wseries ρ φ.val)) (flatMeasure q) := by simpa using! he.re
  have hsub : UpperHalfPlane.coe '' gamma0Domain q ⊆ upper := by
    rintro _ ⟨z, hz, rfl⟩; exact z.im_pos
  have hm := UpperHalfPlane.measurableEmbedding_coe.measurableSet_image.mpr (measurableSet_gamma0Domain q)
  have hd (v : ℂ) : AEStronglyMeasurable (D (coord (wseries ρ φ.val)) v) (flatMeasure q) :=
    ((smoothOn_D (contDiffOn_wchart ρ φ.property.1 φ.property.2) v).continuousOn.mono hsub).aestronglyMeasurable hm
  constructor
  · apply (memLp_two_iff_integrable_sq_norm (hd 1)).mpr
    apply he'.mono' ((hd 1).norm.pow 2)
    exact Eventually.of_forall fun w => by
      simp only [Pi.pow_apply, norm_pow, norm_norm, flatEnergy]
      exact le_add_of_nonneg_right (sq_nonneg _) 
  · apply (memLp_two_iff_integrable_sq_norm (hd I)).mpr
    apply he'.mono' ((hd I).norm.pow 2)
    exact Eventually.of_forall fun w => by
      simp only [Pi.pow_apply, norm_pow, norm_norm, flatEnergy]
      exact le_add_of_nonneg_left (sq_nonneg _)

def gradient (ρ : effectiveGamma0 q →* ℂ) (hρ : ∀ g, ‖ρ g‖ = 1) (φ : SmoothSeed) : GradientSpace q :=
  WithLp.toLp 2 (((derivatives_memLp ρ hρ φ).1).toLp (D (coord (wseries ρ φ.val)) 1),
    ((derivatives_memLp ρ hρ φ).2).toLp (D (coord (wseries ρ φ.val)) I))

/-- This Hilbert inner product is exactly the literal dxdy derivative integral. -/
theorem gradient_inner (ρ : effectiveGamma0 q →* ℂ) (hρ : ∀ g, ‖ρ g‖ = 1)
    (φ ψ : SmoothSeed) :
    inner ℂ (gradient ρ hρ φ) (gradient ρ hρ ψ) =
      ∫ w in UpperHalfPlane.coe '' gamma0Domain q, flatPair (wseries ρ ψ.val) (wseries ρ φ.val) w := by
  rw [WithLp.prod_inner_apply, L2.inner_def, L2.inner_def,
    ← integral_add (L2.integrable_inner _ _) (L2.integrable_inner _ _)]
  apply integral_congr_ae
  filter_upwards [(derivatives_memLp ρ hρ φ).1.coeFn_toLp,
    (derivatives_memLp ρ hρ φ).2.coeFn_toLp,
    (derivatives_memLp ρ hρ ψ).1.coeFn_toLp,
    (derivatives_memLp ρ hρ ψ).2.coeFn_toLp] with w hφ1 hφI hψ1 hψI
  change inner ℂ _ _ + inner ℂ _ _ = _
  simp only [gradient, WithLp.ofLp_toLp, hφ1, hφI, hψ1, hψI, RCLike.inner_apply, flatPair]

/-- Green's identity links actual gradient L² to the actual quotient L² Laplacian. -/
theorem green_inner (ρ : effectiveGamma0 q →* ℂ) (hρ : ∀ g, ‖ρ g‖ = 1)
    (φ ψ : SmoothSeed) :
    inner ℂ (gradient ρ hρ φ) (gradient ρ hρ ψ) = inner ℂ (value ρ hρ φ) (lapValue ρ hρ ψ) := by
  rw [gradient_inner, ← (energy_dxdy ρ hρ ψ.property.1 φ.property.1 ψ.property.2 φ.property.2).2.2,
    L2.inner_def]
  apply integral_congr_ae
  filter_upwards [(wseries_memLp ρ hρ φ.property.1 φ.property.2.continuous).coeFn_toLp,
    (wseries_memLp ρ hρ (CompactPoincareLaplacian.support_hypLap ψ.property.1)
      (CompactPoincareLaplacian.smooth_hypLap ψ.property.2).continuous).coeFn_toLp] with z hzφ hzψ
  simp only [value, lapValue, testClass, hzφ, hzψ, RCLike.inner_apply,
    Delta_wseries ρ ψ.property.1 ψ.property.2]

/-- Closability for the actual quotient L² and literal Euclidean gradient L². -/
theorem closable (ρ : effectiveGamma0 q →* ℂ) (hρ : ∀ g, ‖ρ g‖ = 1)
    (φ : ℕ → SmoothSeed)
    (hv : Tendsto (fun n => value ρ hρ (φ n)) atTop (𝓝 0))
    (hg : CauchySeq (fun n => gradient ρ hρ (φ n))) :
    Tendsto (fun n => gradient ρ hρ (φ n)) atTop (𝓝 0) :=
  GradientClosability.tendsto_zero_of_green (value ρ hρ) (lapValue ρ hρ)
    (gradient ρ hρ) (green_inner ρ hρ) φ hv hg

end DirichletWeylBound.WeightedGradientL2
