module

public import LeanEval.DirichletWeyl.WeylBoundDraft.UniversalKernelCutoffLimit
public import LeanEval.DirichletWeyl.WeylBoundDraft.CommonSeedKernelScaling
public import LeanEval.DirichletWeyl.WeylBoundDraft.CommonBesselGeometry
public import Mathlib.Topology.Algebra.InfiniteSum.Basic

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.CommonSeedKernelLimit
open MeasureTheory Set Filter
open scoped Topology SchwartzMap

/-- Actual compact approximations converge to the noncompact universal value of two Schwartz profiles. -/
theorem tendsto_value (F G : 𝓢(ℝ,ℂ)) {X : ℝ} (hX : 0<X) :
    Tendsto (fun k : ℕ => CommonSeedUniversalKernel.value
      (PositiveSeedApproximation.approximation k (LogSchwartzSeed.seed F))
      (PositiveSeedApproximation.approximation k (LogSchwartzSeed.seed G)) X)
      atTop (𝓝 (CommonSeedUniversalKernel.value (LogSchwartzSeed.seed F) (LogSchwartzSeed.seed G) X)) :=
  UniversalKernelCutoffLimit.tendsto_value (LogSchwartzSeed.measurable F.continuous.measurable)
    (LogSchwartzSeed.measurable G.continuous.measurable) hX (UniversalLogKernelCoordinates.integrable F G hX)

/-- Actual compact approximations converge in L1 on the original positive-height product space. -/
theorem tendsto_L1 (F G : 𝓢(ℝ,ℂ)) {X : ℝ} (hX : 0<X) :
    Tendsto (fun k : ℕ => ∫p : ℝ×ℝ,
      ‖CommonSeedUniversalKernel.integrand
        (PositiveSeedApproximation.approximation k (LogSchwartzSeed.seed F))
        (PositiveSeedApproximation.approximation k (LogSchwartzSeed.seed G)) X p.1 p.2 -
        CommonSeedUniversalKernel.integrand (LogSchwartzSeed.seed F) (LogSchwartzSeed.seed G) X p.1 p.2‖
      ∂((volume.restrict (Ioi (0:ℝ))).prod volume)) atTop (𝓝 0) :=
  UniversalKernelCutoffLimit.tendsto_L1 (LogSchwartzSeed.measurable F.continuous.measurable)
    (LogSchwartzSeed.measurable G.continuous.measurable) hX (UniversalLogKernelCoordinates.integrable F G hX)

/-- Each original scaled Gram integral converges, with positive indices and fixed positive modulus. -/
theorem tendsto_gram (F G : 𝓢(ℝ,ℂ)) (n m : ℕ) (hn : 0<n) (hm : 0<m) {C : ℝ} (hC : 0<C) :
    Tendsto (fun k : ℕ => ∫y in Ioi (0:ℝ),∫v : ℝ,
      PoincareGram.gramKernel (n:ℤ) (m:ℤ)
        (PoincareBesselScaling.seed n (PositiveSeedApproximation.approximation k (LogSchwartzSeed.seed F)))
        (PoincareBesselScaling.seed m (PositiveSeedApproximation.approximation k (LogSchwartzSeed.seed G))) C y v)
      atTop (𝓝 (∫y in Ioi (0:ℝ),∫v : ℝ,
        PoincareGram.gramKernel (n:ℤ) (m:ℤ)
          (PoincareBesselScaling.seed n (LogSchwartzSeed.seed F))
          (PoincareBesselScaling.seed m (LogSchwartzSeed.seed G)) C y v)) := by
  have hX : 0<Real.sqrt ((n:ℝ)*m)/C := div_pos
    (Real.sqrt_pos.2 (mul_pos (by exact_mod_cast hn) (by exact_mod_cast hm))) hC
  simpa only [CommonSeedKernelScaling.integral_scale n m hn hm _ _ hC] using
    (tendsto_value F G hX).const_mul ((Real.sqrt ((n:ℝ)*m):ℂ)⁻¹)

/-- At every fixed finite modulus cutoff, the actual original offDiagonal converges.
This statement does not take a limit in the modulus cutoff. -/
theorem tendsto_offDiagonal (F : 𝓢(ℝ,ℂ)) {κ : Type*} (s : Finset κ) (a : κ→ℂ) (n : κ→ℕ)
    (hn : ∀i∈s,0<n i) {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) {l : ℝ} (hl : 0<l) :
    Tendsto (fun k : ℕ => CommonBesselGeometry.offDiagonal s a n
      (PositiveSeedApproximation.approximation k (LogSchwartzSeed.seed F)) χ hl)
      atTop (𝓝 (CommonBesselGeometry.offDiagonal s a n (LogSchwartzSeed.seed F) χ hl)) := by
  unfold CommonBesselGeometry.offDiagonal
  apply tendsto_finsetSum
  intro j hj
  apply tendsto_finsetSum
  intro i hi
  apply Filter.Tendsto.const_mul
  apply tendsto_finsetSum
  intro C hC
  apply Filter.Tendsto.const_mul
  exact tendsto_gram F F (n i) (n j) (hn i hi) (hn j hj) (by exact_mod_cast C.property.1)

end DirichletWeylBound.CommonSeedKernelLimit
