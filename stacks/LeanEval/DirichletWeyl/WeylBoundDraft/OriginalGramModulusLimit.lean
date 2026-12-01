module

public import LeanEval.DirichletWeyl.WeylBoundDraft.OriginalGramCubicBound
public import LeanEval.DirichletWeyl.WeylBoundDraft.PositivePowerLattice
public import Mathlib.Analysis.Normed.Group.Tannery

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.OriginalGramModulusLimit
open Real MeasureTheory Set Filter UniversalKernelCubicBound
open scoped Topology

/-- The actual infinite-modulus summand, indexed by the existing positive modulus multiplier. -/
def term {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (n m : ℕ)
    (φ ψ : ℝ→ℂ) (r : ℕ+) : ℂ :=
  PoincareGram.gramCoefficient χ (n:ℤ) (m:ℤ) r *
    ∫y in Ioi (0:ℝ),∫v:ℝ,PoincareGram.gramKernel (n:ℤ) (m:ℤ)
      (PoincareBesselScaling.seed n φ) (PoincareBesselScaling.seed m ψ) ((q*r.val:ℕ):ℝ) y v

lemma summable_majorant {q : ℕ} [NeZero q] (K : ℝ) :
    Summable (fun r:ℕ+ => K/((q*r.val:ℕ):ℝ)^2) := by
  have hs := (PositivePowerLattice.summable_coordinate (by norm_num : (1:ℝ)<2)).mul_left (K/(q:ℝ)^2)
  refine hs.congr fun r => ?_
  simp [PositivePowerLattice.coordinate,Nat.cast_mul,div_eq_mul_inv,mul_pow,mul_assoc,mul_comm]

variable (F G : ℝ→ℂ) (hF : Measurable F) (hG : Measurable G)
  (hFm : Integrable (momentDensity F)) {CG : ℝ} (hCG : 0≤CG)
  (hGb : ∀s,‖G s‖≤CG*exp s) (n m : ℕ) (hn : 0<n) (hm : 0<m)
  {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)

include hFm hCG hGb hn hm in
/-- The true original modulus series converges absolutely under the stated spatial envelopes. -/
theorem summable_norm : Summable (fun r:ℕ+ =>
    ‖term χ n m (LogSchwartzSeed.seed F) (LogSchwartzSeed.seed G) r‖) := by
  exact (summable_majorant (q:=q) (constant F CG*((n:ℝ)*m))).of_nonneg_of_le
    (fun r => norm_nonneg _) (OriginalGramCubicBound.norm_term_le F G hFm hCG hGb n m hn hm χ)

include hFm hCG hGb hn hm in
/-- Every compact spatial approximant has the same absolutely summable modulus majorant. -/
theorem summable_cutoff_norm (k : ℕ) : Summable (fun r:ℕ+ =>
    ‖term χ n m (PositiveSeedApproximation.approximation k (LogSchwartzSeed.seed F))
      (PositiveSeedApproximation.approximation k (LogSchwartzSeed.seed G)) r‖) := by
  exact (summable_majorant (q:=q) (constant F CG*((n:ℝ)*m))).of_nonneg_of_le
    (fun r => norm_nonneg _) (fun r => OriginalGramCubicBound.norm_cutoff_term_le
      F G hFm hCG hGb n m hn hm χ r k)

include hF hG hFm hCG hGb hn hm in
/-- Actual spatial-cutoff convergence may be interchanged with the entire modulus series. -/
theorem tendsto_tsum : Tendsto (fun k:ℕ => ∑'r:ℕ+,
    term χ n m (PositiveSeedApproximation.approximation k (LogSchwartzSeed.seed F))
      (PositiveSeedApproximation.approximation k (LogSchwartzSeed.seed G)) r) atTop
    (𝓝 (∑'r:ℕ+,term χ n m (LogSchwartzSeed.seed F) (LogSchwartzSeed.seed G) r)) := by
  apply tendsto_tsum_of_dominated_convergence
    (summable_majorant (q:=q) (constant F CG*((n:ℝ)*m)))
  · intro r
    have hC : (0:ℝ)<(q*r.val:ℕ) := by exact_mod_cast Nat.mul_pos (NeZero.pos q) r.property
    have hX : 0<Real.sqrt ((n:ℝ)*m)/((q*r.val:ℕ):ℝ) := div_pos
      (Real.sqrt_pos.mpr (mul_pos (by exact_mod_cast hn) (by exact_mod_cast hm))) hC
    have ht := UniversalKernelCutoffLimit.tendsto_value
      (LogSchwartzSeed.measurable hF) (LogSchwartzSeed.measurable hG) hX
      (UniversalKernelCubicBound.integrable hF hG hFm hCG hX hGb)
    simpa only [term,CommonSeedKernelScaling.integral_scale n m hn hm _ _ hC] using
      (ht.const_mul ((Real.sqrt ((n:ℝ)*m):ℂ)⁻¹)).const_mul
        (PoincareGram.gramCoefficient χ (n:ℤ) (m:ℤ) r)
  · exact Eventually.of_forall fun k r => OriginalGramCubicBound.norm_cutoff_term_le
      F G hFm hCG hGb n m hn hm χ r k

end DirichletWeylBound.OriginalGramModulusLimit
