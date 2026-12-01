module

public import LeanEval.DirichletWeyl.WeylBoundDraft.MinusKernelCutoffLimit
public import LeanEval.DirichletWeyl.WeylBoundDraft.CommonSeedMinusKernelScaling
public import LeanEval.DirichletWeyl.WeylBoundDraft.OriginalGramModulusLimit

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.OriginalOppositeModulusLimit
open Real MeasureTheory Set Filter UniversalKernelCubicBound
open OriginalGramModulusLimit
open scoped Topology ComplexConjugate

/-- The literal opposite-sign Kloosterman summand in the original modulus normalization. -/
def term {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (n m : ℕ)
    (φ ψ : ℝ → ℂ) (r : ℕ+) : ℂ :=
  PoincareGram.gramCoefficient χ (n:ℤ) (-(m:ℤ)) r *
    ∫ y in Ioi (0:ℝ), ∫ v : ℝ, PoincareGram.gramKernel (n:ℤ) (-(m:ℤ))
      (PoincareBesselScaling.seed n φ) (PoincareBesselScaling.seed m ψ) ((q*r.val:ℕ):ℝ) y v

/-- The original modulus term has the same summable majorant with two independent cutoffs. -/
theorem norm_term_le (F G : ℝ→ℂ) (hFm : Integrable (momentDensity F)) {CG : ℝ}
    (hG : ∀s,‖G s‖≤CG*exp s) (n m : ℕ) (hn : 0<n) (hm : 0<m)
    {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (r : ℕ+) (k l : ℕ) :
    ‖term χ n m (PositiveSeedApproximation.approximation k (LogSchwartzSeed.seed F))
      (PositiveSeedApproximation.approximation l (LogSchwartzSeed.seed G)) r‖ ≤
      constant F CG*((n:ℝ)*m)/((q*r.val:ℕ):ℝ)^2 := by
  have hC : (0:ℝ)<(q*r.val:ℕ) := by exact_mod_cast Nat.mul_pos (NeZero.pos q) r.property
  have hp : (0:ℝ)<(n:ℝ)*m := mul_pos (by exact_mod_cast hn) (by exact_mod_cast hm)
  have hs := Real.sqrt_pos.mpr hp
  have hg : ‖∫y in Ioi (0:ℝ),∫v:ℝ,PoincareGram.gramKernel (n:ℤ) (-(m:ℤ))
      (PoincareBesselScaling.seed n (PositiveSeedApproximation.approximation k (LogSchwartzSeed.seed F)))
      (PoincareBesselScaling.seed m (PositiveSeedApproximation.approximation l (LogSchwartzSeed.seed G)))
      ((q*r.val:ℕ):ℝ) y v‖ ≤ constant F CG*((n:ℝ)*m)/((q*r.val:ℕ):ℝ)^3 := by
    rw [CommonSeedMinusKernelScaling.integral_scale n m hn hm _ _ hC,norm_mul,norm_inv,
      Complex.norm_real,Real.norm_eq_abs,abs_of_pos hs]
    exact (mul_le_mul_of_nonneg_left (MinusKernelCutoffLimit.norm_value_le F G hFm
      (div_pos hs hC) hG k l) (inv_nonneg.mpr hs.le)).trans_eq
        (OriginalGramCubicBound.scaling_bound hs hC (Real.sq_sqrt hp.le))
  rw [term,norm_mul]
  apply (mul_le_mul (OriginalGramCubicBound.norm_coefficient χ _ _ r) hg
    (norm_nonneg _) hC.le).trans_eq
  field_simp

/-- The original modulus term has the same summable majorant with two independent cutoffs. -/
theorem norm_full_term_le (F G : ℝ→ℂ) (hFm : Integrable (momentDensity F)) {CG : ℝ}
    (hG : ∀s,‖G s‖≤CG*exp s) (n m : ℕ) (hn : 0<n) (hm : 0<m)
    {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (r : ℕ+) :
    ‖term χ n m (LogSchwartzSeed.seed F)
      (LogSchwartzSeed.seed G) r‖ ≤
      constant F CG*((n:ℝ)*m)/((q*r.val:ℕ):ℝ)^2 := by
  have hC : (0:ℝ)<(q*r.val:ℕ) := by exact_mod_cast Nat.mul_pos (NeZero.pos q) r.property
  have hp : (0:ℝ)<(n:ℝ)*m := mul_pos (by exact_mod_cast hn) (by exact_mod_cast hm)
  have hs := Real.sqrt_pos.mpr hp
  have hg : ‖∫y in Ioi (0:ℝ),∫v:ℝ,PoincareGram.gramKernel (n:ℤ) (-(m:ℤ))
      (PoincareBesselScaling.seed n (LogSchwartzSeed.seed F))
      (PoincareBesselScaling.seed m (LogSchwartzSeed.seed G))
      ((q*r.val:ℕ):ℝ) y v‖ ≤ constant F CG*((n:ℝ)*m)/((q*r.val:ℕ):ℝ)^3 := by
    rw [CommonSeedMinusKernelScaling.integral_scale n m hn hm _ _ hC,norm_mul,norm_inv,
      Complex.norm_real,Real.norm_eq_abs,abs_of_pos hs]
    exact (mul_le_mul_of_nonneg_left (MinusKernelCutoffLimit.norm_value_original_le F G hFm
      (div_pos hs hC) hG) (inv_nonneg.mpr hs.le)).trans_eq
        (OriginalGramCubicBound.scaling_bound hs hC (Real.sq_sqrt hp.le))
  rw [term,norm_mul]
  apply (mul_le_mul (OriginalGramCubicBound.norm_coefficient χ _ _ r) hg
    (norm_nonneg _) hC.le).trans_eq
  field_simp

/-- The original opposite-sign modulus series is absolutely summable. -/
theorem summable_norm (F G : ℝ → ℂ) (hFm : Integrable (momentDensity F)) {CG : ℝ}
    (hGb : ∀ r, ‖G r‖ ≤ CG * exp r) (n m : ℕ) (hn : 0 < n) (hm : 0 < m)
    {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) :
    Summable (fun r : ℕ+ => ‖term χ n m (LogSchwartzSeed.seed F) (LogSchwartzSeed.seed G) r‖) :=
  (summable_majorant (q := q) (constant F CG * ((n:ℝ)*m))).of_nonneg_of_le
    (fun _r => norm_nonneg _) (norm_full_term_le F G hFm hGb n m hn hm χ)

/-- Dominated convergence for the full original modulus sum along the two-cutoff directed set. -/
theorem tendsto_tsum (F G : ℝ→ℂ) (hF : Measurable F) (hG : Measurable G)
    (hFm : Integrable (momentDensity F)) {CG : ℝ} (hCG : 0≤CG)
    (hGb : ∀s,‖G s‖≤CG*exp s) (n m : ℕ) (hn : 0<n) (hm : 0<m)
    {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) :
    Tendsto (fun p:ℕ×ℕ => ∑'r:ℕ+,
      term χ n m (PositiveSeedApproximation.approximation p.1 (LogSchwartzSeed.seed F))
        (PositiveSeedApproximation.approximation p.2 (LogSchwartzSeed.seed G)) r) atTop
      (𝓝 (∑'r:ℕ+,term χ n m (LogSchwartzSeed.seed F) (LogSchwartzSeed.seed G) r)) := by
  apply tendsto_tsum_of_dominated_convergence
    (summable_majorant (q:=q) (constant F CG*((n:ℝ)*m)))
  · intro r
    have hC : (0:ℝ)<(q*r.val:ℕ) := by exact_mod_cast Nat.mul_pos (NeZero.pos q) r.property
    have hX : 0<Real.sqrt ((n:ℝ)*m)/((q*r.val:ℕ):ℝ) := div_pos
      (Real.sqrt_pos.mpr (mul_pos (by exact_mod_cast hn) (by exact_mod_cast hm))) hC
    have ht := MinusKernelCutoffLimit.tendsto_value
      (LogSchwartzSeed.measurable hF) (LogSchwartzSeed.measurable hG) hX
      (MinusKernelCutoffLimit.integrable hF hG hFm hCG hX hGb)
    simpa only [term,CommonSeedMinusKernelScaling.integral_scale n m hn hm _ _ hC] using
      (ht.const_mul ((Real.sqrt ((n:ℝ)*m):ℂ)⁻¹)).const_mul
        (PoincareGram.gramCoefficient χ (n:ℤ) (-(m:ℤ)) r)
  · exact Eventually.of_forall fun p r => norm_term_le F G hFm hGb n m hn hm χ r p.1 p.2

/-- Finite compact Gram expansion equals the entire modulus series, whose omitted terms vanish. -/
theorem gram_eq_tsum {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (n m : ℕ)
    (hn : 0<n) (hm : 0<m) (φ ψ : ℝ→ℂ) (hφ : Continuous (PoincareBesselScaling.seed n φ))
    (hψ : Continuous (PoincareBesselScaling.seed m ψ)) {a b c d : ℝ} (ha : 0<a) (hc : 0<c)
    (hφs : Function.support (PoincareBesselScaling.seed n φ)⊆Icc a b)
    (hψs : Function.support (PoincareBesselScaling.seed m ψ)⊆Icc c d) :
    PoincareGram.gram χ (n:ℤ) (-(m:ℤ)) (PoincareBesselScaling.seed n φ) (PoincareBesselScaling.seed m ψ) =
      ∑'r:ℕ+,term χ n m φ ψ r := by
  rw [PoincareGram.gram_finite_expansion χ (n:ℤ) (-(m:ℤ)) _ _ hφ hψ ha hc hφs hψs]
  have hz (r : ℕ+) (hr : r∉PoincareGram.cutoff q a c ha hc) : term χ n m φ ψ r=0 := by
    have hlarge : 1/c<((q*r.val:ℕ):ℝ)^2*a :=
      lt_of_not_ge (fun h => hr ((PoincareGram.mem_cutoff ha hc r).mpr h))
    have hC : ((q*r.val:ℕ):ℝ)≠0 := by exact_mod_cast Nat.ne_of_gt (Nat.mul_pos (NeZero.pos q) r.property)
    unfold term
    simp only [PoincareGram.gramKernel_zero_large (n:ℤ) (-(m:ℤ)) _ _ ha hc hφs
      (PoincareGram.zero_below_support hψs) hC hlarge,integral_zero,mul_zero]
  rw [tsum_eq_sum hz]
  have hnm : (n:ℤ) ≠ -(m:ℤ) := by omega
  simp only [ite_eq_right hnm, zero_add, term]

end DirichletWeylBound.OriginalOppositeModulusLimit
