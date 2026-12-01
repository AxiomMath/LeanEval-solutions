module

public import LeanEval.DirichletWeyl.WeylBoundDraft.MixedKernelCutoffLimit
public import LeanEval.DirichletWeyl.WeylBoundDraft.OriginalGramModulusLimit
public import LeanEval.DirichletWeyl.WeylBoundDraft.HyperbolicSeedDiagonal

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.OriginalMixedGramLimit
open Real MeasureTheory Set Filter UniversalKernelCubicBound OriginalGramModulusLimit
open scoped Topology ComplexConjugate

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
  have hg : ‖∫y in Ioi (0:ℝ),∫v:ℝ,PoincareGram.gramKernel (n:ℤ) (m:ℤ)
      (PoincareBesselScaling.seed n (PositiveSeedApproximation.approximation k (LogSchwartzSeed.seed F)))
      (PoincareBesselScaling.seed m (PositiveSeedApproximation.approximation l (LogSchwartzSeed.seed G)))
      ((q*r.val:ℕ):ℝ) y v‖ ≤ constant F CG*((n:ℝ)*m)/((q*r.val:ℕ):ℝ)^3 := by
    rw [CommonSeedKernelScaling.integral_scale n m hn hm _ _ hC,norm_mul,norm_inv,
      Complex.norm_real,Real.norm_eq_abs,abs_of_pos hs]
    exact (mul_le_mul_of_nonneg_left (MixedKernelCutoffLimit.norm_value_le F G hFm
      (div_pos hs hC) hG k l) (inv_nonneg.mpr hs.le)).trans_eq
        (OriginalGramCubicBound.scaling_bound hs hC (Real.sq_sqrt hp.le))
  rw [term,norm_mul]
  apply (mul_le_mul (OriginalGramCubicBound.norm_coefficient χ _ _ r) hg
    (norm_nonneg _) hC.le).trans_eq
  field_simp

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
    have ht := MixedKernelCutoffLimit.tendsto_value
      (LogSchwartzSeed.measurable hF) (LogSchwartzSeed.measurable hG) hX
      (UniversalKernelCubicBound.integrable hF hG hFm hCG hX hGb)
    simpa only [term,CommonSeedKernelScaling.integral_scale n m hn hm _ _ hC] using
      (ht.const_mul ((Real.sqrt ((n:ℝ)*m):ℂ)⁻¹)).const_mul
        (PoincareGram.gramCoefficient χ (n:ℤ) (m:ℤ) r)
  · exact Eventually.of_forall fun p r => norm_term_le F G hFm hGb n m hn hm χ r p.1 p.2

/-- Finite compact Gram expansion equals the entire modulus series, whose omitted terms vanish. -/
theorem gram_eq_tsum {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (n m : ℕ)
    (φ ψ : ℝ→ℂ) (hφ : Continuous (PoincareBesselScaling.seed n φ))
    (hψ : Continuous (PoincareBesselScaling.seed m ψ)) {a b c d : ℝ} (ha : 0<a) (hc : 0<c)
    (hφs : Function.support (PoincareBesselScaling.seed n φ)⊆Icc a b)
    (hψs : Function.support (PoincareBesselScaling.seed m ψ)⊆Icc c d) :
    PoincareGram.gram χ (n:ℤ) (m:ℤ) (PoincareBesselScaling.seed n φ) (PoincareBesselScaling.seed m ψ) =
      (if n=m then ∫y in Ioi (0:ℝ), PoincareGram.diagonalKernel
        (PoincareBesselScaling.seed n φ) (PoincareBesselScaling.seed m ψ) y else 0)+
      ∑'r:ℕ+,term χ n m φ ψ r := by
  rw [PoincareGram.gram_finite_expansion χ (n:ℤ) (m:ℤ) _ _ hφ hψ ha hc hφs hψs]
  have hz (r : ℕ+) (hr : r∉PoincareGram.cutoff q a c ha hc) : term χ n m φ ψ r=0 := by
    have hlarge : 1/c<((q*r.val:ℕ):ℝ)^2*a :=
      lt_of_not_ge (fun h => hr ((PoincareGram.mem_cutoff ha hc r).mpr h))
    have hC : ((q*r.val:ℕ):ℝ)≠0 := by exact_mod_cast Nat.ne_of_gt (Nat.mul_pos (NeZero.pos q) r.property)
    unfold term
    simp only [PoincareGram.gramKernel_zero_large (n:ℤ) (m:ℤ) _ _ ha hc hφs
      (PoincareGram.zero_below_support hψs) hC hlarge,integral_zero,mul_zero]
  rw [tsum_eq_sum hz]
  simp only [Nat.cast_inj,term]

lemma diagonal_factor (k l : ℕ) (φ : ℝ→ℂ) (y : ℝ) :
    PoincareGram.diagonalKernel (PositiveSeedApproximation.approximation k φ)
      (PositiveSeedApproximation.approximation l φ) y =
      ((PositiveHeightCutoff.cutoff k y*PositiveHeightCutoff.cutoff l y : ℝ):ℂ)*
        ((‖φ y‖^2/y^2:ℝ):ℂ) := by
  simp only [PoincareGram.diagonalKernel,PositiveSeedApproximation.eq_mul,map_mul,
    Complex.conj_ofReal,Complex.ofReal_mul,Complex.ofReal_div,Complex.ofReal_pow]
  rw [show ((‖φ y‖:ℝ):ℂ)^2=φ y*conj (φ y) by simp only [Complex.mul_conj']]
  ring

/-- The mixed diagonal also converges on the independent two-cutoff directed set. -/
theorem tendsto_diagonal {φ : ℝ→ℂ}
    (hi : IntegrableOn (fun y:ℝ => ‖φ y‖^2/y^2) (Ioi 0)) :
    Tendsto (fun p:ℕ×ℕ => ∫y in Ioi (0:ℝ),PoincareGram.diagonalKernel
      (PositiveSeedApproximation.approximation p.1 φ) (PositiveSeedApproximation.approximation p.2 φ) y)
      atTop (𝓝 (HyperbolicSeedDiagonal.mass φ:ℂ)) := by
  have hm (p : ℕ×ℕ) : AEStronglyMeasurable (fun y => PoincareGram.diagonalKernel
      (PositiveSeedApproximation.approximation p.1 φ) (PositiveSeedApproximation.approximation p.2 φ) y)
      (volume.restrict (Ioi 0)) := by
    simp_rw [diagonal_factor]
    exact ((Complex.continuous_ofReal.comp ((PositiveHeightCutoff.continuous_cutoff p.1).mul
      (PositiveHeightCutoff.continuous_cutoff p.2))).aestronglyMeasurable).mul
        (Complex.continuous_ofReal.comp_aestronglyMeasurable hi.aestronglyMeasurable)
  have hb (p : ℕ×ℕ) : ∀ᵐ y:ℝ ∂volume.restrict (Ioi 0),
      ‖PoincareGram.diagonalKernel (PositiveSeedApproximation.approximation p.1 φ)
        (PositiveSeedApproximation.approximation p.2 φ) y‖≤‖φ y‖^2/y^2 := by
    exact Eventually.of_forall fun y => by
      rw [diagonal_factor,norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,
        Real.norm_eq_abs,abs_of_nonneg (MixedKernelCutoffLimit.factor_mem p.1 p.2 y y).1,
        abs_of_nonneg (by positivity)]
      exact mul_le_of_le_one_left (by positivity) (MixedKernelCutoffLimit.factor_mem p.1 p.2 y y).2
  have ht : ∀ᵐ y:ℝ ∂volume.restrict (Ioi 0),
      Tendsto (fun p:ℕ×ℕ => PoincareGram.diagonalKernel
        (PositiveSeedApproximation.approximation p.1 φ) (PositiveSeedApproximation.approximation p.2 φ) y)
        atTop (𝓝 ((‖φ y‖^2/y^2:ℝ):ℂ)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    apply tendsto_const_nhds.congr'
    filter_upwards [MixedKernelCutoffLimit.tendsto_fst_atTop.eventually (PositiveHeightCutoff.eventually_cutoff_one hy),
      MixedKernelCutoffLimit.tendsto_snd_atTop.eventually (PositiveHeightCutoff.eventually_cutoff_one hy)] with p hk hl
    simp only [diagonal_factor,hk,hl,one_mul,Complex.ofReal_one]
  simpa only [integral_complex_ofReal,HyperbolicSeedDiagonal.mass] using
    tendsto_integral_filter_of_dominated_convergence (fun y:ℝ => ‖φ y‖^2/y^2)
      (Eventually.of_forall hm) (Eventually.of_forall hb) hi ht

/-- Full literal diagonal and absolutely convergent original modulus series. -/
def gramLimit {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (n m : ℕ) (φ : ℝ→ℂ) : ℂ :=
  (if n=m then (HyperbolicSeedDiagonal.mass φ:ℂ) else 0)+∑'r:ℕ+,term χ n m φ φ r

/-- The true compact Poincare Gram converges with its two spatial cutoffs varying independently. -/
theorem tendsto_gram (F : ℝ→ℂ) (hF : Continuous F)
    (hFm : Integrable (momentDensity F)) {CF : ℝ} (hCF : 0≤CF)
    (hFb : ∀s,‖F s‖≤CF*exp s)
    (he : IntegrableOn (fun y:ℝ => ‖LogSchwartzSeed.seed F y‖^2/y^2) (Ioi 0))
    (n m : ℕ) (hn : 0<n) (hm : 0<m) {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) :
    Tendsto (fun p:ℕ×ℕ => PoincareGram.gram χ (n:ℤ) (m:ℤ)
      (PoincareBesselScaling.seed n (PositiveSeedApproximation.approximation p.1 (LogSchwartzSeed.seed F)))
      (PoincareBesselScaling.seed m (PositiveSeedApproximation.approximation p.2 (LogSchwartzSeed.seed F))))
      atTop (𝓝 (gramLimit χ n m (LogSchwartzSeed.seed F))) := by
  have hnR : (0:ℝ)<n := by exact_mod_cast hn
  have hmR : (0:ℝ)<m := by exact_mod_cast hm
  have hc (j k : ℕ) := PoincareBesselScaling.continuous j _
    (PositiveSeedApproximation.continuous k (LogSchwartzSeed.continuousOn hF))
  simp_rw [gram_eq_tsum χ n m _ _ (hc n _) (hc m _)
    (div_pos (one_div_pos.mpr (PositiveHeightCutoff.radius_pos _)) hnR)
    (div_pos (one_div_pos.mpr (PositiveHeightCutoff.radius_pos _)) hmR)
    (PoincareBesselScaling.support n hn _ (PositiveSeedApproximation.support _ _))
    (PoincareBesselScaling.support m hm _ (PositiveSeedApproximation.support _ _))]
  apply Tendsto.add _ (tendsto_tsum F F hF.measurable hF.measurable hFm hCF hFb n m hn hm χ)
  by_cases hnm : n=m
  · subst m
    simp only [ite_true,PoincareGram.diagonalKernel,PoincareBesselScaling.seed,
      HyperbolicSeedDiagonal.integral_scale hnR]
    exact tendsto_diagonal he
  · simpa only [hnm,ite_false] using (tendsto_const_nhds : Tendsto (fun _ : ℕ×ℕ => (0:ℂ)) atTop (𝓝 0))

end DirichletWeylBound.OriginalMixedGramLimit
