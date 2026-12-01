module

public import LeanEval.DirichletWeyl.WeylBoundDraft.OriginalGramModulusLimit
public import LeanEval.DirichletWeyl.WeylBoundDraft.CommonBesselGeometry

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.OriginalCompactModulusLimit
open Real MeasureTheory Set Filter UniversalKernelCubicBound OriginalGramModulusLimit
open scoped Topology ComplexConjugate

/-- Dominated convergence for genuinely increasing finite index ranges and changing summands. -/
lemma tendsto_finite_sum {ι : Type*} (s : ℕ→Finset ι) (f : ℕ→ι→ℂ) (g : ι→ℂ) (B : ι→ℝ)
    (hB : Summable B) (hB0 : ∀i,0≤B i) (hbd : ∀k i,‖f k i‖≤B i)
    (ht : ∀i,Tendsto (fun k => f k i) atTop (𝓝 (g i)))
    (hex : ∀i,∀ᶠ k in atTop,i∈s k) :
    Tendsto (fun k => ∑i∈s k,f k i) atTop (𝓝 (∑'i,g i)) := by
  classical
  have H := tendsto_tsum_of_dominated_convergence
    (f:=fun k i => if i∈s k then f k i else 0) hB
    (fun i => (ht i).congr' (by filter_upwards [hex i] with k hk; simp [hk]))
    (Eventually.of_forall fun k i => show ‖if i∈s k then f k i else 0‖≤B i from by
      split_ifs with h
      · exact hbd k i
      · simpa using hB0 i)
  have he (k : ℕ) : (∑'i,if i∈s k then f k i else 0)=∑i∈s k,f k i := by
    rw [tsum_eq_sum (s := s k) (fun i hi => by simp [hi])]
    exact Finset.sum_congr rfl fun i hi => by simp [hi]
  simpa only [he] using H

lemma cutoff_inequality {C R N : ℝ} (hR : 0<R) (hN : 1≤N) (hC : 0≤C) (hCR : C≤R) :
    C^2*((1/R)/N)≤1/((1/R)/N) := by
  have hN0 : 0<N := lt_of_lt_of_le zero_lt_one hN
  have hRN : C≤R*N := hCR.trans (le_mul_of_one_le_right hR.le hN)
  have hs := pow_le_pow_left₀ hC hRN 2
  apply (le_div_iff₀ (div_pos (one_div_pos.mpr hR) hN0)).mpr
  have hh : C^2*((1/R)/N)*((1/R)/N)=C^2/(R*N)^2 := by ring
  rw [hh]
  exact (div_le_one (sq_pos_of_pos (mul_pos hR hN0))).mpr hs

/-- The actual Gram modulus cutoffs exhaust every positive multiplier as height shrinks. -/
lemma eventually_mem_cutoff {q : ℕ} [NeZero q] (N : ℕ) (hN : 0<N) (r : ℕ+) :
    ∀ᶠ k:ℕ in atTop,r∈PoincareGram.cutoff q
      ((1/PositiveHeightCutoff.radius k)/N) ((1/PositiveHeightCutoff.radius k)/N)
      (div_pos (one_div_pos.mpr (PositiveHeightCutoff.radius_pos k)) (show (0:ℝ)<N from by exact_mod_cast hN))
      (div_pos (one_div_pos.mpr (PositiveHeightCutoff.radius_pos k)) (show (0:ℝ)<N from by exact_mod_cast hN)) := by
  obtain ⟨K,hK⟩ := exists_nat_gt ((q*r.val:ℕ):ℝ)
  filter_upwards [eventually_ge_atTop K] with k hk
  apply (PoincareGram.mem_cutoff _ _ r).mpr
  apply cutoff_inequality (PositiveHeightCutoff.radius_pos k)
    (by exact_mod_cast hN) (Nat.cast_nonneg _)
  have hkr : (K:ℝ)≤k := by exact_mod_cast hk
  dsimp [PositiveHeightCutoff.radius]
  linarith

/-- The literal k-dependent finite Gram sum converges to the absolutely convergent modulus series. -/
theorem tendsto_pair (F G : ℝ→ℂ) (hF : Measurable F) (hG : Measurable G)
    (hFm : Integrable (momentDensity F)) {CG : ℝ} (hCG : 0≤CG)
    (hGb : ∀s,‖G s‖≤CG*exp s) (n m : ℕ) (hn : 0<n) (hm : 0<m)
    {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (N : ℕ) (hN : 0<N) :
    Tendsto (fun k:ℕ => ∑r∈PoincareGram.cutoff q
      ((1/PositiveHeightCutoff.radius k)/N) ((1/PositiveHeightCutoff.radius k)/N)
      (div_pos (one_div_pos.mpr (PositiveHeightCutoff.radius_pos k)) (show (0:ℝ)<N from by exact_mod_cast hN))
      (div_pos (one_div_pos.mpr (PositiveHeightCutoff.radius_pos k)) (show (0:ℝ)<N from by exact_mod_cast hN)),
      term χ n m (PositiveSeedApproximation.approximation k (LogSchwartzSeed.seed F))
        (PositiveSeedApproximation.approximation k (LogSchwartzSeed.seed G)) r) atTop
      (𝓝 (∑'r:ℕ+,term χ n m (LogSchwartzSeed.seed F) (LogSchwartzSeed.seed G) r)) := by
  apply tendsto_finite_sum _ _ _
    (fun r:ℕ+ => constant F CG*((n:ℝ)*m)/((q*r.val:ℕ):ℝ)^2)
    (summable_majorant (q:=q) _) (fun r => div_nonneg
      (mul_nonneg (constant_nonneg F hCG) (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)))
      (sq_nonneg _))
    (fun k r => OriginalGramCubicBound.norm_cutoff_term_le F G hFm hCG hGb n m hn hm χ r k)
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
  · exact eventually_mem_cutoff N hN

/-- The actual infinite common-seed offdiagonal; the PNat summand retains every modulus factor. -/
def offDiagonal {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {κ : Type*} (s : Finset κ) (a : κ→ℂ) (n : κ→ℕ) (φ : ℝ→ℂ) : ℂ :=
  ∑j∈s,∑i∈s,conj (a j)*a i*(∑'r:ℕ+,term χ (n i) (n j) φ φ r)

/-- Limit of the exact original finite offdiagonal, including its moving level cutoff. -/
theorem tendsto_offDiagonal (F : ℝ→ℂ) (hF : Measurable F)
    (hFm : Integrable (momentDensity F)) {CF : ℝ} (hCF : 0≤CF)
    (hFb : ∀s,‖F s‖≤CF*exp s) {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {κ : Type*} (s : Finset κ) (a : κ→ℂ) (n : κ→ℕ) (hn : ∀i∈s,0<n i)
    (N : ℕ) (hN : 0<N) :
    Tendsto (fun k:ℕ => CommonBesselGeometry.offDiagonal s a n
      (PositiveSeedApproximation.approximation k (LogSchwartzSeed.seed F)) χ
      (div_pos (one_div_pos.mpr (PositiveHeightCutoff.radius_pos k)) (show (0:ℝ)<N from by exact_mod_cast hN))) atTop
      (𝓝 (offDiagonal χ s a n (LogSchwartzSeed.seed F))) := by
  simp only [CommonBesselGeometry.offDiagonal,PoincareGram.levelCutoff,Finset.sum_map,
    Equiv.toEmbedding_apply,Equiv.symm_apply_apply,offDiagonal]
  apply tendsto_finsetSum s
  intro j hj
  apply tendsto_finsetSum s
  intro i hi
  exact (tendsto_pair F F hF hF hFm hCF hFb (n i) (n j) (hn i hi) (hn j hj) χ N hN).const_mul _

end DirichletWeylBound.OriginalCompactModulusLimit
