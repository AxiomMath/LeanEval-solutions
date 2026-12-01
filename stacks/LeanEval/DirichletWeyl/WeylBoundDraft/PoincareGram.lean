module

public import LeanEval.DirichletWeyl.WeylBoundDraft.PoincareUnfolding
public import LeanEval.DirichletWeyl.WeylBoundDraft.PoincareFourier
public import Mathlib.MeasureTheory.Function.L2Space

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section

namespace DirichletWeylBound.PoincareGram

open MeasureTheory Complex HyperbolicQuotient PoincareUnfolding PoincareFourier
open scoped ENNReal NNReal

theorem zero_below_support {φ : ℝ → ℂ} {a b : ℝ}
    (hs : Function.support φ ⊆ Set.Icc a b) : ∀ y < a, φ y = 0 := by
  intro y hy
  by_contra hn
  exact (not_le_of_gt hy) (hs hn).1

/-- The genuine hyperbolic Gram entry, linear in its first argument. -/
def gram {q : ℕ} (χ : DirichletCharacter ℂ q) (n m : ℤ) (φ ψ : ℝ → ℂ) : ℂ :=
  ∫ z in gamma0Domain q, PoincareSeries.series χ n φ z *
    starRingEnd ℂ (PoincareSeries.series χ m ψ z)

/-- Square integrability follows from the actual self-unfolding theorem. -/
theorem series_memLp_two {q : ℕ} (χ : DirichletCharacter ℂ q) (n : ℤ)
    (φ : ℝ → ℂ) (hφ : Continuous φ) {a b : ℝ} (ha : 0 < a)
    (hs : Function.support φ ⊆ Set.Icc a b) :
    MemLp (PoincareSeries.series χ n φ) 2 (volume.restrict (gamma0Domain q)) := by
  have hc := PoincareSeries.continuous_series χ n φ ha (zero_below_support hs) hφ
  apply (memLp_two_iff_integrable_sq_norm hc.aestronglyMeasurable).mpr
  have hi := (poincare_inner_product_unfolding χ n n φ φ hφ hφ ha ha hs hs).1.norm
  simpa only [norm_mul, norm_conj, ← pow_two] using hi

/-- Conjugating the negative Fourier phase produces the positive seed phase. -/
theorem conj_phase_neg (x : ℝ) : starRingEnd ℂ (phase (-x)) = phase x := by
  simp [phase, ← Complex.exp_conj, mul_assoc, map_ofNat]

/-- Exact Fourier orientation in the unfolded inner product. -/
theorem unfolded_fourier {q : ℕ} (χ : DirichletCharacter ℂ q) (n m : ℤ)
    (φ ψ : ℝ → ℂ) (y : ℝ) (hy : 0 < y) :
    (∫ x : ℝ in 0..1, coordinateSeedPair n φ (PoincareSeries.series χ m ψ) x y) =
      φ y / (y : ℂ)^2 * starRingEnd ℂ (fourierCoefficient χ n m ψ y hy) := by
  rw [fourierCoefficient, ← intervalIntegral.intervalIntegral_conj,
    ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro x _
  dsimp only
  rw [coordinateSeedPair_at_point _ _ _ _ _ hy, map_mul, neg_mul, conj_phase_neg]
  simp only [phase, ofReal_mul, ofReal_intCast]
  dsimp [point]
  ring_nf

/-- The actual double-real kernel including the hyperbolic density. -/
def gramKernel (n m : ℤ) (φ ψ : ℝ → ℂ) (C y v : ℝ) : ℂ :=
  φ y * starRingEnd ℂ (kernel n m ψ C y v) / (y : ℂ)^2

/-- A single finite set of moduli works at every height in the first seed's support. -/
def cutoff (q : ℕ) [NeZero q] (a c : ℝ) (ha : 0 < a) (hc : 0 < c) : Finset ℕ+ :=
  (finite_modulus_cutoff q hc ha).toFinset

theorem mem_cutoff {q : ℕ} [NeZero q] {a c : ℝ} (ha : 0 < a) (hc : 0 < c)
    (r : ℕ+) : r ∈ cutoff q a c ha hc ↔ ((q*(r : ℕ) : ℕ) : ℝ)^2*a ≤ 1/c := by
  simp [cutoff]

theorem gramKernel_zero_large (n m : ℤ) (φ ψ : ℝ → ℂ) {a b c C y : ℝ}
    (ha : 0 < a) (hc : 0 < c) (hφs : Function.support φ ⊆ Set.Icc a b)
    (hψs : ∀ t < c, ψ t = 0) (hC : C ≠ 0) (hlarge : 1/c < C^2*a) (v : ℝ) :
    gramKernel n m φ ψ C y v = 0 := by
  by_cases hφ : φ y = 0
  · simp [gramKernel,hφ]
  have hay := (hφs hφ).1
  have hy := ha.trans_le hay
  have hz := kernel_eq_zero_of_large_modulus n m ψ hc hψs hC hy
    (hlarge.trans_le (mul_le_mul_of_nonneg_left hay (sq_nonneg C))) v
  simp [gramKernel,hz]

/-- Positive-height clipping is harmless because the first seed vanishes below a. -/
theorem gramKernel_eq_clipped (n m : ℤ) (φ ψ : ℝ → ℂ) {a b : ℝ}
    (hs : Function.support φ ⊆ Set.Icc a b) (C y v : ℝ) :
    gramKernel n m φ ψ C y v =
      φ y * starRingEnd ℂ (kernel n m ψ C (max a y) v) / ((max a y : ℝ) : ℂ)^2 := by
  by_cases hy : a ≤ y
  · simp [max_eq_right hy,gramKernel]
  · simp [gramKernel,zero_below_support hs y (lt_of_not_ge hy)]

theorem continuous_gramKernel (n m : ℤ) (φ ψ : ℝ → ℂ)
    (hφ : Continuous φ) (hψ : Continuous ψ) {a b C : ℝ} (ha : 0 < a)
    (hs : Function.support φ ⊆ Set.Icc a b) (hC : C ≠ 0) :
    Continuous (fun p : ℝ × ℝ => gramKernel n m φ ψ C p.1 p.2) := by
  simp_rw [gramKernel_eq_clipped n m φ ψ hs]
  have hy : ∀ p : ℝ × ℝ, 0 < max a p.1 := fun p => ha.trans_le (le_max_left _ _)
  have hd : ∀ p : ℝ × ℝ, C^2*(p.2^2+(max a p.1)^2) ≠ 0 :=
    fun p => (kernel_denominator_pos hC (hy p) p.2).ne'
  have hden : ∀ p : ℝ × ℝ, ((max a p.1 : ℝ) : ℂ)^2 ≠ 0 := by
    intro p
    exact pow_ne_zero _ (by exact_mod_cast (hy p).ne')
  unfold kernel
  apply Continuous.div _ (by fun_prop) hden
  apply (hφ.comp continuous_fst).mul
  apply Complex.continuous_conj.comp
  apply Continuous.mul
  · apply continuous_phase.comp
    apply Continuous.sub (by fun_prop)
    exact Continuous.div (by fun_prop) (by fun_prop) hd
  · apply hψ.comp
    exact Continuous.div (by fun_prop) (by fun_prop) hd

/-- Both real variables are confined to one explicit compact rectangle. -/
theorem hasCompactSupport_gramKernel (n m : ℤ) (φ ψ : ℝ → ℂ)
    {a b c C : ℝ} (ha : 0 < a) (hc : 0 < c)
    (hφs : Function.support φ ⊆ Set.Icc a b) (hψs : ∀ t < c, ψ t = 0)
    (hC : C ≠ 0) :
    HasCompactSupport (fun p : ℝ × ℝ => gramKernel n m φ ψ C p.1 p.2) := by
  let B := max 0 b / (c*C^2) + 1
  apply HasCompactSupport.of_support_subset_isCompact
    (isCompact_Icc.prod (show IsCompact (Set.Icc (-B) B) from isCompact_Icc))
  intro p hp
  have hφ : φ p.1 ≠ 0 := by
    intro hz
    exact hp (by simp [gramKernel,hz])
  have hk : kernel n m ψ C p.1 p.2 ≠ 0 := by
    intro hz
    exact hp (by simp [gramKernel,hz])
  have hab := hφs hφ
  have hb := kernel_support_square_bound n m ψ hc hψs hC (ha.trans_le hab.1) hk
  have hden : 0 < c*C^2 := mul_pos hc (sq_pos_of_ne_zero hC)
  have hb' : p.2^2 ≤ max 0 b / (c*C^2) :=
    hb.trans ((div_le_div_iff_of_pos_right hden).mpr (hab.2.trans (le_max_right _ _)))
  have hnon : 0 ≤ max 0 b / (c*C^2) := div_nonneg (le_max_left _ _) hden.le
  have hv : |p.2| ≤ B := by
    dsimp [B]
    nlinarith [sq_nonneg (|p.2|-1),sq_abs p.2]
  exact ⟨hab,abs_le.mp hv⟩

/-- Absolute integrability justifies both real integrations and all later finite swaps. -/
theorem integrable_gramKernel (n m : ℤ) (φ ψ : ℝ → ℂ)
    (hφ : Continuous φ) (hψ : Continuous ψ) {a b c C : ℝ} (ha : 0 < a) (hc : 0 < c)
    (hφs : Function.support φ ⊆ Set.Icc a b) (hψs : ∀ t < c, ψ t = 0) (hC : C ≠ 0) :
    Integrable (fun p : ℝ × ℝ => gramKernel n m φ ψ C p.1 p.2) :=
  (continuous_gramKernel n m φ ψ hφ hψ ha hφs hC).integrable_of_hasCompactSupport
    (hasCompactSupport_gramKernel n m φ ψ ha hc hφs hψs hC)

theorem integrable_gramKernel_integral (n m : ℤ) (φ ψ : ℝ → ℂ)
    (hφ : Continuous φ) (hψ : Continuous ψ) {a b c C : ℝ} (ha : 0 < a) (hc : 0 < c)
    (hφs : Function.support φ ⊆ Set.Icc a b) (hψs : ∀ t < c, ψ t = 0) (hC : C ≠ 0) :
    Integrable (fun y : ℝ => ∫ v : ℝ, gramKernel n m φ ψ C y v) :=
  (integrable_gramKernel n m φ ψ hφ hψ ha hc hφs hψs hC).integral_prod_left

/-- Fubini for the actual double-real kernel on the positive-height region. -/
theorem gramKernel_fubini (n m : ℤ) (φ ψ : ℝ → ℂ)
    (hφ : Continuous φ) (hψ : Continuous ψ) {a b c C : ℝ} (ha : 0 < a) (hc : 0 < c)
    (hφs : Function.support φ ⊆ Set.Icc a b) (hψs : ∀ t < c, ψ t = 0) (hC : C ≠ 0) :
    (∫ y in Set.Ioi (0 : ℝ), ∫ v : ℝ, gramKernel n m φ ψ C y v) =
      ∫ v : ℝ, ∫ y in Set.Ioi (0 : ℝ), gramKernel n m φ ψ C y v := by
  apply integral_integral_swap
  exact (integrable_gramKernel n m φ ψ hφ hψ ha hc hφs hψs hC).mono_measure
    (Measure.prod_mono Measure.restrict_le_self le_rfl)

/-- This order and conjugation are forced by the actual Fourier calculation. -/
def gramCoefficient {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (n m : ℤ) (r : ℕ+) : ℂ :=
  starRingEnd ℂ (KloostermanPoisson.twistedKloosterman (r := (r : ℕ)) χ
    (n : ZMod (q*(r : ℕ))) (m : ZMod (q*(r : ℕ))))

def diagonalKernel (φ ψ : ℝ → ℂ) (y : ℝ) : ℂ :=
  φ y * starRingEnd ℂ (ψ y) / (y : ℂ)^2

theorem integral_gramKernel (n m : ℤ) (φ ψ : ℝ → ℂ) (C y : ℝ) :
    (∫ v : ℝ, gramKernel n m φ ψ C y v) =
      φ y / (y : ℂ)^2 * starRingEnd ℂ (∫ v : ℝ, kernel n m ψ C y v) := by
  simp_rw [gramKernel, mul_div_right_comm, integral_const_mul, integral_conj]

/-- Uniformly finite Fourier formula on the support of the first seed. -/
theorem finite_fourier_pair {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (n m : ℤ)
    (φ ψ : ℝ → ℂ) (hψ : Continuous ψ) {a b c : ℝ} (ha : 0 < a) (hc : 0 < c)
    (hφs : Function.support φ ⊆ Set.Icc a b) (hψs : ∀ t < c, ψ t = 0)
    (y : ℝ) (hy : 0 < y) :
    φ y / (y : ℂ)^2 * starRingEnd ℂ (fourierCoefficient χ n m ψ y hy) =
      (if n = m then diagonalKernel φ ψ y else 0) +
        ∑ r ∈ cutoff q a c ha hc, gramCoefficient χ n m r *
          ∫ v : ℝ, gramKernel n m φ ψ ((q*(r : ℕ) : ℕ) : ℝ) y v := by
  classical
  by_cases hφ : φ y = 0
  · simp [hφ,diagonalKernel,gramKernel]
  have hay := (hφs hφ).1
  have hsum : (∑' r : ℕ+, KloostermanPoisson.twistedKloosterman (r := (r : ℕ)) χ
      (n : ZMod (q*(r : ℕ))) (m : ZMod (q*(r : ℕ))) *
      ∫ v : ℝ, kernel n m ψ ((q*(r : ℕ) : ℕ) : ℝ) y v) =
      ∑ r ∈ cutoff q a c ha hc, KloostermanPoisson.twistedKloosterman (r := (r : ℕ)) χ
        (n : ZMod (q*(r : ℕ))) (m : ZMod (q*(r : ℕ))) *
        ∫ v : ℝ, kernel n m ψ ((q*(r : ℕ) : ℕ) : ℝ) y v := by
    apply tsum_eq_sum
    intro r hr
    have hlarge : 1/c < ((q*(r : ℕ) : ℕ) : ℝ)^2*y :=
      (lt_of_not_ge ((mem_cutoff ha hc r).not.mp hr)).trans_le
        (mul_le_mul_of_nonneg_left hay (sq_nonneg _))
    have hC : ((q*(r : ℕ) : ℕ) : ℝ) ≠ 0 := by
      exact_mod_cast Nat.mul_ne_zero (NeZero.ne q) r.ne_zero
    have hz : kernel n m ψ ((q*(r : ℕ) : ℕ) : ℝ) y = fun _ => 0 :=
      funext (kernel_eq_zero_of_large_modulus n m ψ hc hψs hC hy hlarge)
    rw [hz]
    simp
  rw [fourier_expansion χ n m ψ hψ hc hψs y hy,hsum,map_add,mul_add]
  congr 1
  · split_ifs <;> simp only [map_zero,mul_zero,diagonalKernel]
    ring
  · rw [map_sum,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro r _
    rw [map_mul,integral_gramKernel]
    dsimp [gramCoefficient]
    ring

theorem integrable_diagonalKernel (φ ψ : ℝ → ℂ) (hφ : Continuous φ) (hψ : Continuous ψ)
    {a b : ℝ} (ha : 0 < a) (hs : Function.support φ ⊆ Set.Icc a b) :
    Integrable (diagonalKernel φ ψ) := by
  have heq : diagonalKernel φ ψ = fun y =>
      φ y * starRingEnd ℂ (ψ y) / ((max a y : ℝ) : ℂ)^2 := by
    funext y
    by_cases hy : a ≤ y
    · simp [diagonalKernel,max_eq_right hy]
    · simp [diagonalKernel,zero_below_support hs y (lt_of_not_ge hy)]
  have hc : Continuous (diagonalKernel φ ψ) := by
    rw [heq]
    apply Continuous.div (by fun_prop) (by fun_prop)
    intro y
    exact pow_ne_zero _ (by exact_mod_cast (ha.trans_le (le_max_left a y)).ne')
  apply hc.integrable_of_hasCompactSupport
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_Icc : IsCompact (Set.Icc a b))
  intro y hy
  apply hs
  intro hz
  exact hy (by simp [diagonalKernel,hz])

/-- Exact geometric Gram formula with a uniform finite positive-modulus sum. -/
theorem gram_finite_expansion {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (n m : ℤ)
    (φ ψ : ℝ → ℂ) (hφ : Continuous φ) (hψ : Continuous ψ)
    {a b c d : ℝ} (ha : 0 < a) (hc : 0 < c)
    (hφs : Function.support φ ⊆ Set.Icc a b) (hψs : Function.support ψ ⊆ Set.Icc c d) :
    gram χ n m φ ψ = (if n = m then ∫ y in Set.Ioi (0 : ℝ), diagonalKernel φ ψ y else 0) +
      ∑ r ∈ cutoff q a c ha hc, gramCoefficient χ n m r *
        ∫ y in Set.Ioi (0 : ℝ), ∫ v : ℝ,
          gramKernel n m φ ψ ((q*(r : ℕ) : ℕ) : ℝ) y v := by
  classical
  have hψzero := zero_below_support hψs
  have hi (r : ℕ+) : IntegrableOn (fun y : ℝ => gramCoefficient χ n m r *
      ∫ v : ℝ, gramKernel n m φ ψ ((q*(r : ℕ) : ℕ) : ℝ) y v) (Set.Ioi 0) := by
    apply Integrable.integrableOn
    apply Integrable.const_mul
    apply integrable_gramKernel_integral n m φ ψ hφ hψ ha hc hφs hψzero
    exact_mod_cast Nat.mul_ne_zero (NeZero.ne q) r.ne_zero
  have hd : IntegrableOn (fun y => if n = m then diagonalKernel φ ψ y else 0) (Set.Ioi 0) := by
    split_ifs
    · exact (integrable_diagonalKernel φ ψ hφ hψ ha hφs).integrableOn
    · exact integrable_zero _ _ _
  rw [gram,(poincare_inner_product_unfolding χ n m φ ψ hφ hψ ha hc hφs hψs).2]
  trans ∫ y in Set.Ioi (0 : ℝ), (if n = m then diagonalKernel φ ψ y else 0) +
    ∑ r ∈ cutoff q a c ha hc, gramCoefficient χ n m r *
      ∫ v : ℝ, gramKernel n m φ ψ ((q*(r : ℕ) : ℕ) : ℝ) y v
  · apply setIntegral_congr_fun measurableSet_Ioi
    intro y hy
    dsimp only
    rw [unfolded_fourier χ n m φ ψ y hy]
    exact finite_fourier_pair χ n m φ ψ hψ ha hc hφs hψzero y hy
  rw [integral_add hd (integrable_finsetSum _ (fun r _ => hi r)),
    integral_finsetSum _ (fun r _ => hi r)]
  simp_rw [integral_const_mul]
  congr 1
  split_ifs <;> simp

/-- The finite cutoff, now indexed by literal positive moduli divisible by q. -/
def levelCutoff (q : ℕ) [NeZero q] (a c : ℝ) (ha : 0 < a) (hc : 0 < c) :
    Finset (LevelModulus q) := (cutoff q a c ha hc).map (levelModulusEquiv q).toEmbedding

theorem mem_levelCutoff {q : ℕ} [NeZero q] {a c : ℝ} (ha : 0 < a) (hc : 0 < c)
    (C : LevelModulus q) : C ∈ levelCutoff q a c ha hc ↔ (C.1 : ℝ)^2*a ≤ 1/c := by
  classical
  constructor
  · intro h
    obtain ⟨r,hr,rfl⟩ := Finset.mem_map.mp h
    exact (mem_cutoff ha hc r).mp hr
  · intro h
    apply Finset.mem_map.mpr
    refine ⟨(levelModulusEquiv q).symm C,?_,(levelModulusEquiv q).apply_symm_apply C⟩
    apply (mem_cutoff ha hc _).mpr
    have he : q * (((levelModulusEquiv q).symm C : ℕ+) : ℕ) = C.1 :=
      congrArg Subtype.val ((levelModulusEquiv q).apply_symm_apply C)
    rw [he]
    exact h

/-- Literal positive-c version; each coefficient is the same existing Kloosterman sum. -/
theorem gram_finite_expansion_level_moduli {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (n m : ℤ) (φ ψ : ℝ → ℂ)
    (hφ : Continuous φ) (hψ : Continuous ψ) {a b c d : ℝ} (ha : 0 < a) (hc : 0 < c)
    (hφs : Function.support φ ⊆ Set.Icc a b) (hψs : Function.support ψ ⊆ Set.Icc c d) :
    gram χ n m φ ψ = (if n = m then ∫ y in Set.Ioi (0 : ℝ), diagonalKernel φ ψ y else 0) +
      ∑ C ∈ levelCutoff q a c ha hc, gramCoefficient χ n m ((levelModulusEquiv q).symm C) *
        ∫ y in Set.Ioi (0 : ℝ), ∫ v : ℝ, gramKernel n m φ ψ (C.1 : ℝ) y v := by
  rw [gram_finite_expansion χ n m φ ψ hφ hψ ha hc hφs hψs,levelCutoff,Finset.sum_map]
  congr 1
  apply Finset.sum_congr rfl
  intro r _
  simp only [Equiv.toEmbedding_apply,Equiv.symm_apply_apply]
  rfl

/-- The convention is Hermitian: exchanging the two entries conjugates the value. -/
theorem gram_hermitian {q : ℕ} (χ : DirichletCharacter ℂ q) (n m : ℤ) (φ ψ : ℝ → ℂ) :
    starRingEnd ℂ (gram χ n m φ ψ) = gram χ m n ψ φ := by
  simp only [gram, ← integral_conj,map_mul,starRingEnd_self_apply]
  congr 1
  funext z
  ring

/-- Finite actual linear combinations of the Poincare series. -/
def finiteSeries {q : ℕ} {ι : Type*} (χ : DirichletCharacter ℂ q) (s : Finset ι)
    (A : ι → ℂ) (n : ι → ℤ) (φ : ι → ℝ → ℂ) (z : UpperHalfPlane) : ℂ :=
  ∑ i ∈ s, A i * PoincareSeries.series χ (n i) (φ i) z

def quadraticForm {q : ℕ} {ι : Type*} (χ : DirichletCharacter ℂ q) (s : Finset ι)
    (A : ι → ℂ) (n : ι → ℤ) (φ : ι → ℝ → ℂ) : ℂ :=
  ∑ i ∈ s, ∑ j ∈ s, A i * starRingEnd ℂ (A j) * gram χ (n i) (n j) (φ i) (φ j)

theorem finiteSeries_memLp_two {q : ℕ} {ι : Type*} (χ : DirichletCharacter ℂ q)
    (s : Finset ι) (A : ι → ℂ) (n : ι → ℤ) (φ : ι → ℝ → ℂ)
    (a b : ι → ℝ) (hφ : ∀ i ∈ s, Continuous (φ i)) (ha : ∀ i ∈ s, 0 < a i)
    (hs : ∀ i ∈ s, Function.support (φ i) ⊆ Set.Icc (a i) (b i)) :
    MemLp (finiteSeries χ s A n φ) 2 (volume.restrict (gamma0Domain q)) := by
  apply memLp_finsetSum
  intro i hi
  exact (series_memLp_two χ (n i) (φ i) (hφ i hi) (ha i hi) (hs i hi)).const_mul (A i)

/-- The squared norm on the right side of the Gram identity is integrable. -/
theorem finiteSeries_norm_sq_integrable {q : ℕ} {ι : Type*} (χ : DirichletCharacter ℂ q)
    (s : Finset ι) (A : ι → ℂ) (n : ι → ℤ) (φ : ι → ℝ → ℂ)
    (a b : ι → ℝ) (hφ : ∀ i ∈ s, Continuous (φ i)) (ha : ∀ i ∈ s, 0 < a i)
    (hs : ∀ i ∈ s, Function.support (φ i) ⊆ Set.Icc (a i) (b i)) :
    IntegrableOn (fun z => ‖finiteSeries χ s A n φ z‖^2) (gamma0Domain q) := by
  have h := finiteSeries_memLp_two χ s A n φ a b hφ ha hs
  exact (memLp_two_iff_integrable_sq_norm h.aestronglyMeasurable).mp h

/-- Pure finite-dimensional Gram algebra, with all integrability premises explicit. -/
theorem integral_finite_gram {X ι : Type*} [MeasurableSpace X] (μ : Measure X)
    (s : Finset ι) (A : ι → ℂ) (f : ι → X → ℂ)
    (hf : ∀ i ∈ s, ∀ j ∈ s, Integrable (fun x => f i x * starRingEnd ℂ (f j x)) μ) :
    (∫ x, (∑ i ∈ s, A i * f i x) * starRingEnd ℂ (∑ i ∈ s, A i * f i x) ∂μ) =
      ∑ i ∈ s, ∑ j ∈ s, A i * starRingEnd ℂ (A j) *
        ∫ x, f i x * starRingEnd ℂ (f j x) ∂μ := by
  have heq (x : X) : (∑ i ∈ s, A i * f i x) * starRingEnd ℂ (∑ i ∈ s, A i * f i x) =
      ∑ i ∈ s, ∑ j ∈ s, (A i * starRingEnd ℂ (A j)) *
        (f i x * starRingEnd ℂ (f j x)) := by
    rw [map_sum,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [map_mul]
    ring
  simp_rw [heq]
  rw [integral_finsetSum s (fun i hi => integrable_finsetSum s
    (fun j hj => (hf i hi j hj).const_mul _))]
  apply Finset.sum_congr rfl
  intro i hi
  rw [integral_finsetSum s (fun j hj => (hf i hi j hj).const_mul _)]
  simp_rw [integral_const_mul]

/-- Exact equality between the Gram quadratic form and the actual squared L2 norm. -/
theorem quadraticForm_eq_integral_norm_sq {q : ℕ} {ι : Type*}
    (χ : DirichletCharacter ℂ q) (s : Finset ι) (A : ι → ℂ) (n : ι → ℤ) (φ : ι → ℝ → ℂ)
    (a b : ι → ℝ) (hφ : ∀ i ∈ s, Continuous (φ i)) (ha : ∀ i ∈ s, 0 < a i)
    (hs : ∀ i ∈ s, Function.support (φ i) ⊆ Set.Icc (a i) (b i)) :
    quadraticForm χ s A n φ =
      ((∫ z in gamma0Domain q, ‖finiteSeries χ s A n φ z‖^2) : ℝ) := by
  have hi : ∀ i ∈ s, ∀ j ∈ s, IntegrableOn (fun z =>
      PoincareSeries.series χ (n i) (φ i) z *
      starRingEnd ℂ (PoincareSeries.series χ (n j) (φ j) z)) (gamma0Domain q) := by
    intro i hi j hj
    exact (poincare_inner_product_unfolding χ (n i) (n j) (φ i) (φ j)
      (hφ i hi) (hφ j hj) (ha i hi) (ha j hj) (hs i hi) (hs j hj)).1
  have heq := integral_finite_gram (volume.restrict (gamma0Domain q)) s A
    (fun i => PoincareSeries.series χ (n i) (φ i)) hi
  change (∑ i ∈ s, ∑ j ∈ s, A i * starRingEnd ℂ (A j) * _) = _
  simp only [gram]
  rw [← heq]
  change (∫ z in gamma0Domain q, finiteSeries χ s A n φ z *
    starRingEnd ℂ (finiteSeries χ s A n φ z)) = _
  simp_rw [Complex.mul_conj',← Complex.ofReal_pow,integral_complex_ofReal]

/-- The finite Gram quadratic form has zero imaginary part and nonnegative real part. -/
theorem quadraticForm_nonnegative {q : ℕ} {ι : Type*}
    (χ : DirichletCharacter ℂ q) (s : Finset ι) (A : ι → ℂ) (n : ι → ℤ) (φ : ι → ℝ → ℂ)
    (a b : ι → ℝ) (hφ : ∀ i ∈ s, Continuous (φ i)) (ha : ∀ i ∈ s, 0 < a i)
    (hs : ∀ i ∈ s, Function.support (φ i) ⊆ Set.Icc (a i) (b i)) :
    (quadraticForm χ s A n φ).im = 0 ∧ 0 ≤ (quadraticForm χ s A n φ).re := by
  rw [quadraticForm_eq_integral_norm_sq χ s A n φ a b hφ ha hs]
  simp only [ofReal_im,ofReal_re,true_and]
  exact integral_nonneg (fun _ => sq_nonneg _)

end DirichletWeylBound.PoincareGram
