module

public import LeanEval.DirichletWeyl.WeylBoundDraft.CompactCoupledWeight
public import LeanEval.DirichletWeyl.WeylBoundDraft.DyadicSeries

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.DyadicPoisson

open Complex MeasureTheory Set CoupledPoissonWeight CoupledPoissonDomination
open CompactCoupledWeight MultidimensionalPoisson KloostermanPoisson
open scoped Topology ContDiff FourierTransform

/-- Exactly the partition weight used by the absolutely convergent cubic dyadic decomposition. -/
def value (n : DyadicSeries.Scale) (x : Space) : ℝ := DyadicSeries.weight (fun i => x i) n

def indices (n : DyadicSeries.Scale) : Fin 3 → ℕ := ![n.1.1,n.1.2,n.2]

def scales (n : DyadicSeries.Scale) (i : Fin 3) : ℝ := 2^(indices n i)

theorem scales_pos (n : DyadicSeries.Scale) (i : Fin 3) : 0 < scales n i := by
  unfold scales
  positivity

theorem contDiff_value (n : DyadicSeries.Scale) : ContDiff ℝ ∞ (value n) :=
  (((DyadicPartition.contDiff_piece n.1.1).comp (contDiff_coordinate 0)).mul
    ((DyadicPartition.contDiff_piece n.1.2).comp (contDiff_coordinate 1))).mul
      ((DyadicPartition.contDiff_piece n.2).comp (contDiff_coordinate 2))

theorem value_support (n : DyadicSeries.Scale) {x : Space} (hx : value n x ≠ 0) (i : Fin 3) :
    scales n i/2 ≤ x i ∧ x i ≤ 2*scales n i := by
  have hparts := mul_ne_zero_iff.mp hx
  have hfirst := mul_ne_zero_iff.mp hparts.1
  fin_cases i
  · exact DyadicPartition.piece_support _ _ hfirst.1
  · exact DyadicPartition.piece_support _ _ hfirst.2
  · exact DyadicPartition.piece_support _ _ hparts.2

def supportBox (n : DyadicSeries.Scale) : Set Space :=
  {x | ∀ i, x i ∈ Icc (scales n i/2) (2*scales n i)}

theorem isCompact_supportBox (n : DyadicSeries.Scale) : IsCompact (supportBox n) := by
  have h : IsCompact {x : Fin 3 → ℝ | ∀ i, x i ∈ Icc (scales n i/2) (2*scales n i)} :=
    isCompact_pi_infinite (fun _ => isCompact_Icc)
  have he : supportBox n = WithLp.toLp 2 ''
      {x : Fin 3 → ℝ | ∀ i, x i ∈ Icc (scales n i/2) (2*scales n i)} := by
    ext x
    constructor
    · intro hx; exact ⟨x.ofLp,hx,rfl⟩
    · rintro ⟨y,hy,rfl⟩; exact hy
  rw [he]
  exact h.image (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ))

theorem hasCompactSupport_value (n : DyadicSeries.Scale) : HasCompactSupport (value n) :=
  HasCompactSupport.of_support_subset_isCompact (isCompact_supportBox n) (fun _ hx i => value_support n hx i)

/-- A proved admissible cutoff; these functions really form the dyadic partition. -/
def cutoff (n : DyadicSeries.Scale) : CompactCoupledWeight.Cutoff where
  value := value n
  smooth := contDiff_value n
  compact := hasCompactSupport_value n
  lower := fun i => scales n i/2
  lower_pos := fun i => div_pos (scales_pos n i) (by norm_num)
  support_lower := fun _ hx i => (value_support n hx i).1

theorem tsum_value (x : Space) (hx : ∀ i, 1 ≤ x i) : ∑' n, value n x = 1 :=
  DyadicSeries.tsum_weight (fun i => x i) hx

/-- The actual integrated plus weight at the exact cubic dyadic scale. -/
def plus {q : ℕ} (χ : DirichletCharacter ℂ q) (T d c : ℝ) (n : DyadicSeries.Scale) : Space → ℂ :=
  CompactCoupledWeight.integrated (cutoff n) χ T d c plusKernel

def minus {q : ℕ} (χ : DirichletCharacter ℂ q) (T d c : ℝ) (n : DyadicSeries.Scale) : Space → ℂ :=
  CompactCoupledWeight.integrated (cutoff n) χ T d c minusKernel

def plusSchwartz {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) {T d c : ℝ}
    (hT : 0 < T) (hd : 0 < d) (hc : 0 < c) (n : DyadicSeries.Scale) : SchwartzMap Space ℂ :=
  CompactCoupledWeight.schwartz (cutoff n) χ hT hd hc plusKernel contDiffOn_plusKernel
    (fun _ hx => measurable_plusKernel hx) (fun _ ha => expJetsOn_plusKernel ha)

def minusSchwartz {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) {T d c : ℝ}
    (hT : 0 < T) (hd : 0 < d) (hc : 0 < c) (n : DyadicSeries.Scale) : SchwartzMap Space ℂ :=
  CompactCoupledWeight.schwartz (cutoff n) χ hT hd hc minusKernel contDiffOn_minusKernel
    (fun _ hx => measurable_minusKernel hx) (fun _ ha => expJetsOn_minusKernel ha)

theorem integrable_plus {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) {T d c : ℝ}
    (hT : 0 < T) (hd : 0 < d) (hc : 0 < c) (n : DyadicSeries.Scale) (x : Space) :
    Integrable (fun t => CompactCoupledWeight.integrand (cutoff n) χ T d c plusKernel t x) :=
  CompactCoupledWeight.integrable_integrand (cutoff n) χ hT hd hc plusKernel contDiffOn_plusKernel
    (fun _ hx => measurable_plusKernel hx) (fun _ ha => expJetsOn_plusKernel ha) x

theorem integrable_minus {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) {T d c : ℝ}
    (hT : 0 < T) (hd : 0 < d) (hc : 0 < c) (n : DyadicSeries.Scale) (x : Space) :
    Integrable (fun t => CompactCoupledWeight.integrand (cutoff n) χ T d c minusKernel t x) :=
  CompactCoupledWeight.integrable_integrand (cutoff n) χ hT hd hc minusKernel contDiffOn_minusKernel
    (fun _ hx => measurable_minusKernel hx) (fun _ ha => expJetsOn_minusKernel ha) x

/-- Exact Poisson for the dyadically partitioned, genuinely integrated plus kernel. -/
theorem poisson_plus {q r : ℕ} [NeZero q] [NeZero r] (χ : DirichletCharacter ℂ q)
    {T d : ℝ} (hT : 0 < T) (hd : 0 < d) (n : DyadicSeries.Scale) :
    (∑' m : Fin 3 → ℤ, weightPlus (r := r) χ (frequencyVector m) *
      plus χ T d ((q*r : ℕ) : ℝ) n (latticePoint 3 1 m)) =
    ∑' m : Fin 3 → ℤ, CompleteCharacterSum.completeSum χ (m 0 : ZMod (q*r)) (m 1) (m 2) *
      𝓕 (plus χ T d ((q*r : ℕ) : ℝ) n) (latticePoint 3 (((q*r : ℕ) : ℝ)⁻¹) m) :=
  KloostermanPoisson.poisson_plus χ (plusSchwartz χ hT hd
    (show (0 : ℝ) < (q*r : ℕ) by exact_mod_cast NeZero.pos (q*r)) n)

/-- Exact negative-sign formula, including chi(-1) and negation of the first frequency. -/
theorem poisson_minus {q r : ℕ} [NeZero q] [NeZero r] (χ : DirichletCharacter ℂ q)
    {T d : ℝ} (hT : 0 < T) (hd : 0 < d) (n : DyadicSeries.Scale) :
    (∑' m : Fin 3 → ℤ, weightMinus (r := r) χ (frequencyVector m) *
      minus χ T d ((q*r : ℕ) : ℝ) n (latticePoint 3 1 m)) =
    ∑' m : Fin 3 → ℤ, (χ (-1)*CompleteCharacterSum.completeSum χ (-(m 0 : ZMod (q*r))) (m 1) (m 2)) *
      𝓕 (minus χ T d ((q*r : ℕ) : ℝ) n) (latticePoint 3 (((q*r : ℕ) : ℝ)⁻¹) m) :=
  KloostermanPoisson.poisson_minus χ (minusSchwartz χ hT hd
    (show (0 : ℝ) < (q*r : ℕ) by exact_mod_cast NeZero.pos (q*r)) n)

theorem absolute_summability_plus {q r : ℕ} [NeZero q] [NeZero r] (χ : DirichletCharacter ℂ q)
    {T d : ℝ} (hT : 0 < T) (hd : 0 < d) (n : DyadicSeries.Scale) :
    Summable (fun m : Fin 3 → ℤ => ‖weightPlus (r := r) χ (frequencyVector m) *
      plus χ T d ((q*r : ℕ) : ℝ) n (latticePoint 3 1 m)‖) ∧
    Summable (fun m : Fin 3 → ℤ => ‖CompleteCharacterSum.completeSum χ (m 0 : ZMod (q*r)) (m 1) (m 2) *
      𝓕 (plus χ T d ((q*r : ℕ) : ℝ) n) (latticePoint 3 (((q*r : ℕ) : ℝ)⁻¹) m)‖) := by
  let f := plusSchwartz χ hT hd (show (0 : ℝ) < (q*r : ℕ) by exact_mod_cast NeZero.pos (q*r)) n
  exact ⟨(summable_primal_plus χ f).norm,(summable_dual_plus χ f).norm⟩

theorem absolute_summability_minus {q r : ℕ} [NeZero q] [NeZero r] (χ : DirichletCharacter ℂ q)
    {T d : ℝ} (hT : 0 < T) (hd : 0 < d) (n : DyadicSeries.Scale) :
    Summable (fun m : Fin 3 → ℤ => ‖weightMinus (r := r) χ (frequencyVector m) *
      minus χ T d ((q*r : ℕ) : ℝ) n (latticePoint 3 1 m)‖) ∧
    Summable (fun m : Fin 3 → ℤ => ‖(χ (-1)*CompleteCharacterSum.completeSum χ (-(m 0 : ZMod (q*r))) (m 1) (m 2)) *
      𝓕 (minus χ T d ((q*r : ℕ) : ℝ) n) (latticePoint 3 (((q*r : ℕ) : ℝ)⁻¹) m)‖) := by
  let f := minusSchwartz χ hT hd (show (0 : ℝ) < (q*r : ℕ) by exact_mod_cast NeZero.pos (q*r)) n
  exact ⟨(summable_primal_minus χ f).norm,(summable_dual_minus χ f).norm⟩

end DirichletWeylBound.DyadicPoisson
