module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AdmissibleShortDyadicWeight
public import LeanEval.DirichletWeyl.WeylBoundDraft.HOctantPoisson
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Algebra.Order.Floor.Ring

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.AdmissibleShortDyadicPoisson
open Complex MeasureTheory Set CoupledPoissonWeight MultidimensionalPoisson KloostermanPoisson
open AdmissibleShortDyadicWeight HOctantPoisson
open scoped FourierTransform

/-- Literal original sign coefficient on the primal residue vector. -/
def primalCoefficient {q r : ℕ} [NeZero q] [NeZero r] (χ : DirichletCharacter ℂ q)
    (b : Bool) (m : Frequency) : ℂ :=
  if b then weightMinus (r := r) χ (frequencyVector m) else weightPlus (r := r) χ (frequencyVector m)

/-- Literal normalized complete character sum, retaining the reflected first frequency. -/
def dualCoefficient {q r : ℕ} [NeZero q] [NeZero r] (χ : DirichletCharacter ℂ q)
    (b : Bool) (m : Frequency) : ℂ :=
  if b then χ (-1)*CompleteCharacterSum.completeSum χ (-(m 0 : ZMod (q*r))) (m 1) (m 2)
  else CompleteCharacterSum.completeSum χ (m 0 : ZMod (q*r)) (m 1) (m 2)

def primal {q r : ℕ} [NeZero q] [NeZero r] (χ : DirichletCharacter ℂ q)
    (T Δ d : ℝ) (n : DyadicSeries.Scale) (b : Bool) (m : Frequency) : ℂ :=
  (primalCoefficient (r := r) χ b m*weight χ T Δ d ((q*r : ℕ) : ℝ) n b (latticePoint 3 1 m))/((q*r : ℕ) : ℂ)

/-- Actual short Fourier term, including the external reciprocal modulus. -/
def term {q r : ℕ} [NeZero q] [NeZero r] (χ : DirichletCharacter ℂ q)
    (T Δ d : ℝ) (n : DyadicSeries.Scale) (b : Bool) (m : Frequency) : ℂ :=
  (dualCoefficient (r := r) χ b m*𝓕 (weight χ T Δ d ((q*r : ℕ) : ℝ) n b)
    (latticePoint 3 (((q*r : ℕ) : ℝ)⁻¹) m))/((q*r : ℕ) : ℂ)

/-- Both complete primal and Fourier lattice sums converge absolutely at fixed parameters. -/
theorem absolute_summability {q r : ℕ} [NeZero q] [NeZero r] (χ : DirichletCharacter ℂ q)
    (T : ℝ) {Δ d : ℝ} (hΔ : 0 < Δ) (hd : 0 < d) (n : DyadicSeries.Scale) (b : Bool) :
    Summable (fun m => ‖primal (r := r) χ T Δ d n b m‖) ∧
      Summable (fun m => ‖term (r := r) χ T Δ d n b m‖) := by
  have hc : (0 : ℝ) < (q*r : ℕ) := by exact_mod_cast NeZero.pos (q*r)
  let f := schwartz χ T hΔ hd hc n b
  cases b
  · exact ⟨((summable_primal_plus χ f).div_const _).norm,((summable_dual_plus χ f).div_const _).norm⟩
  · exact ⟨((summable_primal_minus χ f).div_const _).norm,((summable_dual_minus χ f).div_const _).norm⟩

/-- Exact short dyadic Poisson for each original sign, before any frequency omission. -/
theorem poisson {q r : ℕ} [NeZero q] [NeZero r] (χ : DirichletCharacter ℂ q)
    (T : ℝ) {Δ d : ℝ} (hΔ : 0 < Δ) (hd : 0 < d) (n : DyadicSeries.Scale) (b : Bool) :
    (∑' m, primal (r := r) χ T Δ d n b m) = ∑' m, term (r := r) χ T Δ d n b m := by
  have hc : (0 : ℝ) < (q*r : ℕ) := by exact_mod_cast NeZero.pos (q*r)
  let f := schwartz χ T hΔ hd hc n b
  simp only [primal,term,tsum_div_const]
  congr 1
  cases b
  · exact KloostermanPoisson.poisson_plus χ f
  · exact KloostermanPoisson.poisson_minus χ f

/-- Finite integer window containing precisely the support box of the spatial dyadic weight. -/
def primalWindow (n : DyadicSeries.Scale) : Finset Frequency :=
  Fintype.piFinset (fun i => Finset.Icc ⌈DyadicPoisson.scales n i/2⌉ ⌊2*DyadicPoisson.scales n i⌋)

lemma mem_primalWindow (n : DyadicSeries.Scale) (m : Frequency) :
    m ∈ primalWindow n ↔ ∀ i, (m i : ℝ) ∈ Icc (DyadicPoisson.scales n i/2) (2*DyadicPoisson.scales n i) := by
  simp only [primalWindow,Fintype.mem_piFinset,Finset.mem_Icc,Set.mem_Icc,Int.ceil_le,Int.le_floor]

lemma primal_eq_zero_off {q r : ℕ} [NeZero q] [NeZero r] (χ : DirichletCharacter ℂ q)
    (T Δ d : ℝ) (n : DyadicSeries.Scale) (b : Bool) {m : Frequency} (hm : m ∉ primalWindow n) :
    primal (r := r) χ T Δ d n b m=0 := by
  have hw : weight χ T Δ d ((q*r : ℕ) : ℝ) n b (latticePoint 3 1 m)=0 := by
    by_contra hn
    apply hm
    rw [mem_primalWindow]
    have hs := support_subset χ T Δ d ((q*r : ℕ) : ℝ) n b hn
    intro i
    simpa only [latticePoint_apply,one_mul] using hs i
  simp only [primal,hw,mul_zero,zero_div]

/-- The full short primal sum is genuinely finite; the dual retains its entire lattice. -/
theorem finite_poisson {q r : ℕ} [NeZero q] [NeZero r] (χ : DirichletCharacter ℂ q)
    (T : ℝ) {Δ d : ℝ} (hΔ : 0 < Δ) (hd : 0 < d) (n : DyadicSeries.Scale) (b : Bool) :
    (∑ m ∈ primalWindow n, primal (r := r) χ T Δ d n b m) = ∑' m, term (r := r) χ T Δ d n b m := by
  rw [← poisson χ T hΔ hd n b]
  symm
  exact tsum_eq_sum (fun m hm => primal_eq_zero_off χ T Δ d n b hm)

/-- All zero-coordinate patterns, their overlaps, and the origin remain in the zero part. -/
theorem finite_poisson_octants {q r : ℕ} [NeZero q] [NeZero r] (χ : DirichletCharacter ℂ q)
    (T : ℝ) {Δ d : ℝ} (hΔ : 0 < Δ) (hd : 0 < d) (n : DyadicSeries.Scale) (b : Bool) :
    (∑ m ∈ primalWindow n, primal (r := r) χ T Δ d n b m) =
      (∑' m, zeroPart (term (r := r) χ T Δ d n b) m)+
        ∑ e : Signs, ∑' k : PositiveFrequency, term (r := r) χ T Δ d n b (octant e k) := by
  rw [finite_poisson χ T hΔ hd n b]
  exact tsum_eq_zero_add_octants (absolute_summability χ T hΔ hd n b).2.of_norm

lemma absolute_octants {q r : ℕ} [NeZero q] [NeZero r] (χ : DirichletCharacter ℂ q)
    (T : ℝ) {Δ d : ℝ} (hΔ : 0 < Δ) (hd : 0 < d) (n : DyadicSeries.Scale) (b : Bool) (e : Signs) :
    Summable (fun k : PositiveFrequency => ‖term (r := r) χ T Δ d n b (octant e k)‖) :=
  (absolute_summability χ T hΔ hd n b).2.comp_injective (octant_injective e)

/-- Positive complementary moduli are represented by ℕ+, so c=q*r is always nonzero. -/
def positiveTerm {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (T Δ d : ℝ) (n : DyadicSeries.Scale) (b : Bool) (r : ℕ+) (m : Frequency) : ℂ :=
  letI : NeZero r.val := ⟨r.ne_zero⟩
  term (r := r.val) χ T Δ d n b m

lemma absolute_positive {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (T : ℝ) {Δ d : ℝ} (hΔ : 0 < Δ) (hd : 0 < d) (n : DyadicSeries.Scale) (b : Bool) (r : ℕ+) :
    Summable (fun m => ‖positiveTerm χ T Δ d n b r m‖) := by
  let : NeZero r.val := ⟨r.ne_zero⟩
  exact (absolute_summability (r := r.val) χ T hΔ hd n b).2

end DirichletWeylBound.AdmissibleShortDyadicPoisson
