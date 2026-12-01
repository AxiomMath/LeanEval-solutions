module

public import LeanEval.DirichletWeyl.WeylBoundDraft.WeightedShortAFEOffDiagonalSeries
public import LeanEval.DirichletWeyl.WeylBoundDraft.AdmissibleShortAssembly
public import LeanEval.DirichletWeyl.WeylBoundDraft.AdmissibleShortHArithmetic

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.WeightedShortAFEOffDiagonalPoisson
open Complex WeightedShortAFERawTerms WeightedAFERawIndex
open scoped ComplexConjugate FourierTransform
variable (T Δ : ℝ) {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)

/-- Literal original arithmetic index at a fixed admissible positive d. -/
def index (d : {d : ℕ+ // d.val.Coprime q}) (n : Fin 3→ℕ+) : EisensteinAFE.CubicIndex q :=
  (d,n 0,n 1,n 2)

omit [NeZero q] in
lemma primal_index (d : {d : ℕ+ // d.val.Coprime q}) (n : Fin 3→ℕ+) :
    primal (index d n)=(d.val,n) := by
  apply Prod.ext
  · rfl
  funext i
  fin_cases i <;> rfl

/-- A genuine dyadic block of the actual spectral arithmetic sum, before Poisson. -/
def block (d : {d : ℕ+ // d.val.Coprime q}) (r : ℕ+) (s : DyadicSeries.Scale) (b : Bool) : ℂ :=
  ∑'n : Fin 3→ℕ+, (DyadicPoisson.value s (UncutPrimalTerms.point n):ℂ)*term T Δ χ b (index d n,r)

lemma sample (hΔ : 1≤Δ) (hDT : Δ≤T) (d : {d : ℕ+ // d.val.Coprime q}) (r : ℕ+)
    (s : DyadicSeries.Scale) (b : Bool) (n : Fin 3→ℕ+) :
    (DyadicPoisson.value s (UncutPrimalTerms.point n):ℂ)*term T Δ χ b (index d n,r)=
      factor b*conj ((DyadicPoisson.value s (UncutPrimalTerms.point n):ℂ)*
        AdmissibleShortPrimal.fixedTerm (r:=r.val) χ b T Δ (d.val,n)) := by
  rw [WeightedShortAFERawTerms.identity T Δ χ hΔ hDT]
  simp only [AdmissibleShortPrimal.term,joint,primal_index,map_mul,Complex.conj_ofReal]
  ring

/-- Actual positive primal samples equal the literal full integer-primal dyadic family. -/
lemma block_primal (hΔ : 1≤Δ) (hDT : Δ≤T) (d : {d : ℕ+ // d.val.Coprime q}) (r : ℕ+)
    (s : DyadicSeries.Scale) (b : Bool) :
    block T Δ χ d r s b=factor b*conj ((PrimalOuterDecay.coefficient d.val.val:ℂ)*
      ∑'m,AdmissibleShortDyadicPoisson.primal (r:=r.val) χ T Δ d.val s b m) := by
  simp only [block,sample T Δ χ hΔ hDT,tsum_mul_left,←conj_tsum]
  simp_rw [AdmissibleShortAssembly.refined_sample,ite_eq_left d.property]
  rw [tsum_mul_left,AdmissibleShortAssembly.positive_sum]

/-- Exact actual NEWshort 3D Poisson; no dyadic identification is assumed. -/
lemma poisson (hΔ : 1≤Δ) (hDT : Δ≤T) (d : {d : ℕ+ // d.val.Coprime q}) (r : ℕ+)
    (s : DyadicSeries.Scale) (b : Bool) :
    block T Δ χ d r s b=factor b*conj ((PrimalOuterDecay.coefficient d.val.val:ℂ)*
      ∑'m,AdmissibleShortDyadicPoisson.term (r:=r.val) χ T Δ d.val s b m) := by
  rw [block_primal T Δ χ hΔ hDT,AdmissibleShortDyadicPoisson.poisson χ T (zero_lt_one.trans_le hΔ) (by positivity)]

/-- All zero-coordinate patterns counted once, and all eight signed positive octants retained. -/
lemma octants (hΔ : 1≤Δ) (hDT : Δ≤T) (d : {d : ℕ+ // d.val.Coprime q}) (r : ℕ+)
    (s : DyadicSeries.Scale) (b : Bool) :
    block T Δ χ d r s b=factor b*conj ((PrimalOuterDecay.coefficient d.val.val:ℂ)*
      ((∑'m,HOctantPoisson.zeroPart (AdmissibleShortDyadicPoisson.term (r:=r.val) χ T Δ d.val s b) m)+
        ∑e : HOctantPoisson.Signs,∑'n : HOctantPoisson.PositiveFrequency,
          AdmissibleShortDyadicPoisson.term (r:=r.val) χ T Δ d.val s b (HOctantPoisson.octant e n))) := by
  rw [poisson T Δ χ hΔ hDT]
  congr 3
  exact HOctantPoisson.tsum_eq_zero_add_octants
    (AdmissibleShortDyadicPoisson.absolute_summability χ T (zero_lt_one.trans_le hΔ) (by positivity) s b).2.of_norm

/-- Exact normalized H/phase/Fourier term; the original external 1/c is already included. -/
lemma term_H (hχ : χ.IsPrimitive) (d : {d : ℕ+ // d.val.Coprime q}) (r : ℕ+)
    (s : DyadicSeries.Scale) (b : Bool) (m : HOctantPoisson.Frequency) :
    AdmissibleShortDyadicPoisson.term (r:=r.val) χ T Δ d.val s b m=
      AdmissibleShortHArithmetic.multiplier χ b/((q:ℂ)*((q*r.val:ℕ):ℂ)^2)*
        (AdmissibleShortHArithmetic.coefficient χ b m r.val*AdmissibleShortHArithmetic.phase (q:=q) (r:=r.val) b m*
          𝓕 (AdmissibleShortDyadicWeight.weight χ T Δ d.val ((q*r.val:ℕ):ℝ) s b)
            (MultidimensionalPoisson.latticePoint 3 (((q*r.val:ℕ):ℝ)⁻¹) m)) :=
  AdmissibleShortHArithmetic.term_eq_H χ hχ b T Δ d.val s m

end DirichletWeylBound.WeightedShortAFEOffDiagonalPoisson
