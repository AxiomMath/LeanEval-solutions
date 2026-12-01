module

public import LeanEval.DirichletWeyl.WeylBoundDraft.WeightedShortAFECoupledTransforms
public import LeanEval.DirichletWeyl.WeylBoundDraft.WeightedAFEKloostermanConjugation
public import LeanEval.DirichletWeyl.WeylBoundDraft.WeightedAFERawIndex
public import LeanEval.DirichletWeyl.WeylBoundDraft.AdmissibleShortModulus

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.WeightedShortAFERawTerms
open Complex CubicAFEIndex WeightedAFERawIndex
open scoped ComplexConjugate
variable (T Δ : ℝ) {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)

/-- NEWshort raw transforms already contain both Bessel sign normalizations. -/
def factor (b : Bool) : ℂ := if b then 2/(Real.pi:ℂ) else 1/(Real.pi:ℂ)

/-- Literal factor-four even-trace arithmetic/modulus offdiagonal summand. -/
def term (b : Bool) (u : EisensteinAFE.CubicIndex q×ℕ+) : ℂ :=
  2*WeightedShortAFEGeometry.twist χ u.1*
    (if b then WeightedShortAFEGeometry.minusTerm T Δ χ u.1 u.2
     else WeightedShortAFEGeometry.plusTerm T Δ χ u.1 u.2)/(denominator u.1:ℂ)

lemma argument_pos (p : EisensteinAFE.CubicIndex q) (r : ℕ+) :
    0<4*Real.pi*Real.sqrt ((right p:ℝ)*left p)/((q*r.val:ℕ):ℝ) := by
  have hq := NeZero.pos q
  have hn := right_pos p
  have hm := left_pos p
  positivity

lemma plus (p : EisensteinAFE.CubicIndex q) (r : ℕ+) :
    term T Δ χ false (p,r)=factor false*conj (AdmissibleShortPrimal.term χ false T Δ (joint (p,r))) := by
  have hs := second p
  change CoupledPoissonWeight.secondVariable q (p.1.val:ℝ) (UncutPrimalTerms.point (primal p).2)=secondArgument p at hs
  have hc := WeightedAFEKloostermanConjugation.plus χ p r
  change WeightedShortAFEGeometry.twist χ p*PoincareGram.gramCoefficient χ (right p:ℤ) (left p:ℤ) r=_ at hc
  have hr := WeightedShortAFECoupledTransforms.plus_real T Δ χ p (argument_pos p r)
  simp only [AdmissibleShortPrimal.term,joint,AdmissibleShortPrimal.fixedTerm,primal,
    ite_eq_left p.1.property,Bool.false_eq_true,ite_false]
  change term T Δ χ false (p,r)=factor false*conj
    ((PrimalOuterDecay.coefficient p.1.val.val:ℂ)*
      (KloostermanPoisson.weightPlus (r:=r.val) χ (KloostermanPoisson.frequencyVector (UncutPrimalTerms.integerPoint (primal p).2))*
       AdmissibleShortPrimal.spatial χ false T Δ p.1.val ((q*r.val:ℕ):ℝ) (primal p).2/((q*r.val:ℕ):ℂ)))
  rw [integer_primal]
  simp only [AdmissibleShortPrimal.spatial,first,hs,bessel,map_mul,map_div₀,
    Complex.conj_ofReal,map_natCast,hr]
  rw [←hc]
  simp only [term,factor,Bool.false_eq_true,ite_false,WeightedShortAFEGeometry.plusTerm,
    WeightedShortAFECoupledTransforms.plus_identity,PrimalOuterDecay.coefficient,
    Complex.ofReal_mul,Complex.ofReal_div,Complex.ofReal_ofNat,Complex.ofReal_one,denominator_primal,show (primal p).1=p.1.val from rfl]
  ring

lemma minus (hΔ : 1≤Δ) (hDT : Δ≤T) (p : EisensteinAFE.CubicIndex q) (r : ℕ+) :
    term T Δ χ true (p,r)=factor true*conj (AdmissibleShortPrimal.term χ true T Δ (joint (p,r))) := by
  have hs := second p
  change CoupledPoissonWeight.secondVariable q (p.1.val:ℝ) (UncutPrimalTerms.point (primal p).2)=secondArgument p at hs
  have hc := WeightedAFEKloostermanConjugation.minus χ p r
  change WeightedShortAFEGeometry.twist χ p*PoincareGram.gramCoefficient χ (right p:ℤ) (-(left p:ℤ)) r=_ at hc
  have hr := WeightedShortAFECoupledTransforms.minus_real T Δ χ p
    (4*Real.pi*Real.sqrt ((right p:ℝ)*left p)/((q*r.val:ℕ):ℝ))
  simp only [AdmissibleShortPrimal.term,joint,AdmissibleShortPrimal.fixedTerm,primal,ite_eq_left p.1.property,ite_true]
  change term T Δ χ true (p,r)=factor true*conj
    ((PrimalOuterDecay.coefficient p.1.val.val:ℂ)*
      (KloostermanPoisson.weightMinus (r:=r.val) χ (KloostermanPoisson.frequencyVector (UncutPrimalTerms.integerPoint (primal p).2))*
       AdmissibleShortPrimal.spatial χ true T Δ p.1.val ((q*r.val:ℕ):ℝ) (primal p).2/((q*r.val:ℕ):ℂ)))
  rw [integer_primal]
  simp only [AdmissibleShortPrimal.spatial,first,hs,bessel,map_mul,map_div₀,Complex.conj_ofReal,map_natCast,hr]
  rw [←hc]
  simp only [term,factor,ite_true,WeightedShortAFEGeometry.minusTerm,
    WeightedShortAFECoupledTransforms.minus_identity T Δ χ hΔ hDT p (argument_pos p r),
    PrimalOuterDecay.coefficient,Complex.ofReal_mul,Complex.ofReal_div,Complex.ofReal_ofNat,Complex.ofReal_one,denominator_primal,show (primal p).1=p.1.val from rfl]
  ring

lemma identity (hΔ : 1≤Δ) (hDT : Δ≤T) (b : Bool) (u : EisensteinAFE.CubicIndex q×ℕ+) :
    term T Δ χ b u=factor b*conj (AdmissibleShortPrimal.term χ b T Δ (joint u)) := by
  cases b
  · exact plus T Δ χ u.1 u.2
  · exact minus T Δ χ hΔ hDT u.1 u.2

end DirichletWeylBound.WeightedShortAFERawTerms
