module

public import LeanEval.DirichletWeyl.WeylBoundDraft.WeightedAFECoupledTransforms
public import LeanEval.DirichletWeyl.WeylBoundDraft.WeightedAFEKloostermanConjugation
public import LeanEval.DirichletWeyl.WeylBoundDraft.WeightedAFERawIndex
public import LeanEval.DirichletWeyl.WeylBoundDraft.UncutModulusDecay

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.WeightedAFERawTerms
open Complex CubicAFEIndex WeightedAFERawIndex
open scoped ComplexConjugate
variable (T : ℝ) {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)

/-- The two spectral constants, before their conjugated raw Eq4.6 series. -/
def factor (b : Bool) : ℂ := if b then 4/(Real.pi:ℂ)^2 else -2*I/(Real.pi:ℂ)

/-- Literal full-trace offdiagonal summand on arithmetic/modulus pairs. -/
def term (b : Bool) (u : EisensteinAFE.CubicIndex q×ℕ+) : ℂ :=
  2*WeightedAFEGeometry.twist χ u.1*
    (if b then WeightedAFEGeometry.minusTerm T χ u.1 u.2
     else WeightedAFEGeometry.plusTerm T χ u.1 u.2)/(denominator u.1:ℂ)

lemma argument_pos (p : EisensteinAFE.CubicIndex q) (r : ℕ+) :
    0<4*Real.pi*Real.sqrt ((right p:ℝ)*left p)/((q*r.val:ℕ):ℝ) := by
  have hq := NeZero.pos q
  have hn := right_pos p
  have hm := left_pos p
  positivity

lemma plus (p : EisensteinAFE.CubicIndex q) (r : ℕ+) :
    term T χ false (p,r)=factor false*conj (UncutModulusDecay.term χ T false (joint (p,r))) := by
  have hs := second p
  change CoupledPoissonWeight.secondVariable q (p.1.val:ℝ) (UncutPrimalTerms.point (primal p).2)=secondArgument p at hs
  have hc := WeightedAFEKloostermanConjugation.plus χ p r
  have hr := WeightedAFECoupledTransforms.plus_real T χ p (argument_pos p r)
  simp only [UncutModulusDecay.term,joint,UncutPrimalTerms.term,primal,
    ite_eq_left p.1.property,Bool.false_eq_true,ite_false] 
  change term T χ false (p,r)=factor false*conj
    ((PrimalOuterDecay.coefficient p.1.val.val:ℂ)*
      (KloostermanPoisson.weightPlus (r:=r.val) χ (KloostermanPoisson.frequencyVector (UncutPrimalTerms.integerPoint (primal p).2))*
       UncutPrimalTerms.plus χ T p.1.val ((q*r.val:ℕ):ℝ) (primal p).2/((q*r.val:ℕ):ℂ)))
  rw [integer_primal]
  simp only [UncutPrimalTerms.plus,first,hs,bessel,map_mul,map_div₀,
    Complex.conj_ofReal,Complex.conj_I,map_ofNat,map_natCast,hr]
  rw [←hc]
  simp only [term,factor,Bool.false_eq_true,ite_false,WeightedAFEGeometry.plusTerm,
    WeightedAFECoupledTransforms.plus_identity,PrimalOuterDecay.coefficient,
    Complex.ofReal_mul,Complex.ofReal_div,Complex.ofReal_ofNat,Complex.ofReal_one,denominator_primal,show (primal p).1=p.1.val from rfl]
  simp only [div_eq_mul_inv,mul_inv_rev,inv_neg,Complex.inv_I]
  ring_nf
  rw [I_sq]
  ring

lemma minus (hT : 1≤T) (p : EisensteinAFE.CubicIndex q) (r : ℕ+) :
    term T χ true (p,r)=factor true*conj (UncutModulusDecay.term χ T true (joint (p,r))) := by
  have hs := second p
  change CoupledPoissonWeight.secondVariable q (p.1.val:ℝ) (UncutPrimalTerms.point (primal p).2)=secondArgument p at hs
  have hc := WeightedAFEKloostermanConjugation.minus χ p r
  have hr := WeightedAFECoupledTransforms.minus_real T χ p
    (4*Real.pi*Real.sqrt ((right p:ℝ)*left p)/((q*r.val:ℕ):ℝ))
  simp only [UncutModulusDecay.term,joint,UncutPrimalTerms.term,primal,ite_eq_left p.1.property,ite_true]
  change term T χ true (p,r)=factor true*conj
    ((PrimalOuterDecay.coefficient p.1.val.val:ℂ)*
      (KloostermanPoisson.weightMinus (r:=r.val) χ (KloostermanPoisson.frequencyVector (UncutPrimalTerms.integerPoint (primal p).2))*
       UncutPrimalTerms.minus χ T p.1.val ((q*r.val:ℕ):ℝ) (primal p).2/((q*r.val:ℕ):ℂ)))
  rw [integer_primal]
  simp only [UncutPrimalTerms.minus,first,hs,bessel,map_mul,map_div₀,Complex.conj_ofReal,map_natCast,hr]
  rw [←hc]
  simp only [term,factor,ite_true,WeightedAFEGeometry.minusTerm,
    WeightedAFECoupledTransforms.minus_identity T χ hT p (argument_pos p r),
    PrimalOuterDecay.coefficient,Complex.ofReal_mul,Complex.ofReal_div,Complex.ofReal_ofNat,Complex.ofReal_one,denominator_primal,show (primal p).1=p.1.val from rfl]
  ring

lemma identity (hT : 1≤T) (b : Bool) (u : EisensteinAFE.CubicIndex q×ℕ+) :
    term T χ b u=factor b*conj (UncutModulusDecay.term χ T b (joint u)) := by
  cases b
  · exact plus T χ u.1 u.2
  · exact minus T χ hT u.1 u.2

end DirichletWeylBound.WeightedAFERawTerms
