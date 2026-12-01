module

public import LeanEval.DirichletWeyl.WeylBoundDraft.EisensteinAFE

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.CubicAFEIndex
open Complex
variable {q : ℕ}

/-- Positive right Fourier index in the actual cubic AFE. -/
def right (p : EisensteinAFE.CubicIndex q) : ℕ := p.2.1.val

/-- Positive left Fourier index: the exact Hecke-product n2*n3. -/
def left (p : EisensteinAFE.CubicIndex q) : ℕ := p.2.2.1.val*p.2.2.2.val

/-- Actual first AFE argument, without a rounded or dyadic substitute. -/
def firstArgument (p : EisensteinAFE.CubicIndex q) : ℝ := (p.2.1.val:ℝ)/q

/-- Actual second AFE argument retains d squared and conductor squared. -/
def secondArgument (p : EisensteinAFE.CubicIndex q) : ℝ :=
  ((p.1.val.val^2*p.2.2.1.val*p.2.2.2.val:ℕ):ℝ)/(q:ℝ)^2

/-- Literal positive arithmetic denominator outside the mixed trace. -/
def denominator (p : EisensteinAFE.CubicIndex q) : ℝ :=
  (p.1.val.val:ℝ)*Real.sqrt ((p.2.1.val*p.2.2.1.val*p.2.2.2.val:ℕ):ℝ)

lemma right_pos (p : EisensteinAFE.CubicIndex q) : 0<right p := p.2.1.property
lemma left_pos (p : EisensteinAFE.CubicIndex q) : 0<left p :=
  Nat.mul_pos p.2.2.1.property p.2.2.2.property

lemma denominator_eq (p : EisensteinAFE.CubicIndex q) :
    denominator p=(p.1.val.val:ℝ)*Real.sqrt ((right p:ℝ)*left p) := by
  simp only [denominator,right,left,Nat.cast_mul,mul_assoc]

lemma denominator_pos (p : EisensteinAFE.CubicIndex q) : 0<denominator p := by
  rw [denominator_eq]
  exact mul_pos (by exact_mod_cast p.1.val.property)
    (Real.sqrt_pos.mpr (mul_pos (by exact_mod_cast right_pos p) (by exact_mod_cast left_pos p)))

lemma firstArgument_pos [NeZero q] (p : EisensteinAFE.CubicIndex q) : 0<firstArgument p :=
  div_pos (by exact_mod_cast p.2.1.property) (by exact_mod_cast NeZero.pos q)

lemma secondArgument_pos [NeZero q] (p : EisensteinAFE.CubicIndex q) : 0<secondArgument p := by
  apply div_pos
  · exact_mod_cast Nat.mul_pos (Nat.mul_pos (Nat.pow_pos p.1.val.property) p.2.2.1.property) p.2.2.2.property
  · exact sq_pos_of_pos (by exact_mod_cast NeZero.pos q)

end DirichletWeylBound.CubicAFEIndex
