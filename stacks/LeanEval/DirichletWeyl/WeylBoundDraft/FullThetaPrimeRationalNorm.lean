module

public import LeanEval.DirichletWeyl.WeylBoundDraft.FullThetaPrimeMultiplicity

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.FullThetaPrimeRationalNorm
open FullThetaPrimeDual TernaryTraceZero
variable (p N : ℕ) [Fact p.Prime]

/-- Reduction of the actual rational quadratic norm, using its proved good-prime denominator. -/
def normMod (v : Fin 3→ℤ) : ZMod p :=
  ((quadratic (clear N v):ℤ):ZMod p)/((4*N:ℕ):ZMod p)^2

lemma denominator_ne_zero (h : p.Coprime (2*N)) : ((4*N:ℕ):ZMod p)≠0 :=
  ((ZMod.isUnit_iff_coprime (4*N) p).mpr (good_denominator h).symm).ne_zero

lemma quadratic_character (h : p.Coprime (2*N)) (v : Fin 3→ℤ) :
    quadraticChar (ZMod p) (normMod p N v)=quadraticChar (ZMod p) ((quadratic (clear N v):ℤ):ZMod p) := by
  rw [normMod,div_eq_mul_inv,←inv_pow,map_mul,quadraticChar_sq_one' (inv_ne_zero (denominator_ne_zero p N h)),mul_one]

/-- The literal middle coefficient is the character of the physical rational norm. -/
lemma character_eq (h : p.Coprime (2*N)) (v : Fin 3→ℤ) :
    FullThetaPrimeMultiplicity.character p N v=((quadraticChar (ZMod p) (normMod p N v):ℤ):ℂ) := by
  rw [quadratic_character p N h]
  rfl

end DirichletWeylBound.FullThetaPrimeRationalNorm
