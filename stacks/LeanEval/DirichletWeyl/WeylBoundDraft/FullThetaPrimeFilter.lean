module

public import LeanEval.DirichletWeyl.WeylBoundDraft.FullThetaPrimeTests
public import LeanEval.DirichletWeyl.WeylBoundDraft.ThetaPrimeQuadraticFilter

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.FullThetaPrimeFilter
open UpperHalfPlane TernaryTraceZero TernaryThetaAffineSourceDual
open FullThetaPrimeDual TernaryThetaSchwartz TernaryThetaOddSchwartz ThetaPrimeRealScaling
open TernaryThetaRectangularVectorCharacters
variable (N M : ℕ) [NeZero N] [NeZero M]

lemma quadratic_parameter (v : Fin 3→ℤ) :
    quadratic (parameter N v)=((quadratic (clear N v):ℤ):ℝ)/(4*(N:ℝ))^2 := by
  have hN : (N:ℝ)≠0 := by exact_mod_cast NeZero.ne N
  rw [TernaryThetaAffineSourceDual.parameter_formula,quadratic_clear]
  simp only [quadratic,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons]
  push_cast
  field_simp
  ring

/-- Honest rational-norm target translations (tau+b*(4N)^2)/M. -/
def target (b : ZMod M) (τ : ℍ) : ℍ :=
  point (M:ℝ)⁻¹ (inv_pos.mpr (ThetaPrimeQuadraticFilter.positive M))
    ((b.val:ℝ)*(4*(N:ℝ))^2/M) τ

omit [NeZero N] in
lemma target_coe (b : ZMod M) (τ : ℍ) :
    (target N M b τ:ℂ)=((τ:ℂ)+(b.val:ℂ)*(4*(N:ℂ))^2)/(M:ℂ) := by
  simp only [target,point,Complex.ofReal_inv,Complex.ofReal_natCast,Complex.ofReal_div,
    Complex.ofReal_mul,Complex.ofReal_pow,Complex.ofReal_ofNat]
  ring

omit [NeZero N] in
lemma target_translate (b : ZMod M) (τ : ℍ) : target N M b τ=
    point 1 zero_lt_one ((b.val:ℝ)*(4*(N:ℝ))^2/M)
      (point (M:ℝ)⁻¹ (inv_pos.mpr (ThetaPrimeQuadraticFilter.positive M)) 0 τ) := by
  apply UpperHalfPlane.ext
  simp [target,point]

lemma phase_character (b : ZMod M) (v : Fin 3→ℤ) :
    Complex.exp (((2*Real.pi*((b.val:ℝ)*(4*(N:ℝ))^2/M)*quadratic (parameter N v):ℝ):ℂ)*Complex.I)=
      ZMod.stdAddChar (((quadratic (clear N v):ℤ):ZMod M)*b) := by
  rw [←ThetaPrimeQuadraticFilter.phase_character M b (clear N v),
    ThetaPrimeQuadraticFilter.quadratic_real,quadratic_parameter]
  have hN : (N:ℝ)≠0 := by exact_mod_cast NeZero.ne N
  congr 3
  field_simp

lemma gaussian_character (b : ZMod M) (z τ : ℍ) (v : Fin 3→ℤ) :
    gaussian z (target N M b τ) (parameter N v)=
      ZMod.stdAddChar (((quadratic (clear N v):ℤ):ZMod M)*b)*
      gaussian z (point (M:ℝ)⁻¹ (inv_pos.mpr (ThetaPrimeQuadraticFilter.positive M)) 0 τ) (parameter N v) := by
  rw [target_translate,gaussian_translate,phase_character]

lemma test_character (b : ZMod M) (z τ : ℍ) (v : Fin 3→ℤ) :
    test z (target N M b τ) (parameter N v)=
      ZMod.stdAddChar (((quadratic (clear N v):ℤ):ZMod M)*b)*
      test z (point (M:ℝ)⁻¹ (inv_pos.mpr (ThetaPrimeQuadraticFilter.positive M)) 0 τ) (parameter N v) := by
  rw [target_translate,test_translate,phase_character]

lemma gaussian_sum (z τ : ℍ) (v : Fin 3→ℤ) :
    (∑ b : ZMod M,gaussian z (target N M b τ) (parameter N v))=
      if (M:ℤ)∣quadratic (clear N v) then (M:ℂ)*
        gaussian z (point (M:ℝ)⁻¹ (inv_pos.mpr (ThetaPrimeQuadraticFilter.positive M)) 0 τ) (parameter N v) else 0 := by
  classical
  simp only [gaussian_character,←Finset.sum_mul,sum_character,ZMod.intCast_zmod_eq_zero_iff_dvd]
  split_ifs <;> simp

lemma test_sum (z τ : ℍ) (v : Fin 3→ℤ) :
    (∑ b : ZMod M,test z (target N M b τ) (parameter N v))=
      if (M:ℤ)∣quadratic (clear N v) then (M:ℂ)*
        test z (point (M:ℝ)⁻¹ (inv_pos.mpr (ThetaPrimeQuadraticFilter.positive M)) 0 τ) (parameter N v) else 0 := by
  classical
  simp only [test_character,←Finset.sum_mul,sum_character,ZMod.intCast_zmod_eq_zero_iff_dvd]
  split_ifs <;> simp

end DirichletWeylBound.FullThetaPrimeFilter
