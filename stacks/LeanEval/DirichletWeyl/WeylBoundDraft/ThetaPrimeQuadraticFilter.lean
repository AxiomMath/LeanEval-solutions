module

public import LeanEval.DirichletWeyl.WeylBoundDraft.ThetaPrimeRealScaling
public import LeanEval.DirichletWeyl.WeylBoundDraft.TernaryThetaRectangularVectorCharacters

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.ThetaPrimeQuadraticFilter
open UpperHalfPlane TernaryTraceZero TernaryGaussianLattice
open TernaryThetaSchwartz TernaryThetaOddSchwartz ThetaPrimeRealScaling
open TernaryThetaRectangularVectorCharacters

lemma quadratic_real (v : Fin 3→ℤ) : quadratic (real v)=((quadratic v:ℤ):ℝ) := by
  simp [quadratic,real]

variable (M : ℕ) [NeZero M]
lemma positive : 0<(M:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne M)

/-- Literal target point (τ+b)/M. -/
def target (b : ZMod M) (τ : ℍ) : ℍ :=
  point (M:ℝ)⁻¹ (inv_pos.mpr (positive M)) ((b.val:ℝ)/M) τ

lemma target_coe (b : ZMod M) (τ : ℍ) : (target M b τ:ℂ)=((τ:ℂ)+(b.val:ℂ))/(M:ℂ) := by
  simp only [target,point,Complex.ofReal_inv,Complex.ofReal_natCast,Complex.ofReal_div]
  ring

lemma target_translate (b : ZMod M) (τ : ℍ) : target M b τ=
    point 1 zero_lt_one ((b.val:ℝ)/M) (point (M:ℝ)⁻¹ (inv_pos.mpr (positive M)) 0 τ) := by
  apply UpperHalfPlane.ext
  simp [target,point]

lemma phase_character (b : ZMod M) (v : Fin 3→ℤ) :
    Complex.exp (((2*Real.pi*((b.val:ℝ)/M)*quadratic (real v):ℝ):ℂ)*Complex.I)=
      ZMod.stdAddChar (((quadratic v:ℤ):ZMod M)*b) := by
  rw [quadratic_real]
  have he := e_int_div M (quadratic v*(b.val:ℤ))
  simp only [TernaryThetaCosetTranslation.e,Int.cast_mul,Int.cast_natCast,
    ZMod.natCast_zmod_val] at he
  rw [←he]
  congr 1
  push_cast
  ring

lemma gaussian_character (b : ZMod M) (z τ : ℍ) (v : Fin 3→ℤ) :
    gaussian z (target M b τ) (real v)=ZMod.stdAddChar (((quadratic v:ℤ):ZMod M)*b)*
      gaussian z (point (M:ℝ)⁻¹ (inv_pos.mpr (positive M)) 0 τ) (real v) := by
  rw [target_translate,gaussian_translate,phase_character]

lemma test_character (b : ZMod M) (z τ : ℍ) (v : Fin 3→ℤ) :
    test z (target M b τ) (real v)=ZMod.stdAddChar (((quadratic v:ℤ):ZMod M)*b)*
      test z (point (M:ℝ)⁻¹ (inv_pos.mpr (positive M)) 0 τ) (real v) := by
  rw [target_translate,test_translate,phase_character]

lemma gaussian_sum (z τ : ℍ) (v : Fin 3→ℤ) :
    (∑ b : ZMod M,gaussian z (target M b τ) (real v))=
      if (M:ℤ)∣quadratic v then (M:ℂ)*
        gaussian z (point (M:ℝ)⁻¹ (inv_pos.mpr (positive M)) 0 τ) (real v) else 0 := by
  classical
  simp only [gaussian_character,←Finset.sum_mul,sum_character,ZMod.intCast_zmod_eq_zero_iff_dvd]
  split_ifs <;> simp

lemma test_sum (z τ : ℍ) (v : Fin 3→ℤ) :
    (∑ b : ZMod M,test z (target M b τ) (real v))=
      if (M:ℤ)∣quadratic v then (M:ℂ)*
        test z (point (M:ℝ)⁻¹ (inv_pos.mpr (positive M)) 0 τ) (real v) else 0 := by
  classical
  simp only [test_character,←Finset.sum_mul,sum_character,ZMod.intCast_zmod_eq_zero_iff_dvd]
  split_ifs <;> simp

end DirichletWeylBound.ThetaPrimeQuadraticFilter
