module

public import LeanEval.DirichletWeyl.WeylBoundDraft.GaussTwist
public import LeanEval.DirichletWeyl.WeylBoundDraft.RootNumber

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.GaussTwist
variable {q : ℕ} [NeZero q]

/-- The primitive inverse character has a nonzero literal Gauss sum, including modulus one. -/
theorem tau_inverse_ne_zero (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) :
    tau χ⁻¹ ≠ 0 := by
  have hinv : χ⁻¹.IsPrimitive := by
    rwa [DirichletCharacter.isPrimitive_def, DirichletCharacter.conductor_inv,
      ← DirichletCharacter.isPrimitive_def]
  have h := gaussSum_mul_star_eq_modulus χ⁻¹ hinv
  intro hz
  change gaussSum χ⁻¹ ZMod.stdAddChar = 0 at hz
  rw [hz, zero_mul] at h
  exact (Nat.cast_ne_zero.mpr (NeZero.ne q)) h.symm

/-- Exact positive-phase finite Fourier multiplier, for every residue, including nonunits. -/
theorem multiplier (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) (n : ZMod q) :
    (∑ a : ZMod q, χ⁻¹ a * ZMod.stdAddChar (n * a)) = χ n * tau χ⁻¹ := by
  have hinv : χ⁻¹.IsPrimitive := by
    rwa [DirichletCharacter.isPrimitive_def, DirichletCharacter.conductor_inv,
      ← DirichletCharacter.isPrimitive_def]
  simpa only [gaussSum, AddChar.mulShift_apply, inv_inv, tau] using
    gaussSum_mulShift_of_isPrimitive ZMod.stdAddChar hinv n

/-- The literal integer-frequency multiplier used by the Fourier expansion of the twist. -/
theorem multiplier_int (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) (n : ℤ) :
    (∑ a : ZMod q, χ⁻¹ a * ZMod.stdAddChar ((n : ZMod q) * a)) =
      χ (n : ZMod q) * tau χ⁻¹ :=
  multiplier χ hχ (n : ZMod q)

/-- Dividing by the actual nonzero Gauss sum leaves exactly the character multiplier. -/
theorem normalized_multiplier_int (χ : DirichletCharacter ℂ q)
    (hχ : χ.IsPrimitive) (n : ℤ) :
    (tau χ⁻¹)⁻¹ * (∑ a : ZMod q, χ⁻¹ a * ZMod.stdAddChar ((n : ZMod q) * a)) =
      χ (n : ZMod q) := by
  rw [multiplier_int χ hχ n, mul_comm (χ _), ← mul_assoc,
    inv_mul_cancel₀ (tau_inverse_ne_zero χ hχ), one_mul]

end DirichletWeylBound.GaussTwist
