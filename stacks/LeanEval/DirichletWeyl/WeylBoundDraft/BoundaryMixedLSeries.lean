module

public import LeanEval.DirichletWeyl.WeylBoundDraft.BoundaryMixedNormalization
public import LeanEval.DirichletWeyl.WeylBoundDraft.SignedCharacterDivisorSeries

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.BoundaryMixedLSeries
open Complex BoundaryPartialFourierDecomposition

/-- The modulus and Gauss normalization of the actual mixed boundary atom. -/
def normalization {a b : ℕ} [NeZero a] (κ : DirichletCharacter ℂ a)
    (η : DirichletCharacter ℂ b) (s : ℂ) : ℂ :=
  (a:ℂ)^(1-2*s) * (gaussSum κ ZMod.stdAddChar / (a:ℂ)) * η⁻¹ (a : ZMod b)

/-- Actual mixed tensor boundary coefficients on positive modes, with zero constant coefficient. -/
def sequence {a b : ℕ} [NeZero a] [NeZero b] (h : a.Coprime b) (κ : DirichletCharacter ℂ a)
    (η : DirichletCharacter ℂ b) (s : ℂ) (n : ℕ) : ℂ :=
  if hn : n=0 then 0 else BoundaryDivisorCoefficient.value (a*b)
    (fun c d => BoundaryAtomTensor.value h (fun cd => axis κ cd.1 cd.2)
      (fun cd => transverse η cd.1 cd.2) (c,d)) s (n:ℤ) (by exact_mod_cast hn)

/-- The genuine mixed boundary sequence is the normalized signed character convolution. -/
theorem sequence_eq {a b : ℕ} [NeZero a] [NeZero b] (h : a.Coprime b) (hb : 1 < b)
    (κ : DirichletCharacter ℂ a) (hκ : κ.IsPrimitive) (η : DirichletCharacter ℂ b)
    (s : ℂ) : sequence h κ η s = normalization κ η s •
      SignedCharacterDivisorSeries.sequence κ⁻¹ η⁻¹ s := by
  funext n
  simp only [sequence, SignedCharacterDivisorSeries.sequence, Pi.smul_apply, smul_eq_mul]
  by_cases hn : n=0
  · simp only [hn, dite_true, mul_zero]
  · simp only [dite_eq_right hn]
    exact BoundaryMixedNormalization.value h hb κ hκ η s (n:ℤ) (by exact_mod_cast hn)

/-- Absolute Dirichlet-series factorization for the actual mixed CRT tensor boundary coefficient. -/
theorem hasSum {a b : ℕ} [NeZero a] [NeZero b] (h : a.Coprime b) (hb : 1 < b)
    (κ : DirichletCharacter ℂ a) (hκ : κ.IsPrimitive) (η : DirichletCharacter ℂ b)
    (s z : ℂ) (hz : 1 < z.re) (hsz : 1 < (z+2*s-1).re) :
    LSeriesHasSum (sequence h κ η s) z
      (normalization κ η s * ((1+κ⁻¹ (-1)*η⁻¹ (-1)) *
        (κ⁻¹.LFunction z * η⁻¹.LFunction (z+2*s-1)))) := by
  rw [sequence_eq h hb κ hκ η s]
  exact LSeriesHasSum.smul (normalization κ η s)
    (SignedCharacterDivisorSeries.hasSum κ⁻¹ η⁻¹ s z hz hsz)

/-- The normalized actual boundary series equals its parity-scaled continued L-function product. -/
theorem lseries {a b : ℕ} [NeZero a] [NeZero b] (h : a.Coprime b) (hb : 1 < b)
    (κ : DirichletCharacter ℂ a) (hκ : κ.IsPrimitive) (η : DirichletCharacter ℂ b)
    (s z : ℂ) (hz : 1 < z.re) (hsz : 1 < (z+2*s-1).re) :
    LSeries (sequence h κ η s) z = normalization κ η s *
      ((1+κ⁻¹ (-1)*η⁻¹ (-1)) * (κ⁻¹.LFunction z * η⁻¹.LFunction (z+2*s-1))) :=
  (hasSum h hb κ hκ η s z hz hsz).LSeries_eq

end DirichletWeylBound.BoundaryMixedLSeries
