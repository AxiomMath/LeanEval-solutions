module

public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.LargeField.AutForm.OrthNorm
public import Mathlib.FieldTheory.Finite.Extension
public import Mathlib.RingTheory.Norm.Basic

/-!
# Anisotropic binary forms over a finite field are isometric (node `lf-autform`)
-/

public section

namespace NikolovSegal.Quasisimple.LargeField.AutForm

/-- The quadratic extension attached to an anisotropic binary form is a field. -/
theorem af_quadField {K : Type} [Field K] (b c : K)
    (hirr : ∀ s : K, s ^ 2 + b * s + c ≠ 0) :
    ∀ z : QuadraticAlgebra K (-c) b, IsUnit z ∨ z = 0 := by
  classical
  have hnorm : ∀ z : QuadraticAlgebra K (-c) b,
      QuadraticAlgebra.norm z = z.re ^ 2 + b * z.re * z.im + c * z.im ^ 2 := by
    intro z; rw [QuadraticAlgebra.norm_def]; ring
  intro z
  by_cases hz : z = 0
  · exact Or.inr hz
  · left
    rw [QuadraticAlgebra.isUnit_iff_norm_isUnit]
    refine IsUnit.mk0 _ ?_
    intro h0
    rw [hnorm] at h0
    by_cases him : z.im = 0
    · rw [him] at h0
      have hre : z.re = 0 := by
        have : z.re ^ 2 = 0 := by linear_combination h0
        exact pow_eq_zero_iff (two_ne_zero) |>.1 this
      exact hz (QuadraticAlgebra.ext hre him)
    · apply hirr (z.re / z.im)
      have : z.im ^ 2 * ((z.re / z.im) ^ 2 + b * (z.re / z.im) + c) = 0 := by
        field_simp
        linear_combination h0
      rcases mul_eq_zero.1 this with h | h
      · exact absurd (pow_eq_zero_iff two_ne_zero |>.1 h) him
      · exact h

/-- Two anisotropic binary forms over a finite field are isometric:
`q_{b,c}(x + r y, i y) = q_{b',c'}(x, y)` for suitable `r, i`. -/
theorem af_binary_form_equiv {K : Type} [Field K] [Finite K] (b c b' c' : K)
    (hirr : ∀ s : K, s ^ 2 + b * s + c ≠ 0) (hirr' : ∀ s : K, s ^ 2 + b' * s + c' ≠ 0) :
    ∃ r i : K, ∀ x y : K, (x + r * y) ^ 2 + b * (x + r * y) * (i * y) + c * (i * y) ^ 2 =
      x ^ 2 + b' * x * y + c' * y ^ 2 := by
  classical
  letI F : Field (QuadraticAlgebra K (-c) b) := Field.ofIsUnitOrEqZero (af_quadField b c hirr)
  letI F' : Field (QuadraticAlgebra K (-c') b') := Field.ofIsUnitOrEqZero (af_quadField b' c' hirr')
  haveI : Finite (QuadraticAlgebra K (-c) b) :=
    Finite.of_equiv (K × K) (QuadraticAlgebra.equivProd (-c) b).symm
  haveI : Finite (QuadraticAlgebra K (-c') b') :=
    Finite.of_equiv (K × K) (QuadraticAlgebra.equivProd (-c') b').symm
  obtain ⟨p, hp⟩ := CharP.exists K
  haveI : Fact p.Prime := ⟨by
    rcases CharP.char_is_prime_or_zero K p with h | h
    · exact h
    · exact absurd h (CharP.char_ne_zero_of_finite K p)⟩
  haveI : NeZero (2 : ℕ) := ⟨two_ne_zero⟩
  have e1 := FiniteField.algEquivExtension K p 2 (QuadraticAlgebra K (-c) b)
    (QuadraticAlgebra.finrank_eq_two _ _)
  have e2 := FiniteField.algEquivExtension K p 2 (QuadraticAlgebra K (-c') b')
    (QuadraticAlgebra.finrank_eq_two _ _)
  let φ : QuadraticAlgebra K (-c') b' ≃ₐ[K] QuadraticAlgebra K (-c) b := e2.trans e1.symm
  have hnorm : ∀ {b c : K} (z : QuadraticAlgebra K (-c) b),
      QuadraticAlgebra.norm z = z.re ^ 2 + b * z.re * z.im + c * z.im ^ 2 := by
    intro b c z; rw [QuadraticAlgebra.norm_def]; ring
  have hAN : ∀ z : QuadraticAlgebra K (-c) b, Algebra.norm K z = QuadraticAlgebra.norm z := by
    intro z
    change (DistribSMul.toLinearMap K (QuadraticAlgebra K (-c) b) z).det = _
    exact QuadraticAlgebra.det_toLinearMap_eq_norm _
  have hAN' : ∀ z : QuadraticAlgebra K (-c') b', Algebra.norm K z = QuadraticAlgebra.norm z := by
    intro z
    change (DistribSMul.toLinearMap K (QuadraticAlgebra K (-c') b') z).det = _
    exact QuadraticAlgebra.det_toLinearMap_eq_norm _
  set w : QuadraticAlgebra K (-c) b := φ ⟨0, 1⟩ with hw
  refine ⟨w.re, w.im, fun x y => ?_⟩
  have hz : (⟨x, y⟩ : QuadraticAlgebra K (-c') b') = (x : K) • (1 : QuadraticAlgebra K (-c') b') +
      y • ⟨0, 1⟩ := by
    have h1 : (1 : QuadraticAlgebra K (-c') b').re = 1 := rfl
    have h2 : (1 : QuadraticAlgebra K (-c') b').im = 0 := rfl
    refine QuadraticAlgebra.ext ?_ ?_ <;> simp [h1, h2]
  have hφ : φ ⟨x, y⟩ = (x : K) • (1 : QuadraticAlgebra K (-c) b) + y • w := by
    rw [hz, map_add, map_smul, map_smul, map_one]
  have h := Algebra.norm_eq_of_algEquiv φ (⟨x, y⟩ : QuadraticAlgebra K (-c') b')
  rw [hAN, hAN', hnorm, hnorm, hφ] at h
  have h1 : (1 : QuadraticAlgebra K (-c) b).re = 1 := rfl
  have h2 : (1 : QuadraticAlgebra K (-c) b).im = 0 := rfl
  simp [h1, h2] at h
  linear_combination h

end NikolovSegal.Quasisimple.LargeField.AutForm
