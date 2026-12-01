module

public import Mathlib

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 100000

@[expose] public section

/-! The polynomial Jacobi symbol via the resultant with a monic denominator. -/

namespace ChowlaAndTwinPrimeOverFqT

open scoped Polynomial Classical

variable {F : Type*} [Field F]

/-- Increasing the right degree bound does not change a resultant with monic left input. -/
theorem monic_resultant_of_le {D f : F[X]} (hD : D.Monic) {n : ℕ}
    (hn : f.natDegree ≤ n) : D.resultant f D.natDegree n = D.resultant f := by
  conv_lhs => rw [← Nat.add_sub_of_le hn]
  rw [Polynomial.resultant_add_right_deg _ _ _ _ _ le_rfl,
    hD.coeff_natDegree, one_pow, one_mul]

/-- The default-bound resultant of a monic polynomial is multiplicative in its second input. -/
theorem monic_resultant_mul_right {D : F[X]} (hD : D.Monic) (f g : F[X]) :
    D.resultant (f*g) = D.resultant f * D.resultant g := by
  rw [← monic_resultant_of_le hD (show (f*g).natDegree ≤ f.natDegree+g.natDegree from Polynomial.natDegree_mul_le)]
  exact Polynomial.resultant_mul_right D f g D.natDegree le_rfl

/-- Adding a multiple of the monic left input preserves the default-bound resultant. -/
theorem monic_resultant_add_mul {D : F[X]} (hD : D.Monic) (f g : F[X]) :
    D.resultant (f + D*g) = D.resultant f := by
  let n := max f.natDegree (g.natDegree + D.natDegree)
  have hf : f.natDegree ≤ n := le_max_left _ _
  have hg : g.natDegree + D.natDegree ≤ n := le_max_right _ _
  have hsum : (f + D*g).natDegree ≤ n := by
    apply (Polynomial.natDegree_add_le _ _).trans
    apply max_le hf
    have hm : (D*g).natDegree ≤ D.natDegree+g.natDegree := Polynomial.natDegree_mul_le
    omega
  have h := Polynomial.resultant_add_mul_right D f g D.natDegree n hg le_rfl
  rwa [monic_resultant_of_le hD hsum, monic_resultant_of_le hD hf] at h

variable [Fintype F]

/-- The Jacobi symbol with denominator `D`, defined using the resultant.
The algebraic laws below assume `D` is monic. -/
noncomputable def jacobiSymbol (D f : F[X]) : ℤ := quadraticChar F (D.resultant f)

@[simp]
theorem jacobiSymbol_one_right (D : F[X]) : jacobiSymbol D 1 = 1 := by
  simp [jacobiSymbol]

/-- The unit denominator has identically one Jacobi symbol, also at the zero numerator. -/
@[simp]
theorem jacobiSymbol_one_left (f : F[X]) : jacobiSymbol 1 f = 1 := by
  simp [jacobiSymbol]

/-- Multiplicativity in the numerator. -/
theorem jacobiSymbol_mul {D : F[X]} (hD : D.Monic) (f g : F[X]) :
    jacobiSymbol D (f*g) = jacobiSymbol D f * jacobiSymbol D g := by
  simp only [jacobiSymbol, monic_resultant_mul_right hD, map_mul]

/-- Multiplicativity in monic denominators. -/
theorem jacobiSymbol_mul_left {D E : F[X]} (hD : D.Monic) (hE : E.Monic) (f : F[X]) :
    jacobiSymbol (D*E) f = jacobiSymbol D f * jacobiSymbol E f := by
  unfold jacobiSymbol
  rw [Polynomial.natDegree_mul hD.ne_zero hE.ne_zero,
    Polynomial.resultant_mul_left _ _ _ _ le_rfl, map_mul]

/-- Every value of the polynomial Jacobi symbol is zero or a sign. -/
theorem jacobiSymbol_trichotomy (D f : F[X]) :
    jacobiSymbol D f = 0 ∨ jacobiSymbol D f = 1 ∨ jacobiSymbol D f = -1 :=
  quadraticChar_isQuadratic F (D.resultant f)

/-- The symbol vanishes exactly when numerator and monic denominator are not coprime. -/
theorem jacobiSymbol_eq_zero_iff {D : F[X]} (hD : D.Monic) (f : F[X]) :
    jacobiSymbol D f = 0 ↔ ¬IsCoprime D f := by
  rw [jacobiSymbol, quadraticChar_eq_zero_iff, Polynomial.resultant_eq_zero_iff]
  exact ⟨fun h => h.2, fun h => ⟨Or.inl hD.ne_zero, h⟩⟩

/-- Coprime numerators give a sign whose square is one. -/
theorem jacobiSymbol_sq_eq_one {D f : F[X]} (hf : IsCoprime D f) :
    jacobiSymbol D f ^ 2 = 1 := by
  apply quadraticChar_sq_one
  exact fun h => ((Polynomial.resultant_eq_zero_iff).mp h).2 hf

/-- Adding a denominator multiple does not change the symbol. -/
theorem jacobiSymbol_add_mul {D : F[X]} (hD : D.Monic) (f g : F[X]) :
    jacobiSymbol D (f + g*D) = jacobiSymbol D f := by
  unfold jacobiSymbol
  rw [mul_comm g D, monic_resultant_add_mul hD]

/-- Reduction modulo a monic denominator preserves the symbol. -/
theorem jacobiSymbol_modByMonic {D : F[X]} (hD : D.Monic) (f : F[X]) :
    jacobiSymbol D (f %ₘ D) = jacobiSymbol D f := by
  have h := jacobiSymbol_add_mul hD (f %ₘ D) (f /ₘ D)
  rw [mul_comm (f /ₘ D) D, Polynomial.modByMonic_add_div] at h
  exact h.symm

/-- Congruent numerators have the same Jacobi symbol. -/
theorem jacobiSymbol_eq_of_dvd_sub {D f g : F[X]} (hD : D.Monic) (h : D ∣ f-g) :
    jacobiSymbol D f = jacobiSymbol D g := by
  rw [← jacobiSymbol_modByMonic hD f, ← jacobiSymbol_modByMonic hD g,
    Polynomial.modByMonic_eq_of_dvd_sub hD h]

end ChowlaAndTwinPrimeOverFqT
