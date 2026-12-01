module

public import Mathlib.Algebra.MvPolynomial.Monad
public import Mathlib.RingTheory.Algebraic.Basic
public import Mathlib.RingTheory.MvPolynomial.IrreducibleQuadratic
public import Mathlib.RingTheory.PowerSeries.Basic

set_option maxSynthPendingDepth 3

/-!
# Injectivity of the "local parameter" map `k[x,y] → E⟦X⟧`

For `t ∈ E` transcendental over `k`, the substitution `x ↦ X`, `y ↦ t X` is injective on
`k[x,y]`; hence so is `x ↦ a + X`, `y ↦ b + t X` (translation is an automorphism).
-/

@[expose] public noncomputable section

namespace KLOS.Bertini.Jouanolou

variable {k E : Type*} [Field k] [Field E] [Algebra k E]

theorem algebraMap_powerSeries (c : k) :
    algebraMap k (PowerSeries E) c = PowerSeries.C (algebraMap k E c) := by
  rw [IsScalarTower.algebraMap_apply k E (PowerSeries E)]; rfl

/-- `x ↦ X`, `y ↦ t X`. -/
def slopeHom (t : E) : MvPolynomial (Fin 2) k →ₐ[k] PowerSeries E :=
  MvPolynomial.aeval ![PowerSeries.X, PowerSeries.C t * PowerSeries.X]

theorem coeff_slopeHom_monomial (t : E) (s : Fin 2 →₀ ℕ) (c : k) (n : ℕ) :
    PowerSeries.coeff n (slopeHom t (MvPolynomial.monomial s c)) =
      if s 0 + s 1 = n then algebraMap k E c * t ^ s 1 else 0 := by
  have h : slopeHom t (MvPolynomial.monomial s c) =
      PowerSeries.C (algebraMap k E c * t ^ s 1) * PowerSeries.X ^ (s 0 + s 1) := by
    rw [slopeHom, MvPolynomial.aeval_monomial, Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, mul_pow, map_mul, map_pow, pow_add]
    have hc : algebraMap k (PowerSeries E) c = PowerSeries.C (algebraMap k E c) := by
      rw [IsScalarTower.algebraMap_apply k E (PowerSeries E)]; rfl
    rw [hc]; ring
  rw [h, PowerSeries.coeff_C_mul_X_pow]
  simp [eq_comm]

theorem slopeHom_injective (t : E) (ht : Transcendental k t) :
    Function.Injective (slopeHom (k := k) t) := by
  classical
  rw [injective_iff_map_eq_zero]
  intro P hP
  ext s
  rw [MvPolynomial.coeff_zero, Finsupp.coe_zero, Pi.zero_apply]
  by_cases hs : s ∈ P.support
  swap
  · simpa using hs
  exfalso
  have hn := congrArg (PowerSeries.coeff (s 0 + s 1)) hP
  rw [MvPolynomial.as_sum P, map_sum, map_sum] at hn
  simp only [coeff_slopeHom_monomial, map_zero] at hn
  set R : Polynomial k := ∑ s' ∈ P.support, if s' 0 + s' 1 = s 0 + s 1 then
    Polynomial.C (P.coeff s') * Polynomial.X ^ (s' 1) else 0 with hR
  have hR0 : Polynomial.aeval t R = 0 := by
    rw [hR, map_sum, ← hn]
    refine Finset.sum_congr rfl fun s' _ => ?_
    split_ifs <;> simp
  have hR1 : R = 0 := by
    have := (transcendental_iff_injective.mp ht)
    exact this (by simpa using hR0)
  have hc := congrArg (fun q => Polynomial.coeff q (s 1)) hR1
  simp only [hR, Polynomial.finset_sum_coeff, Polynomial.coeff_zero] at hc
  rw [Finset.sum_eq_single s] at hc
  · simp at hc
    exact (MvPolynomial.mem_support_iff.mp hs) hc
  · intro s' _ hne
    by_cases h1 : s' 0 + s' 1 = s 0 + s 1
    · have : s' 1 ≠ s 1 := by
        intro h
        apply hne
        ext i; fin_cases i
        · simp; omega
        · simpa using h
      simp [h1, Polynomial.coeff_C_mul_X_pow, this, this.symm]
    · simp [h1]
  · intro h; exact absurd hs h

/-- `x ↦ a + X`, `y ↦ b + t X`. -/
def shiftHom (a b : k) (t : E) : MvPolynomial (Fin 2) k →ₐ[k] PowerSeries E :=
  MvPolynomial.aeval ![PowerSeries.C (algebraMap k E a) + PowerSeries.X,
    PowerSeries.C (algebraMap k E b) + PowerSeries.C t * PowerSeries.X]

/-- Translation `x ↦ x + a`, `y ↦ y + b`. -/
def translate (a b : k) : MvPolynomial (Fin 2) k →ₐ[k] MvPolynomial (Fin 2) k :=
  MvPolynomial.aeval ![MvPolynomial.X 0 + MvPolynomial.C a, MvPolynomial.X 1 + MvPolynomial.C b]

theorem translate_injective (a b : k) : Function.Injective (translate a b) := by
  have h : (translate (-a) (-b)).comp (translate a b) = AlgHom.id k _ := by
    apply MvPolynomial.algHom_ext
    intro i
    fin_cases i <;> simp [translate, MvPolynomial.aeval_X]
  exact Function.LeftInverse.injective (g := translate (-a) (-b)) fun P => by
    simpa using congrArg (fun φ => φ P) h

theorem shiftHom_eq (a b : k) (t : E) :
    shiftHom a b t = (slopeHom t).comp (translate a b) := by
  apply MvPolynomial.algHom_ext
  intro i
  fin_cases i <;> simp [shiftHom, slopeHom, translate, MvPolynomial.aeval_X, add_comm, algebraMap_powerSeries]

theorem shiftHom_injective (a b : k) (t : E) (ht : Transcendental k t) :
    Function.Injective (shiftHom a b t) := by
  rw [shiftHom_eq]
  exact (slopeHom_injective t ht).comp (translate_injective a b)

theorem constantCoeff_shiftHom (a b : k) (t : E) (P : MvPolynomial (Fin 2) k) :
    PowerSeries.constantCoeff (shiftHom a b t P) = algebraMap k E (MvPolynomial.eval ![a, b] P) := by
  induction P using MvPolynomial.induction_on with
  | C c => simp [algebraMap_powerSeries]
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp =>
    have h0 : shiftHom a b t (MvPolynomial.X 0) = PowerSeries.C (algebraMap k E a) + PowerSeries.X := by
      simp [shiftHom]
    have h1 : shiftHom a b t (MvPolynomial.X 1) =
        PowerSeries.C (algebraMap k E b) + PowerSeries.C t * PowerSeries.X := by
      simp [shiftHom]
    fin_cases i
    · simp [map_mul, h0, hp]
    · simp [map_mul, h1, hp]

end KLOS.Bertini.Jouanolou

end
