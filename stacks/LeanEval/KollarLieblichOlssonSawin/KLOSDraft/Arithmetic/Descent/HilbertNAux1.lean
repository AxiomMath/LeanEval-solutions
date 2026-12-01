module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Hilbertian

set_option maxSynthPendingDepth 3

/-!
# Auxiliary facts for `HilbertN`: Hilbertianity of `k(T₁,…,T_n)` and homogenization
-/

@[expose] public noncomputable section

open Polynomial

namespace KLOS.Descent

/-- `k(T₁,…,T_n)` is Hilbertian when `k` is Hilbertian of characteristic `0`. -/
theorem isHilbertian_fractionRing_mvPolynomial' (k : Type*) [Field k] [CharZero k]
    (hk : IsHilbertian k) (n : ℕ) : IsHilbertian (FractionRing (MvPolynomial (Fin n) k)) := by
  induction n with
  | zero =>
    refine isHilbertian_of_ringEquiv ?_ hk
    have hF : IsField (MvPolynomial (Fin 0) k) :=
      (MvPolynomial.isEmptyAlgEquiv k (Fin 0)).toMulEquiv.isField (Field.toIsField k)
    exact ((RingEquiv.ofBijective (algebraMap (MvPolynomial (Fin 0) k)
      (FractionRing (MvPolynomial (Fin 0) k)))
      ⟨IsFractionRing.injective _ _, IsFractionRing.surjective_iff_isField.mpr hF⟩).symm.trans
      (MvPolynomial.isEmptyAlgEquiv k (Fin 0)).toRingEquiv).symm
  | succ n ih =>
    haveI : CharZero (FractionRing (MvPolynomial (Fin n) k)) :=
      charZero_of_injective_algebraMap (R := k) (algebraMap k (FractionRing (MvPolynomial (Fin n) k))).injective
    refine isHilbertian_of_ringEquiv ?_
      (isHilbertian_ratFunc_of_isHilbertian (FractionRing (MvPolynomial (Fin n) k)) ih)
    exact (fractionRingPolynomialEquiv (MvPolynomial (Fin n) k)).symm.trans
      (IsFractionRing.ringEquivOfRingEquiv (MvPolynomial.finSuccEquiv k n).toRingEquiv.symm)

section Homog

variable {R : Type*} [CommRing R]

/-- Homogenization `q^D φ(p/q)` of a polynomial `φ` of degree `≤ D`. -/
def homog (φ : R[X]) (p q : R) (D : ℕ) : R :=
  ∑ l ∈ Finset.range (D + 1), φ.coeff l * p ^ l * q ^ (D - l)

theorem map_homog {L : Type*} [Field L] (ψ : R →+* L) (φ : R[X]) (p q : R) (D : ℕ)
    (hD : φ.natDegree ≤ D) (hq : ψ q ≠ 0) :
    ψ (homog φ p q D) = ψ q ^ D * (φ.map ψ).eval (ψ p / ψ q) := by
  rw [Polynomial.eval_eq_sum_range' (n := D + 1) (by
    simpa [Nat.lt_succ_iff] using (natDegree_map_le (f := ψ) (p := φ)).trans hD)]
  rw [Finset.mul_sum, homog, map_sum]
  refine Finset.sum_congr rfl fun l hl => ?_
  have hl' : l ≤ D := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
  rw [coeff_map]
  simp only [map_mul, map_pow, div_pow]
  have : ψ q ^ D = ψ q ^ l * ψ q ^ (D - l) := by rw [← pow_add, Nat.add_sub_cancel' hl']
  rw [this]
  field_simp

/-- Coefficientwise homogenization of a polynomial with coefficients in `R[X]`. -/
def homogPoly (F : (R[X])[X]) (p q : R) (D : ℕ) : R[X] :=
  ∑ j ∈ F.support, monomial j (homog (F.coeff j) p q D)

theorem homog_zero (p q : R) (D : ℕ) : homog (0 : R[X]) p q D = 0 := by
  simp [homog]

theorem coeff_homogPoly (F : (R[X])[X]) (p q : R) (D j : ℕ) :
    (homogPoly F p q D).coeff j = homog (F.coeff j) p q D := by
  classical
  rw [homogPoly, Polynomial.finset_sum_coeff]
  simp only [coeff_monomial]
  by_cases h : j ∈ F.support
  · rw [Finset.sum_eq_single j]
    · simp
    · intro b _ hb; simp [hb]
    · intro hj; exact absurd h hj
  · rw [Finset.sum_eq_zero]
    · rw [notMem_support_iff.mp h, homog_zero]
    · intro b hb; have : b ≠ j := fun e => h (e ▸ hb)
      simp [this]

theorem exists_natDegree_coeff_le (F : (R[X])[X]) : ∃ N, ∀ j, (F.coeff j).natDegree ≤ N := by
  classical
  refine ⟨F.support.sup fun j => (F.coeff j).natDegree, fun j => ?_⟩
  by_cases h : j ∈ F.support
  · exact Finset.le_sup (f := fun j => (F.coeff j).natDegree) h
  · simp [notMem_support_iff.mp h]

end Homog

end KLOS.Descent

end
