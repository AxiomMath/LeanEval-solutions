module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.ReducedCoreQAux

set_option maxSynthPendingDepth 3

/-!
# The chart presentation of the Frobenius-twisted universal hyperplane section

For `g : ι → R` with `g j` a unit, `MvPolynomial ι R ≃ (MvPolynomial {i // i ≠ j} R)[X]`
(`X ↦ X j`) carries `Φ = ∑ Xᵢ ^ q * C gᵢ` to `C (C gⱼ) * (X ^ q + C c)`,
`c = ∑_{i ≠ j} C (gᵢ gⱼ⁻¹) Xᵢ ^ q`; hence `a ∈ (Φ)` iff the monic polynomial `X ^ q + C c` divides
the image of `a`.
-/

@[expose] public noncomputable section

namespace KLOS

open Polynomial

variable (R : Type*) [CommRing R] {ι : Type} [DecidableEq ι] (j : ι)

/-- `MvPolynomial ι R ≃ (MvPolynomial {i // i ≠ j} R)[X]`, with `X j ↦ X`. -/
def chartEquiv : MvPolynomial ι R ≃ₐ[R] Polynomial (MvPolynomial {i // i ≠ j} R) :=
  (MvPolynomial.renameEquiv R (Equiv.optionSubtypeNe j).symm).trans
    (MvPolynomial.optionEquivLeft R {i // i ≠ j})

@[simp] lemma chartEquiv_X_self : chartEquiv R j (MvPolynomial.X j) = Polynomial.X := by
  simp [chartEquiv, MvPolynomial.optionEquivLeft_X_none]

lemma chartEquiv_X_of_ne (i : ι) (h : i ≠ j) :
    chartEquiv R j (MvPolynomial.X i) = Polynomial.C (MvPolynomial.X ⟨i, h⟩) := by
  simp [chartEquiv, Equiv.optionSubtypeNe_symm_of_ne h, MvPolynomial.optionEquivLeft_X_some]

@[simp] lemma chartEquiv_C (r : R) :
    chartEquiv R j (MvPolynomial.C r) = Polynomial.C (MvPolynomial.C r) := by
  simp [chartEquiv, MvPolynomial.optionEquivLeft_C]

variable {R} [Fintype ι] (g : ι → R) (hj : IsUnit (g j)) (q : ℕ)

/-- `c = ∑_{i ≠ j} C (gᵢ gⱼ⁻¹) Xᵢ ^ q`. -/
def chartConst : MvPolynomial {i // i ≠ j} R :=
  ∑ i : {i // i ≠ j}, MvPolynomial.C (g i * ↑hj.unit⁻¹) * MvPolynomial.X i ^ q

/-- The monic polynomial `X ^ q + C c`. -/
def chartPoly : Polynomial (MvPolynomial {i // i ≠ j} R) :=
  X ^ q + C (chartConst j g hj q)

lemma chartPoly_monic (hq : q ≠ 0) : (chartPoly j g hj q).Monic :=
  monic_X_pow_add_C _ hq

lemma chartEquiv_Phi :
    chartEquiv R j (∑ i, MvPolynomial.X i ^ q * MvPolynomial.C (g i)) =
      Polynomial.C (MvPolynomial.C (g j)) * chartPoly j g hj q := by
  rw [Fintype.sum_eq_add_sum_subtype_ne (fun i => MvPolynomial.X i ^ q * MvPolynomial.C (g i)) j, map_add, map_sum]
  simp only [map_mul, map_pow, chartEquiv_X_self, chartEquiv_C, chartPoly, chartConst, mul_add,
    Finset.mul_sum]
  rw [mul_comm]
  congr 1
  rw [map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [chartEquiv_X_of_ne R j i.1 i.2]
  simp only [← Polynomial.C_pow, ← Polynomial.C_mul, ← MvPolynomial.C_mul]
  congr 1
  rw [← mul_assoc, ← MvPolynomial.C_mul, mul_comm (g i.1), ← mul_assoc,
    IsUnit.mul_val_inv, one_mul, mul_comm]

lemma mem_span_Phi_iff (a : MvPolynomial ι R) :
    a ∈ Ideal.span {∑ i, MvPolynomial.X i ^ q * MvPolynomial.C (g i)} ↔
      chartPoly j g hj q ∣ chartEquiv R j a := by
  rw [Ideal.mem_span_singleton, ← map_dvd_iff (chartEquiv R j), chartEquiv_Phi j g hj q,
    ((hj.map MvPolynomial.C).map Polynomial.C).mul_left_dvd]

end KLOS

end
