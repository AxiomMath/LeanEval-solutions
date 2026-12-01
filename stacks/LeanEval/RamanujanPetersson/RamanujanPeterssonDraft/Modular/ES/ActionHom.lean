module

public import LeanEval.RamanujanPetersson.RamanujanPeterssonDraft.Modular.ES.Basic

set_option maxSynthPendingDepth 3

/-!
# Homogenisation helper for `polyAct`

`hom m s t f = ∑_{j ≤ m} fⱼ sʲ tᵐ⁻ʲ` is multiplicative in the sense `hom (m+n) (f g) = hom m f · hom n g`
for `natDegree f ≤ m`, `natDegree g ≤ n`; `polyAct M P = hom 10 (aX+b) (cX+d) P`.
-/

@[expose] public noncomputable section

namespace RamanujanPetersson

open Polynomial

/-- `hom m s t f = ∑_{j ≤ m} fⱼ sʲ tᵐ⁻ʲ`. -/
def hom (m : ℕ) (s t : ℂ[X]) : ℂ[X] →ₗ[ℂ] ℂ[X] where
  toFun f := ∑ j ∈ Finset.range (m + 1), C (f.coeff j) * (s ^ j * t ^ (m - j))
  map_add' P Q := by simp [add_mul, Finset.sum_add_distrib]
  map_smul' c P := by
    simp only [coeff_smul, smul_eq_mul, C_mul, RingHom.id_apply, Finset.smul_sum, smul_eq_C_mul, coeff_C_mul]
    refine Finset.sum_congr rfl fun i _ => by ring

theorem hom_apply (m : ℕ) (s t f : ℂ[X]) :
    hom m s t f = ∑ j ∈ Finset.range (m + 1), C (f.coeff j) * (s ^ j * t ^ (m - j)) := rfl

theorem hom_C_mul (m : ℕ) (s t f : ℂ[X]) (c : ℂ) : hom m s t (C c * f) = C c * hom m s t f := by
  simp only [hom_apply, coeff_C_mul, C_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem hom_X_pow (m i : ℕ) (hi : i ≤ m) (s t : ℂ[X]) :
    hom m s t (X ^ i) = s ^ i * t ^ (m - i) := by
  simp [hom_apply, coeff_X_pow]
  intro h; omega

theorem hom_mul (m n : ℕ) (s t f g : ℂ[X]) (hf : f.natDegree ≤ m) (hg : g.natDegree ≤ n) :
    hom (m + n) s t (f * g) = hom m s t f * hom n s t g := by
  have hf' := as_sum_range_C_mul_X_pow f
  have hg' := as_sum_range_C_mul_X_pow g
  have hf2 : f = ∑ i ∈ Finset.range (m + 1), C (f.coeff i) * X ^ i := by
    conv_lhs => rw [as_sum_range' f (m + 1) (by omega)]
    exact Finset.sum_congr rfl fun i _ => by rw [C_mul_X_pow_eq_monomial]
  have hg2 : g = ∑ i ∈ Finset.range (n + 1), C (g.coeff i) * X ^ i := by
    conv_lhs => rw [as_sum_range' g (n + 1) (by omega)]
    exact Finset.sum_congr rfl fun i _ => by rw [C_mul_X_pow_eq_monomial]
  conv_lhs => rw [hf2, hg2]
  rw [hom_apply m, hom_apply n, Finset.sum_mul_sum, Finset.sum_mul_sum, map_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [map_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  simp only [Finset.mem_range] at hi hj
  have : C (f.coeff i) * X ^ i * (C (g.coeff j) * X ^ j) = C (f.coeff i * g.coeff j) * X ^ (i + j) := by
    rw [C_mul, pow_add]; ring
  rw [this, hom_C_mul, hom_X_pow _ _ (by omega)]
  have e : m + n - (i + j) = (m - i) + (n - j) := by omega
  rw [e, C_mul]; ring

theorem hom_pow (s t f : ℂ[X]) (hf : f.natDegree ≤ 1) (k : ℕ) :
    hom k s t (f ^ k) = (hom 1 s t f) ^ k := by
  induction k with
  | zero => simp [hom_apply]
  | succ k ih =>
    have h1 : (f ^ k).natDegree ≤ k := by
      refine (natDegree_pow_le).trans ?_
      nlinarith
    rw [pow_succ, hom_mul k 1 s t _ _ h1 hf, ih, pow_succ]

theorem polyAct_eq_hom (M : Mat2) (P : ℂ[X]) :
    polyAct M P = hom 10 (C (M 0 0 : ℂ) * X + C (M 0 1 : ℂ)) (C (M 1 0 : ℂ) * X + C (M 1 1 : ℂ)) P := by
  simp only [polyAct, hom_apply, LinearMap.coe_mk, AddHom.coe_mk]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem hom_polyAct (M : Mat2) (s t P : ℂ[X]) :
    hom 10 s t (polyAct M P) =
      hom 10 (C (M 0 0 : ℂ) * s + C (M 0 1 : ℂ) * t) (C (M 1 0 : ℂ) * s + C (M 1 1 : ℂ) * t) P := by
  have hlin : ∀ a b : ℂ, hom 1 s t (C a * X + C b) = C a * s + C b * t := by
    intro a b
    simp [hom_apply, Finset.sum_range_succ, coeff_add, coeff_C_mul, coeff_X, coeff_C]
    ring
  have hdeg : ∀ a b : ℂ, (C a * X + C b).natDegree ≤ 1 := fun a b => natDegree_linear_le
  rw [polyAct_eq_hom M P]
  conv_rhs => rw [hom_apply 10 _ _ P]
  conv_lhs => rw [hom_apply 10 _ _ P]
  simp only [map_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  simp only [Finset.mem_range] at hi
  rw [hom_C_mul]
  have hm := hom_mul i (10 - i) s t ((C (M 0 0 : ℂ) * X + C (M 0 1 : ℂ)) ^ i)
    ((C (M 1 0 : ℂ) * X + C (M 1 1 : ℂ)) ^ (10 - i))
    (natDegree_pow_le.trans (by nlinarith [hdeg (M 0 0 : ℂ) (M 0 1 : ℂ)]))
    (natDegree_pow_le.trans (by nlinarith [hdeg (M 1 0 : ℂ) (M 1 1 : ℂ)]))
  rw [Nat.add_sub_cancel' (by omega)] at hm
  rw [hm, hom_pow _ _ _ (hdeg _ _), hom_pow _ _ _ (hdeg _ _), hlin, hlin]

end RamanujanPetersson
