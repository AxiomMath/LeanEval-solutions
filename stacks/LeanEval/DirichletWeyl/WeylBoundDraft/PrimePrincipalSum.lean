module

public import LeanEval.DirichletWeyl.WeylBoundDraft.LocalCharacterSum
public import Mathlib.NumberTheory.JacobiSum.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
import Mathlib

set_option maxSynthPendingDepth 3

@[expose] public section

namespace DirichletWeylBound
namespace PrimePrincipal

open Complex
local notation "conj" => starRingEnd ℂ

variable {p : ℕ} [Fact p.Prime]

/-- The adjacent-character ratio in the complete sum. -/
noncomputable def ratio (χ : DirichletCharacter ℂ p) (t : ZMod p) : ℂ :=
  χ t * conj (χ (t + 1))

omit [Fact p.Prime] in
lemma conj_character (χ : DirichletCharacter ℂ p) (t : ZMod p) :
    conj (χ t) = (χ t)⁻¹ := by
  exact (MulChar.star_apply' χ t).trans (MulChar.inv_apply_eq_inv' χ t)

lemma character_inv (χ : DirichletCharacter ℂ p) (t : ZMod p) :
    χ t⁻¹ = (χ t)⁻¹ := by
  rw [← MulChar.inv_apply', MulChar.inv_apply_eq_inv']

@[simp] lemma ratio_zero (χ : DirichletCharacter ℂ p) : ratio χ 0 = 0 := by
  simp [ratio, MulChar.map_zero]

@[simp] lemma ratio_neg_one (χ : DirichletCharacter ℂ p) : ratio χ (-1) = 0 := by
  simp [ratio, MulChar.map_zero]

/-- The Möbius character sum, obtained from the exact inverse Jacobi sum. -/
theorem sum_ratio (χ : DirichletCharacter ℂ p) (hχ : χ ≠ 1) :
    ∑ t : ZMod p, ratio χ t = -1 := by
  have hneg : χ (-1) * χ (-1) = 1 := by rw [← map_mul]; simp
  calc
    _ = ∑ x : ZMod p, ratio χ (-x) := (Equiv.sum_comp (Equiv.neg _) _).symm
    _ = χ (-1) * jacobiSum χ χ⁻¹ := by
      unfold jacobiSum
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro x _
      have he : -x + 1 = 1 - x := by ring
      rw [ratio, he, ← neg_one_mul x, map_mul]
      change χ (-1) * χ x * conj (χ (1-x)) = χ (-1) * (χ x * χ⁻¹ (1-x))
      rw [conj_character, MulChar.inv_apply_eq_inv']
      ring
    _ = -1 := by rw [jacobiSum_nontrivial_inv hχ, mul_neg, hneg]

lemma ratio_product (χ : DirichletCharacter ℂ p) (t u : ZMod p) :
    χ t * conj (χ (t+1)) * conj (χ u) * χ (u+1) = ratio χ t * conj (ratio χ u) := by
  simp only [ratio, map_mul, Complex.conj_conj]
  ring

/-- Exact value of the deleted hyperbola term, including both exceptional residues. -/
lemma ratio_inverse_product (χ : DirichletCharacter ℂ p) (t : ZMod p) :
    ratio χ t * conj (ratio χ t⁻¹) = if t = -1 then 0 else χ t := by
  classical
  by_cases ht : t = 0
  · simp [ht, MulChar.map_zero]
  by_cases ht1 : t = -1
  · simp [ht1]
  have htv : χ t ≠ 0 := MulChar.apply_ne_zero_iff.mpr (isUnit_iff_ne_zero.mpr ht)
  have ht1v : χ (t+1) ≠ 0 := MulChar.apply_ne_zero_iff.mpr
    (isUnit_iff_ne_zero.mpr (by simpa [add_eq_zero_iff_eq_neg] using ht1))
  have hi : t⁻¹ + 1 = (t+1)*t⁻¹ := by field_simp; ring
  simp only [ratio, map_mul, Complex.conj_conj, ite_eq_right ht1]
  rw [hi, map_mul, character_inv, map_inv₀, conj_character, conj_character]
  field_simp

/-- Summing the exceptional hyperbola gives the negative value at `-1`. -/
theorem sum_ratio_inverse_product (χ : DirichletCharacter ℂ p) (hχ : χ ≠ 1) :
    ∑ t : ZMod p, ratio χ t * conj (ratio χ t⁻¹) = -χ (-1) := by
  classical
  simp_rw [ratio_inverse_product]
  have he (t : ZMod p) : (if t = -1 then 0 else χ t) = χ t - if t = -1 then χ t else 0 := by
    split_ifs <;> simp
  simp_rw [he]
  rw [Finset.sum_sub_distrib, MulChar.sum_eq_zero_of_ne_one hχ]
  simp

lemma principal_value (z : ZMod p) :
    (1 : DirichletCharacter ℂ p) z = if z = 0 then 0 else 1 := by
  classical
  by_cases hz : z = 0
  · simp [hz, MulChar.map_zero]
  · rw [ite_eq_right hz]
    exact MulChar.one_apply (isUnit_iff_ne_zero.mpr hz)

lemma sum_principal_slice (χ : DirichletCharacter ℂ p) (t : ZMod p) :
    (∑ u : ZMod p, ratio χ t * conj (ratio χ u) * (1 : DirichletCharacter ℂ p) (u*t-1)) =
      ratio χ t * conj (∑ u : ZMod p, ratio χ u) - ratio χ t * conj (ratio χ t⁻¹) := by
  classical
  by_cases ht : t = 0
  · simp [ht]
  have heq (u : ZMod p) : u*t-1 = 0 ↔ u = t⁻¹ := by
    rw [sub_eq_zero, ← eq_div_iff ht, one_div]
  have he (u : ZMod p) :
      ratio χ t * conj (ratio χ u) * (1 : DirichletCharacter ℂ p) (u*t-1) =
        ratio χ t * conj (ratio χ u) -
          if u = t⁻¹ then ratio χ t * conj (ratio χ u) else 0 := by
    simp only [principal_value, heq]
    split_ifs <;> simp
  simp_rw [he]
  rw [Finset.sum_sub_distrib, map_sum, Finset.mul_sum]
  simp

/-- The complete sum with a principal auxiliary character splits off one hyperbola. -/
lemma localCharacterSum_principal_eq_difference (χ : DirichletCharacter ℂ p) :
    localCharacterSum χ 1 =
      (∑ t : ZMod p, ratio χ t) * conj (∑ t : ZMod p, ratio χ t) -
        ∑ t : ZMod p, ratio χ t * conj (ratio χ t⁻¹) := by
  unfold localCharacterSum
  simp_rw [ratio_product, sum_principal_slice]
  rw [Finset.sum_sub_distrib, Finset.sum_mul]

/-- The exact prime-field principal-auxiliary-character evaluation. -/
theorem localCharacterSum_principal (χ : DirichletCharacter ℂ p) (hχ : χ ≠ 1) :
    localCharacterSum χ 1 = 1 + χ (-1) := by
  rw [localCharacterSum_principal_eq_difference, sum_ratio χ hχ,
    sum_ratio_inverse_product χ hχ]
  simp

/-- The principal auxiliary case is bounded by two, independently of the prime. -/
theorem norm_localCharacterSum_principal_le_two (χ : DirichletCharacter ℂ p) (hχ : χ ≠ 1) :
    ‖localCharacterSum χ 1‖ ≤ 2 := by
  rw [localCharacterSum_principal χ hχ]
  calc
    _ ≤ ‖(1 : ℂ)‖ + ‖χ (-1)‖ := norm_add_le _ _
    _ ≤ 2 := by rw [norm_one]; linarith [χ.norm_le_one (-1)]

end PrimePrincipal
end DirichletWeylBound
