module

public import Mathlib
public import LeanEval.Chowla.ChowlaDraft.ReciprocalFourier

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 100000

@[expose] public section

/-! Scalar parameterization of finite-field additive characters and degenerate
complete reciprocal sums. No square-root cancellation estimate is asserted. -/

namespace ChowlaAndTwinPrimeOverFqT

open scoped BigOperators Classical

noncomputable section

variable {K : Type*} [Field K]

/-- A nontrivial field character remains nontrivial under exactly the nonzero shifts. -/
theorem addChar_mulShift_eq_zero_iff {ψ : AddChar K ℂ} (hψ : ψ ≠ 0) (c : K) :
    ψ.mulShift c = 0 ↔ c = 0 := by
  by_cases hc : c = 0
  · simp [hc, AddChar.one_eq_zero]
  · constructor
    · intro h
      have h' : ψ.mulShift c = 1 := h.trans AddChar.one_eq_zero.symm
      exact (hψ (((ψ.mulShift_unit_eq_one_iff (isUnit_iff_ne_zero.mpr hc)).mp h').trans
        AddChar.one_eq_zero)).elim
    · exact fun h => (hc h).elim

/-- Scalar shifts of a nontrivial field character are distinct. -/
theorem addChar_mulShift_injective {ψ : AddChar K ℂ} (hψ : ψ ≠ 0) :
    Function.Injective ψ.mulShift := by
  intro c d hcd
  have hs : ψ.mulShift (c - d) = 0 := by
    ext x
    have hx : ψ (c * x) = ψ (d * x) := congrArg (fun χ : AddChar K ℂ => χ x) hcd
    simp only [AddChar.mulShift_apply, sub_mul, AddChar.map_sub_eq_div, hx]
    exact div_self (ψ.val_isUnit (d * x)).ne_zero
  exact sub_eq_zero.mp ((addChar_mulShift_eq_zero_iff hψ (c-d)).mp hs)

variable [Fintype K]

/-- Every additive character is a unique scalar shift of a fixed nontrivial one. -/
theorem addChar_mulShift_bijective {ψ : AddChar K ℂ} (hψ : ψ ≠ 0) :
    Function.Bijective ψ.mulShift := by
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  exact ⟨addChar_mulShift_injective hψ, AddChar.card_eq.symm⟩

/-- The canonical scalar parameterization attached to a chosen nontrivial character. -/
def finiteFieldAddCharEquiv (ψ : AddChar K ℂ) (hψ : ψ ≠ 0) : K ≃ AddChar K ℂ :=
  Equiv.ofBijective ψ.mulShift (addChar_mulShift_bijective hψ)

@[simp] theorem finiteFieldAddCharEquiv_apply (ψ : AddChar K ℂ) (hψ : ψ ≠ 0)
    (c x : K) : finiteFieldAddCharEquiv ψ hψ c x = ψ (c*x) := rfl

/-- Existence and uniqueness without exposing the equivalence's inverse choice. -/
theorem existsUnique_addChar_mulShift (ψ : AddChar K ℂ) (hψ : ψ ≠ 0)
    (χ : AddChar K ℂ) : ∃! c : K, ψ.mulShift c = χ := by
  obtain ⟨c, hc⟩ := (addChar_mulShift_bijective hψ).surjective χ
  exact ⟨c, hc, fun d hd => (addChar_mulShift_injective hψ) (hd.trans hc.symm)⟩

/-- Nontrivial additive orthogonality with the zero element removed. -/
theorem sum_units_addChar_eq_neg_one (ψ : AddChar K ℂ) (hψ : ψ ≠ 0) :
    (∑ u : Kˣ, ψ (u : K)) = -1 := by
  classical
  have hu : (∑ u : Kˣ, ψ (u : K)) = ∑ x ∈ Finset.univ.erase (0 : K), ψ x := by
    calc
      _ = ∑ x : {x : K // x ≠ 0}, ψ x.val :=
        unitsEquivNeZero.sum_comp (fun x : {x : K // x ≠ 0} => ψ x.val)
      _ = _ := (Finset.sum_subtype (Finset.univ.erase (0 : K))
        (fun x => by simp) ψ).symm
  rw [hu]
  have hs := Finset.sum_erase_add Finset.univ ψ (Finset.mem_univ (0 : K))
  have hz : (∑ x : K, ψ x) = 0 := AddChar.sum_eq_zero_iff_ne_zero.mpr hψ
  rw [hz] at hs
  simpa using eq_neg_of_add_eq_zero_left hs

/-- With both coefficients zero, every additive character gives the full unit count. -/
@[simp] theorem completeKloostermanSum_zero_zero (ψ : AddChar K ℂ) :
    completeKloostermanSum ψ 0 0 = (Fintype.card K - 1 : ℕ) := by
  classical
  simp [completeKloostermanSum, Fintype.card_units]

/-- A nonzero linear coefficient and zero reciprocal coefficient give minus one. -/
theorem completeKloostermanSum_zero_left (ψ : AddChar K ℂ) (hψ : ψ ≠ 0)
    {b : K} (hb : b ≠ 0) : completeKloostermanSum ψ 0 b = -1 := by
  have hshift : ψ.mulShift b ≠ 0 := fun h => hb ((addChar_mulShift_eq_zero_iff hψ b).mp h)
  simpa only [completeKloostermanSum, zero_mul, zero_add, AddChar.mulShift_apply] using
    sum_units_addChar_eq_neg_one (ψ.mulShift b) hshift

/-- Inversion of units exchanges the reciprocal and linear coefficients. -/
theorem completeKloostermanSum_comm (ψ : AddChar K ℂ) (a b : K) :
    completeKloostermanSum ψ a b = completeKloostermanSum ψ b a := by
  unfold completeKloostermanSum
  have hi := Equiv.sum_comp (Equiv.inv Kˣ)
    (fun u : Kˣ => ψ (a * (↑u⁻¹ : K) + b * (u : K)))
  simpa only [Equiv.inv_apply, inv_inv, add_comm] using hi.symm

/-- A nonzero reciprocal coefficient and zero linear coefficient give minus one. -/
theorem completeKloostermanSum_zero_right (ψ : AddChar K ℂ) (hψ : ψ ≠ 0)
    {a : K} (ha : a ≠ 0) : completeKloostermanSum ψ a 0 = -1 := by
  rw [completeKloostermanSum_comm]
  exact completeKloostermanSum_zero_left ψ hψ ha

section Scaling

variable {R : Type*} [CommRing R] [Fintype R]

/-- Scaling a character scales both coefficients, including when the scalar is zero. -/
theorem completeKloostermanSum_mulShift (ψ : AddChar R ℂ) (c a b : R) :
    completeKloostermanSum (ψ.mulShift c) a b =
      completeKloostermanSum ψ (c*a) (c*b) := by
  simp only [completeKloostermanSum, AddChar.mulShift_apply, mul_add, mul_assoc]

/-- Two possibly different additive characters in the two reciprocal phases. -/
def mixedKloostermanSum (ψ χ : AddChar R ℂ) (a b : R) : ℂ :=
  ∑ u : Rˣ, ψ (a * (↑u⁻¹ : R)) * χ (b * (u : R))

/-- In a mixed phase only the coefficient attached to the shifted character scales. -/
theorem mixedKloostermanSum_mulShift_left (ψ : AddChar R ℂ) (c a b : R) :
    mixedKloostermanSum (ψ.mulShift c) ψ a b =
      completeKloostermanSum ψ (c*a) b := by
  simp only [mixedKloostermanSum, completeKloostermanSum, AddChar.mulShift_apply,
    AddChar.map_add_eq_mul, mul_assoc]

end Scaling
end
end ChowlaAndTwinPrimeOverFqT
