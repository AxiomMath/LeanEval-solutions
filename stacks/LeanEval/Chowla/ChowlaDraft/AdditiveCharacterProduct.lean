module

public import Mathlib
public import LeanEval.Chowla.ChowlaDraft.ReciprocalFourier

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 100000

@[expose] public section

/-! Additive characters and complete reciprocal sums on finite products.
All local components, including trivial ones, remain explicit. -/

namespace ChowlaAndTwinPrimeOverFqT

open scoped BigOperators Classical

noncomputable section

section Additive

variable {ι : Type*} {A : ι → Type*} [∀ i, AddCommMonoid (A i)]
variable {T : Type*} [CommMonoid T]

/-- Restrict an additive character to one coordinate. -/
def addCharPiLocal (ψ : AddChar (∀ i, A i) T) (i : ι) : AddChar (A i) T :=
  ψ.compAddMonoidHom (AddMonoidHom.single A i)

@[simp] theorem addCharPiLocal_apply (ψ : AddChar (∀ i, A i) T) (i : ι) (a : A i) :
    addCharPiLocal ψ i a = ψ (Pi.single i a) := rfl

variable [Fintype ι]

/-- Assemble a family of additive characters by multiplying their values. -/
def addCharPi (χ : ∀ i, AddChar (A i) T) : AddChar (∀ i, A i) T :=
  ⟨fun a => ∏ i, χ i (a i), by simp,
    fun a b => by simp [AddChar.map_add_eq_mul, Finset.prod_mul_distrib]⟩

@[simp] theorem addCharPi_apply (χ : ∀ i, AddChar (A i) T) (a : ∀ i, A i) :
    addCharPi χ a = ∏ i, χ i (a i) := rfl

/-- Every additive character is the product of its coordinate restrictions. -/
theorem addChar_eq_prod_local (ψ : AddChar (∀ i, A i) T) (a : ∀ i, A i) :
    ψ a = ∏ i, addCharPiLocal ψ i (a i) := by
  classical
  have hs (s : Finset ι) : ψ (∑ i ∈ s, Pi.single i (a i)) =
      ∏ i ∈ s, ψ (Pi.single i (a i)) := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
        rw [Finset.sum_insert hi, Finset.prod_insert hi, AddChar.map_add_eq_mul, ih]
  simpa only [Finset.univ_sum_single, addCharPiLocal_apply] using hs Finset.univ

@[simp] theorem addCharPiLocal_addCharPi (χ : ∀ i, AddChar (A i) T) (i : ι) :
    addCharPiLocal (addCharPi χ) i = χ i := by
  classical
  ext a
  rw [addCharPiLocal_apply, addCharPi_apply, Finset.prod_eq_single i]
  · simp
  · intro j _ hji
    simp [Pi.single_eq_of_ne hji]
  · simp

/-- Finite-product characters are exactly independent families of local characters. -/
def addCharPiEquiv : AddChar (∀ i, A i) T ≃ (∀ i, AddChar (A i) T) where
  toFun := addCharPiLocal
  invFun := addCharPi
  left_inv ψ := by
    ext a
    exact (addChar_eq_prod_local ψ a).symm
  right_inv χ := by
    funext i
    exact addCharPiLocal_addCharPi χ i

/-- Principality is equivalent to principality at every coordinate. -/
theorem addChar_eq_zero_iff_local (ψ : AddChar (∀ i, A i) T) :
    ψ = 0 ↔ ∀ i, addCharPiLocal ψ i = 0 := by
  constructor
  · intro h i
    subst ψ
    ext a
    simp
  · intro h
    ext a
    rw [addChar_eq_prod_local]
    simp [h]

end Additive

section CompleteSums

variable {ι : Type*} [Fintype ι] {R : ι → Type*}
variable [∀ i, CommRing (R i)] [∀ i, Fintype (R i)] [Fintype (∀ i, R i)]

/-- Independent functions on unit coordinates have independent finite sums. -/
theorem sum_units_pi_product (f : ∀ i, (R i)ˣ → ℂ) :
    (∑ u : (∀ i, R i)ˣ, ∏ i, f i ((MulEquiv.piUnits (M := R)) u i)) =
      ∏ i, ∑ v : (R i)ˣ, f i v := by
  classical
  rw [Fintype.prod_sum]
  exact (MulEquiv.piUnits (M := R)).toEquiv.sum_comp (fun u => ∏ i, f i (u i))

/-- Complete Kloosterman sums factor over a finite product of rings. -/
theorem completeKloostermanSum_pi (ψ : AddChar (∀ i, R i) ℂ) (a b : ∀ i, R i) :
    completeKloostermanSum ψ a b =
      ∏ i, completeKloostermanSum (addCharPiLocal ψ i) (a i) (b i) := by
  classical
  simp only [completeKloostermanSum]
  calc
    _ = ∑ u : (∀ i, R i)ˣ, ∏ i,
        addCharPiLocal ψ i (a i * (↑((MulEquiv.piUnits (M := R)) u i)⁻¹ : R i) +
          b i * ((MulEquiv.piUnits (M := R)) u i : R i)) := by
      apply Finset.sum_congr (by ext u; simp)
      intro u _
      rw [addChar_eq_prod_local]
      rfl
    _ = _ := sum_units_pi_product (R := R)
      (fun i u => addCharPiLocal ψ i (a i * (↑u⁻¹ : R i) + b i * (u : R i)))

/-- Absolute values retain the exact local factorization. -/
theorem norm_completeKloostermanSum_pi (ψ : AddChar (∀ i, R i) ℂ) (a b : ∀ i, R i) :
    ‖completeKloostermanSum ψ a b‖ =
      ∏ i, ‖completeKloostermanSum (addCharPiLocal ψ i) (a i) (b i)‖ := by
  rw [completeKloostermanSum_pi, norm_prod]

/-- Any valid family of local estimates multiplies to a global estimate. -/
theorem norm_completeKloostermanSum_pi_le (ψ : AddChar (∀ i, R i) ℂ)
    (a b : ∀ i, R i) (B : ι → ℝ)
    (hB : ∀ i, ‖completeKloostermanSum (addCharPiLocal ψ i) (a i) (b i)‖ ≤ B i) :
    ‖completeKloostermanSum ψ a b‖ ≤ ∏ i, B i := by
  rw [norm_completeKloostermanSum_pi]
  exact Finset.prod_le_prod₀ (fun i _ => norm_nonneg _) (fun i _ => hB i)

/-- Trivial local components contribute their full unit-group cardinalities. -/
theorem completeKloostermanSum_pi_split_trivial
    (ψ : AddChar (∀ i, R i) ℂ) (a b : ∀ i, R i) :
    completeKloostermanSum ψ a b =
      (∏ i with addCharPiLocal ψ i = 0, (Fintype.card (R i)ˣ : ℂ)) *
        ∏ i with addCharPiLocal ψ i ≠ 0,
          completeKloostermanSum (addCharPiLocal ψ i) (a i) (b i) := by
  classical
  rw [completeKloostermanSum_pi,
    ← Finset.prod_filter_mul_prod_filter_not Finset.univ
      (fun i => addCharPiLocal ψ i = 0)]
  congr 1
  apply Finset.prod_congr rfl
  intro i hi
  rw [(Finset.mem_filter.mp hi).2, completeKloostermanSum_trivial]

end CompleteSums

/-- A ring equivalence transports the complete reciprocal sum exactly. -/
theorem completeKloostermanSum_ringEquiv {A B : Type*}
    [CommRing A] [CommRing B] [Fintype A] [Fintype B]
    (e : A ≃+* B) (ψ : AddChar A ℂ) (a b : A) :
    completeKloostermanSum ψ a b =
      completeKloostermanSum (ψ.compAddMonoidHom e.symm.toAddMonoidHom) (e a) (e b) := by
  classical
  let E : Aˣ ≃* Bˣ := Units.mapEquiv e.toMulEquiv
  simp only [completeKloostermanSum, AddChar.compAddMonoidHom_apply]
  calc
    _ = ∑ v : Bˣ, ψ (a * (↑(E.symm v)⁻¹ : A) + b * (E.symm v : A)) :=
      (E.toEquiv.symm.sum_comp (fun u : Aˣ => ψ (a * (↑u⁻¹ : A) + b * (u : A)))).symm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro v _
      change ψ (a * e.symm (↑v⁻¹ : B) + b * e.symm (v : B)) =
        ψ (e.symm (e a * (↑v⁻¹ : B) + e b * (v : B)))
      simp only [map_add, map_mul, e.symm_apply_apply]

end
end ChowlaAndTwinPrimeOverFqT
