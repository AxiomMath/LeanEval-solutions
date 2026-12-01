module

public import Mathlib
public import LeanEval.Chowla.ChowlaDraft.DivisorBound
public import LeanEval.Chowla.ChowlaDraft.VaughanMobius

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 100000

@[expose] public section

/-!
# Vaughan coefficients

The short and long Vaughan coefficients built from Möbius convolutions, their divisor-bounded size, a common subexponential envelope, and normalized norm-one weights recovering them exactly.
-/

namespace ChowlaAndTwinPrimeOverFqT
open Polynomial UniqueFactorizationMonoid
open scoped Polynomial BigOperators Classical
noncomputable section
variable {F : Type*} [Field F]

/-- The convolution of the two short Möbius factors. -/
def vaughanShortCoefficient (U : ℕ) (f : F[X]) : ℂ :=
  ∑' D : monicDivisors f, if D.val.natDegree≤ U ∧ (f/D.val).natDegree≤ U then
    (moebius D.val : ℂ)*(moebius (f/D.val) : ℂ) else 0

/-- The long Möbius factor convolved with the constant-one function. -/
def vaughanLongCoefficient (U : ℕ) (f : F[X]) : ℂ :=
  ∑' D : monicDivisors f, if U< D.val.natDegree then (moebius D.val : ℂ) else 0

/-- A short convolution cannot have degree greater than twice its cutoff. -/
theorem vaughanShortCoefficient_eq_zero {f : F[X]} (hf : f.Monic) {U : ℕ}
    (hU : 2*U< f.natDegree) : vaughanShortCoefficient U f=0 := by
  have hz (D : monicDivisors f) : ¬(D.val.natDegree≤ U ∧ (f/D.val).natDegree≤ U) := by
    have hdeg := natDegree_add_monicDivisorComplement hf D
    change D.val.natDegree+(f/D.val).natDegree=f.natDegree at hdeg
    omega
  simp only [vaughanShortCoefficient,hz,ite_false,tsum_zero]

/-- A long divisor cannot occur in a polynomial whose degree is below the cutoff. -/
theorem vaughanLongCoefficient_eq_zero {f : F[X]} (hf : f.Monic) {U : ℕ}
    (hU : f.natDegree≤ U) : vaughanLongCoefficient U f=0 := by
  have hz (D : monicDivisors f) : ¬U< D.val.natDegree :=
    not_lt_of_ge ((natDegree_le_of_dvd D.prop.2 hf.ne_zero).trans hU)
  simp only [vaughanLongCoefficient,hz,ite_false,tsum_zero]

/-- Both actual Vaughan coefficients are divisor bounded; they need not have norm at most one. -/
theorem vaughan_coefficients_norm_le {f : F[X]} (hf : f.Monic) (U : ℕ) :
    ‖vaughanShortCoefficient U f‖≤ Nat.card (monicDivisors f) ∧
      ‖vaughanLongCoefficient U f‖≤ Nat.card (monicDivisors f) := by
  let := finite_monicDivisors_of_ne_zero hf.ne_zero
  let := Fintype.ofFinite (monicDivisors f)
  have hμ (g : F[X]) : ‖(moebius g : ℂ)‖≤1 := by
    unfold moebius
    split_ifs <;> simp
  constructor
  · unfold vaughanShortCoefficient
    rw [tsum_fintype]
    calc
      _ ≤ ∑ _D : monicDivisors f, (1 : ℝ) := by
        apply (norm_sum_le _ _).trans
        apply Finset.sum_le_sum
        intro D _
        split_ifs
        · rw [norm_mul]
          simpa only [one_mul] using mul_le_mul (hμ D.val) (hμ (f/D.val)) (norm_nonneg _) zero_le_one
        · simp
      _ = _ := by simp [Nat.card_eq_fintype_card]
  · unfold vaughanLongCoefficient
    rw [tsum_fintype]
    calc
      _ ≤ ∑ _D : monicDivisors f, (1 : ℝ) := by
        apply (norm_sum_le _ _).trans
        apply Finset.sum_le_sum
        intro D _
        split_ifs
        · exact hμ D.val
        · simp
      _ = _ := by simp [Nat.card_eq_fintype_card]

variable [Finite F]

/-- A common subexponential envelope, with the constant before the cutoff and polynomial. -/
theorem exists_vaughan_coefficient_envelope (η : ℝ) (hη : 0<η) :
    ∃ A : ℝ, 0< A ∧ ∀ U : ℕ, ∀ f : F[X], f.Monic →
      ‖vaughanShortCoefficient U f‖≤ A*(Nat.card F : ℝ)^(η*(f.natDegree : ℝ)) ∧
      ‖vaughanLongCoefficient U f‖≤ A*(Nat.card F : ℝ)^(η*(f.natDegree : ℝ)) := by
  obtain ⟨A,hA,hbound⟩ := card_monicDivisors_le_const_rpow (F := F) η hη
  exact ⟨A,hA,fun U f hf => ⟨(vaughan_coefficients_norm_le hf U).1.trans (hbound f hf.ne_zero),
    (vaughan_coefficients_norm_le hf U).2.trans (hbound f hf.ne_zero)⟩⟩

/-- The envelope really normalizes both weights on every fixed monic shell. -/
theorem exists_normalized_vaughan_coefficients (η : ℝ) (hη : 0<η) :
    ∃ A : ℝ, 0< A ∧ ∀ U d : ℕ, ∀ f : F[X], f.Monic → f.natDegree≤ d →
      ‖vaughanShortCoefficient U f / (A*(Nat.card F : ℝ)^(η*(d : ℝ)) : ℝ)‖≤1 ∧
      ‖vaughanLongCoefficient U f / (A*(Nat.card F : ℝ)^(η*(d : ℝ)) : ℝ)‖≤1 := by
  obtain ⟨A,hA,hbound⟩ := exists_vaughan_coefficient_envelope (F := F) η hη
  have hq : (1 : ℝ)≤ Nat.card F := by exact_mod_cast Nat.card_pos (α := F)
  refine ⟨A,hA,fun U d f hf hfd => ?_⟩
  have hE : 0< A*(Nat.card F : ℝ)^(η*(d : ℝ)) := by positivity
  have he : A*(Nat.card F : ℝ)^(η*(f.natDegree : ℝ))≤ A*(Nat.card F : ℝ)^(η*(d : ℝ)) := by
    apply mul_le_mul_of_nonneg_left _ hA.le
    apply Real.rpow_le_rpow_of_exponent_le hq
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast hfd) hη.le
  have hs := (hbound U f hf).1.trans he
  have hl := (hbound U f hf).2.trans he
  simpa only [norm_div,Complex.norm_real,Real.norm_of_nonneg hE.le,div_le_one hE] using And.intro hs hl

/-- Globally bounded short weight, set to zero outside the relevant monic degrees. -/
def normalizedVaughanShort (A η : ℝ) (U d : ℕ) (f : F[X]) : ℂ :=
  if f.Monic ∧ f.natDegree≤ d then
    vaughanShortCoefficient U f / (A*(Nat.card F : ℝ)^(η*(d : ℝ)) : ℝ) else 0

/-- Globally bounded long weight, with the same uniform normalizing factor. -/
def normalizedVaughanLong (A η : ℝ) (U d : ℕ) (f : F[X]) : ℂ :=
  if f.Monic ∧ f.natDegree≤ d then
    vaughanLongCoefficient U f / (A*(Nat.card F : ℝ)^(η*(d : ℝ)) : ℝ) else 0

/-- The actual coefficients admit globally norm-one weights and exact recovery.
This is the normalization required by the analytic Type I and Type II interfaces. -/
theorem exists_bounded_vaughan_weights (η : ℝ) (hη : 0<η) :
    ∃ A : ℝ, 0< A ∧ ∀ U d : ℕ,
      (∀ f : F[X], ‖normalizedVaughanShort A η U d f‖≤1 ∧
        ‖normalizedVaughanLong A η U d f‖≤1) ∧
      (∀ f : F[X], f.Monic → f.natDegree≤ d →
        vaughanShortCoefficient U f = (A*(Nat.card F : ℝ)^(η*(d : ℝ)) : ℝ)*normalizedVaughanShort A η U d f ∧
        vaughanLongCoefficient U f = (A*(Nat.card F : ℝ)^(η*(d : ℝ)) : ℝ)*normalizedVaughanLong A η U d f) := by
  obtain ⟨A,hA,hbound⟩ := exists_normalized_vaughan_coefficients (F := F) η hη
  refine ⟨A,hA,fun U d => ⟨?_,?_⟩⟩
  · intro f
    unfold normalizedVaughanShort normalizedVaughanLong
    split_ifs with hf
    · exact hbound U d f hf.1 hf.2
    · simp
  · intro f hf hfd
    have hE : ((A*(Nat.card F : ℝ)^(η*(d : ℝ)) : ℝ) : ℂ)≠0 := by
      have hq0 : (0 : ℝ)< Nat.card F := by exact_mod_cast Nat.card_pos (α := F)
      have hp : 0< A*(Nat.card F : ℝ)^(η*(d : ℝ)) := by positivity
      exact_mod_cast hp.ne'
    simp only [normalizedVaughanShort,normalizedVaughanLong,hf,hfd,and_self,ite_true]
    constructor <;> field_simp [hE]

end
end ChowlaAndTwinPrimeOverFqT
