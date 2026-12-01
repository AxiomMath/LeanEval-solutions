import Mathlib
import LeanEval.Chowla.ChowlaDraft.KloostermanConductorBound
import LeanEval.Chowla.ChowlaDraft.PrimeProgressionFourier

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 100000

/-!
# Monic reciprocal shell sums

Defines `reciprocalMonicShell M ψ`, the sum of an additive character of `1/f` over monic `f` of fixed degree, and relates the long-range shell to complete Kloosterman-type sums over `AdjoinRoot M`.
-/

section

namespace ChowlaAndTwinPrimeOverFqT

open Polynomial UniqueFactorizationMonoid
open scoped Polynomial BigOperators Classical

noncomputable section

/-- A unit-supported residue sum is exactly a sum indexed by units. -/
theorem sum_ite_isUnit_eq_sum_units {R : Type*} [CommRing R] [Fintype R]
    (w : R → ℂ) : (∑ r : R, if IsUnit r then w r else 0) = ∑ u : Rˣ, w (u : R) := by
  rw [← Finset.sum_filter]
  symm
  apply Finset.sum_bij (fun (u : Rˣ) _ => (u : R))
  · intro u _
    simp only [Finset.mem_filter,Finset.mem_univ,true_and]
    exact u.isUnit
  · intro u _ v _ huv
    exact Units.val_injective huv
  · intro r hr
    obtain ⟨u,hu⟩ := (Finset.mem_filter.mp hr).2
    exact ⟨u,Finset.mem_univ _,hu⟩
  · intro u _
    rfl

variable {F : Type*} [Field F] [Finite F]

omit [Finite F] in
/-- Every long monic shell has the same number of representatives of each residue. -/
theorem card_monic_quotient_fiber_eq {M : F[X]} (hM : M.Monic) {ℓ : ℕ}
    (hℓ : M.natDegree ≤ ℓ) (r : AdjoinRoot M) :
    Nat.card {f : MonicDegree F ℓ // AdjoinRoot.mk M f.val = r} =
      Nat.card F ^ (ℓ-M.natDegree) := by
  obtain ⟨a,rfl⟩ := AdjoinRoot.mk_surjective r
  let e : {f : MonicDegree F ℓ // AdjoinRoot.mk M f.val = AdjoinRoot.mk M a} ≃
      {f : F[X] // f.Monic ∧ f.natDegree=ℓ ∧ M∣f+(-a)} :=
    { toFun := fun f => ⟨f.val.val,f.val.prop.1,f.val.prop.2,
        by simpa only [sub_eq_add_neg] using AdjoinRoot.mk_eq_mk.mp f.prop⟩
      invFun := fun f => ⟨⟨f.val,f.prop.1,f.prop.2.1⟩,
        AdjoinRoot.mk_eq_mk.mpr (by simpa only [sub_eq_add_neg] using f.prop.2.2)⟩
      left_inv := fun f => rfl
      right_inv := fun f => rfl }
  rw [Nat.card_congr e]
  change Nat.card ↥{f : F[X] | f.Monic ∧ f.natDegree=ℓ ∧ M∣f+(-a)} = _
  rw [Nat.card_coe_set_eq]
  exact ncard_monic_dvd_add hM hℓ (-a)

/-- An arbitrary residue weight on a long monic shell is a uniform complete sum. -/
theorem tsum_monic_residue_weight_eq {M : F[X]} [Fintype (AdjoinRoot M)]
    (hM : M.Monic) {ℓ : ℕ} (hℓ : M.natDegree ≤ ℓ) (w : AdjoinRoot M → ℂ) :
    (∑' f : MonicDegree F ℓ, w (AdjoinRoot.mk M f.val)) =
      (Nat.card F : ℂ)^(ℓ-M.natDegree) * ∑ r : AdjoinRoot M, w r := by
  let := Fintype.ofFinite (MonicDegree F ℓ)
  rw [tsum_fintype, ← Fintype.sum_fiberwise' (fun f : MonicDegree F ℓ => AdjoinRoot.mk M f.val) w]
  simp only [Finset.sum_const, Finset.card_univ,nsmul_eq_mul,←Nat.card_eq_fintype_card,
    card_monic_quotient_fiber_eq hM hℓ,Nat.cast_pow,Finset.mul_sum]

/-- Reciprocal shell with invertibility enforced before evaluating the total inverse. -/
def reciprocalMonicShell (M : F[X]) (ψ : AddChar (AdjoinRoot M) ℂ)
    (b : AdjoinRoot M) (ℓ : ℕ) : ℂ :=
  ∑' f : MonicDegree F ℓ, if IsUnit (AdjoinRoot.mk M f.val) then
    ψ (b*Ring.inverse (AdjoinRoot.mk M f.val)) else 0

/-- Long shells reduce exactly to the complete reciprocal unit sum. -/
theorem reciprocalMonicShell_eq_complete {M : F[X]} [Fintype (AdjoinRoot M)]
    (hM : M.Monic) (ψ : AddChar (AdjoinRoot M) ℂ) (b : AdjoinRoot M)
    {ℓ : ℕ} (hℓ : M.natDegree≤ℓ) :
    reciprocalMonicShell M ψ b ℓ = (Nat.card F : ℂ)^(ℓ-M.natDegree)*
      completeKloostermanSum ψ b 0 := by
  let w : AdjoinRoot M → ℂ := fun r => if IsUnit r then ψ (b*Ring.inverse r) else 0
  have hw : reciprocalMonicShell M ψ b ℓ = ∑' f : MonicDegree F ℓ, w (AdjoinRoot.mk M f.val) := by
    unfold reciprocalMonicShell
    apply tsum_congr
    intro f
    exact ite_cond_congr rfl
  rw [hw]
  calc
    _ = (Nat.card F : ℂ)^(ℓ-M.natDegree) *
        ∑ r : AdjoinRoot M, if IsUnit r then ψ (b*Ring.inverse r) else 0 :=
      tsum_monic_residue_weight_eq hM hℓ (fun r => if IsUnit r then ψ (b*Ring.inverse r) else 0)
    _ = _ := by
      rw [sum_ite_isUnit_eq_sum_units]
      simp only [completeKloostermanSum,Ring.inverse_unit,zero_mul,add_zero]

local instance reciprocalShellPrimeFact {M : F[X]} (P : polynomialPrimeFactor M) :
    Fact (Irreducible (P : F[X])) := ⟨polynomialPrimeFactor_irreducible M P⟩
local instance reciprocalShellPrimeFinite {M : F[X]} (P : polynomialPrimeFactor M) :
    Finite (AdjoinRoot (P : F[X])) :=
  finite_quotient_span_polynomial (polynomialPrimeFactor_irreducible M P).ne_zero
local instance reciprocalShellPrimeFintype {M : F[X]} (P : polynomialPrimeFactor M) :
    Fintype (AdjoinRoot (P : F[X])) := Fintype.ofFinite _

omit [Finite F] in
/-- The sign of a squarefree polynomial is the parity of its distinct CRT factors. -/
theorem moebius_eq_neg_one_pow_primeFactor_card {M : F[X]} (hsM : Squarefree M) :
    moebius M = (-1 : ℤ)^Fintype.card (polynomialPrimeFactor M) := by
  rw [hsM.moebius_eq]
  congr 1
  rw [Fintype.card_coe,Multiset.toFinset_card_of_nodup (normalizedFactors_nodup hsM.isRadical)]
  simp [normalizedFactors]

/-- Primitive reciprocal Ramanujan sum for a squarefree polynomial modulus.
The statement includes the unit modulus, where the CRT product is empty. -/
theorem complete_reciprocal_eq_moebius {M : F[X]} [Fintype (AdjoinRoot M)]
    (hM : M.Monic) (hsM : Squarefree M) {ψ : AddChar (AdjoinRoot M) ℂ}
    (hψ : ψ.IsPrimitive) {b : AdjoinRoot M} (hb : IsUnit b) :
    completeKloostermanSum ψ b 0 = (moebius M : ℂ) := by
  let e : AdjoinRoot M ≃+* (∀ P : polynomialPrimeFactor M, AdjoinRoot (P : F[X])) :=
    squarefreePolynomialCRT hM hsM
  let χ := ψ.compAddMonoidHom e.symm.toAddMonoidHom
  have hχ : χ.IsPrimitive := (addChar_ringEquiv_isPrimitive_iff e.symm ψ).mpr hψ
  have hlocal := (fieldProduct_addChar_isPrimitive_iff χ).mp hχ
  rw [completeKloostermanSum_ringEquiv e,completeKloostermanSum_pi]
  have he (P : polynomialPrimeFactor M) :
      completeKloostermanSum (addCharPiLocal χ P) (e b P) (e 0 P) = -1 := by
    have hu : IsUnit (e b P) := (hb.map e.toMonoidHom).map (Pi.evalMonoidHom _ P)
    simpa only [map_zero,Pi.zero_apply] using
      completeKloostermanSum_zero_right (addCharPiLocal χ P) (hlocal P)
        (isUnit_iff_ne_zero.mp hu)
  change (∏ P : polynomialPrimeFactor M, completeKloostermanSum (addCharPiLocal χ P) (e b P) (e 0 P)) = _
  simp_rw [he]
  rw [moebius_eq_neg_one_pow_primeFactor_card hsM]
  simp

/-- The exact long-shell identity, with no local Weil hypothesis. -/
theorem reciprocalMonicShell_long {M : F[X]} [Fintype (AdjoinRoot M)]
    (hM : M.Monic) (hsM : Squarefree M) {ψ : AddChar (AdjoinRoot M) ℂ}
    (hψ : ψ.IsPrimitive) {b : AdjoinRoot M} (hb : IsUnit b) {ℓ : ℕ}
    (hℓ : M.natDegree≤ℓ) :
    reciprocalMonicShell M ψ b ℓ = (Nat.card F : ℂ)^(ℓ-M.natDegree)*(moebius M : ℂ) := by
  rw [reciprocalMonicShell_eq_complete hM ψ b hℓ,complete_reciprocal_eq_moebius hM hsM hψ hb]

end
end ChowlaAndTwinPrimeOverFqT
