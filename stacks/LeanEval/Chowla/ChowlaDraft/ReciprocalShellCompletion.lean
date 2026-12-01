import Mathlib
import LeanEval.Chowla.ChowlaDraft.ReciprocalMonicShell

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 100000

/-!
# Completion of short reciprocal shells

Short-range counterpart of the shell completion: monic residue fibres are cosets for degrees `ℓ` below `deg M`, yielding `reciprocalMonicShell_short` in terms of complete Kloosterman sums.
-/

section

namespace ChowlaAndTwinPrimeOverFqT
open Polynomial UniqueFactorizationMonoid
open scoped Polynomial BigOperators Classical
noncomputable section
variable {F : Type*} [Field F] [Finite F]

omit [Finite F] in
/-- A monic representative is precisely a point in the leading-monomial coset. -/
theorem exists_monic_quotient_iff_coset (M : F[X]) (ℓ : ℕ) (r : AdjoinRoot M) :
    (∃ f : MonicDegree F ℓ, AdjoinRoot.mk M f.val=r) ↔
      r-AdjoinRoot.mk M (X^ℓ)∈primeProgressionLowDegreeSubgroup M ℓ := by
  obtain ⟨a,rfl⟩ := AdjoinRoot.mk_surjective r
  have he := exists_primeProgressionFactor_iff_coset (M := M) isCoprime_one_left a ℓ
  simpa only [one_mul,← AdjoinRoot.mk_eq_mk,primeProgressionReciprocalResidue,
    map_one,Ring.inverse_one] using he

omit [Finite F] in
/-- A short monic residue fiber has cardinality zero or one, with the exact coset test. -/
theorem card_monic_quotient_fiber_short {M : F[X]} (hM : M.Monic) {ℓ : ℕ}
    (hℓ : ℓ< M.natDegree) (r : AdjoinRoot M) :
    Nat.card {f : MonicDegree F ℓ // AdjoinRoot.mk M f.val=r} =
      if r-AdjoinRoot.mk M (X^ℓ)∈primeProgressionLowDegreeSubgroup M ℓ then 1 else 0 := by
  have hsub : Subsingleton {f : MonicDegree F ℓ // AdjoinRoot.mk M f.val=r} :=
    ⟨fun f g => Subtype.ext (primeProgression_monic_mk_injective hM hℓ (f.prop.trans g.prop.symm))⟩
  split_ifs with hr
  · obtain ⟨f,hf⟩ := (exists_monic_quotient_iff_coset M ℓ r).mpr hr
    exact Nat.card_eq_one_iff_unique.mpr ⟨hsub,⟨⟨f,hf⟩⟩⟩
  · let : IsEmpty {f : MonicDegree F ℓ // AdjoinRoot.mk M f.val=r} :=
      ⟨fun f => hr ((exists_monic_quotient_iff_coset M ℓ r).mp ⟨f.val,f.prop⟩)⟩
    exact Nat.card_eq_zero.mpr (Or.inl inferInstance)

/-- A short shell is the affine low-degree coset, for every residue weight. -/
theorem tsum_monic_residue_weight_short {M : F[X]} [Fintype (AdjoinRoot M)]
    (hM : M.Monic) {ℓ : ℕ} (hℓ : ℓ< M.natDegree) (w : AdjoinRoot M → ℂ) :
    (∑' f : MonicDegree F ℓ, w (AdjoinRoot.mk M f.val)) =
      ∑ r : AdjoinRoot M, if r-AdjoinRoot.mk M (X^ℓ)∈primeProgressionLowDegreeSubgroup M ℓ
        then w r else 0 := by
  let := Fintype.ofFinite (MonicDegree F ℓ)
  rw [tsum_fintype,← Fintype.sum_fiberwise' (fun f : MonicDegree F ℓ => AdjoinRoot.mk M f.val) w]
  apply Finset.sum_congr rfl
  intro r _
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,←Nat.card_eq_fintype_card,
    card_monic_quotient_fiber_short hM hℓ]
  split_ifs <;> simp

local instance reciprocalCompletionPrimeFact {M : F[X]} (P : polynomialPrimeFactor M) :
    Fact (Irreducible (P : F[X])) := ⟨polynomialPrimeFactor_irreducible M P⟩
local instance reciprocalCompletionPrimeFinite {M : F[X]} (P : polynomialPrimeFactor M) :
    Finite (AdjoinRoot (P : F[X])) :=
  finite_quotient_span_polynomial (polynomialPrimeFactor_irreducible M P).ne_zero
local instance reciprocalCompletionPrimeFintype {M : F[X]} (P : polynomialPrimeFactor M) :
    Fintype (AdjoinRoot (P : F[X])) := Fintype.ofFinite _

/-- A unit reciprocal coefficient eliminates every exceptional local gcd factor. -/
theorem norm_completeKloostermanSum_unit_le {M : F[X]} [Fintype (AdjoinRoot M)]
    (hM : M.Monic) (hsM : Squarefree M)
    (hWeil : ∀ P : polynomialPrimeFactor M, FiniteFieldKloostermanWeilBound (AdjoinRoot (P : F[X])))
    {ψ : AddChar (AdjoinRoot M) ℂ} (hψ : ψ.IsPrimitive)
    {b : AdjoinRoot M} (hb : IsUnit b) (t : AdjoinRoot M) :
    ‖completeKloostermanSum ψ b t‖≤
      2^Fintype.card (polynomialPrimeFactor M)*(Nat.card F : ℝ)^((M.natDegree : ℝ)/2) := by
  let e : AdjoinRoot M ≃+* (∀ P : polynomialPrimeFactor M, AdjoinRoot (P : F[X])) :=
    squarefreePolynomialCRT hM hsM
  have hb' (P : polynomialPrimeFactor M) : e b P≠0 :=
    isUnit_iff_ne_zero.mp ((hb.map e.toMonoidHom).map (Pi.evalMonoidHom _ P))
  have h := norm_completeKloostermanSum_ringEquiv_le_conductor e hWeil hψ b t
  simpa only [hb',false_and,Finset.filter_false,Finset.prod_empty,Real.sqrt_one,mul_one,
    prod_polynomialPrimeFactor_card,sum_polynomialPrimeFactor_degrees hM hsM,
    sqrt_natCard_pow_degree] using h

/-- Primitive affine-shell completion has no cardinality loss from the Fourier average. -/
theorem reciprocalMonicShell_short {M : F[X]} [Fintype (AdjoinRoot M)]
    (hM : M.Monic) (hsM : Squarefree M)
    (hWeil : ∀ P : polynomialPrimeFactor M, FiniteFieldKloostermanWeilBound (AdjoinRoot (P : F[X])))
    {ψ : AddChar (AdjoinRoot M) ℂ} (hψ : ψ.IsPrimitive)
    {b : AdjoinRoot M} (hb : IsUnit b) {ℓ : ℕ} (hℓ : ℓ< M.natDegree) :
    ‖reciprocalMonicShell M ψ b ℓ‖≤
      2^Fintype.card (polynomialPrimeFactor M)*(Nat.card F : ℝ)^((M.natDegree : ℝ)/2) := by
  let w : AdjoinRoot M → ℂ := fun r => if IsUnit r then ψ (b*Ring.inverse r) else 0
  have he : reciprocalMonicShell M ψ b ℓ =
      ∑ r : AdjoinRoot M, if r-AdjoinRoot.mk M (X^ℓ)∈primeProgressionLowDegreeSubgroup M ℓ
        then w r else 0 := by
    calc
      _ = ∑' f : MonicDegree F ℓ, w (AdjoinRoot.mk M f.val) := by
        unfold reciprocalMonicShell
        apply tsum_congr
        intro f
        exact ite_cond_congr rfl
      _ = _ := tsum_monic_residue_weight_short hM hℓ w
  rw [he]
  apply weighted_coset_fourier_norm_le
  intro χ
  obtain ⟨t,ht⟩ := (primitive_addChar_mulShift_bijective hψ).surjective χ
  rw [←ht]
  have hs : (∑ r : AdjoinRoot M, w r*ψ.mulShift t r) = completeKloostermanSum ψ b t := by
    simp only [w,ite_mul,zero_mul]
    rw [sum_ite_isUnit_eq_sum_units]
    simp only [completeKloostermanSum,AddChar.mulShift_apply,AddChar.map_add_eq_mul,Ring.inverse_unit]
  rw [hs]
  exact norm_completeKloostermanSum_unit_le hM hsM hWeil hψ hb t

end
end ChowlaAndTwinPrimeOverFqT
