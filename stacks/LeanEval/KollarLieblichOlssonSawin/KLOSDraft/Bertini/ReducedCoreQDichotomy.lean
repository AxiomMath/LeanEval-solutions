module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.ReducedCoreField
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.ReducedCoreQAux

set_option maxSynthPendingDepth 3

/-!
# The dichotomy for one residue field

Let `F` be algebraically closed, `κ` a field essentially of finite type over `F`, and `u : ι' → κ`
such that `F[Tᵢ] → κ`, `Tᵢ ↦ uᵢ`, is formally unramified.  For `q` a power of the exponential
characteristic of `F`, either `κ = F` (i.e. `algebraMap F κ` is surjective), or the polynomial
`X ^ q + ∑ uᵢ zᵢ ^ q` is irreducible over `Frac(κ[z])`.

Proof: if `q = 1` the polynomial is linear.  Otherwise `q = pᵉ`, `e ≥ 1`, in characteristic `p`.
If all `uᵢ` are `p`-th powers, `κ` is perfect (`perfectRing_of_formallyUnramified_of_mem_range_frobenius`),
hence algebraic over `F` (`isAlgebraic_of_perfectRing_of_essFiniteType`), hence `κ = F`.  Otherwise
`-∑ uᵢ zᵢ ^ q` is not a `p`-th power (`not_isPthPower_sum_pow`) and
`irreducible_X_pow_char_pow_sub_C` applies.
-/

@[expose] public noncomputable section

universe u

namespace KLOS

open Polynomial

theorem chart_dichotomy {F : Type u} [Field F] [IsAlgClosed F] {κ : Type u} [Field κ]
    [Algebra F κ] [Algebra.EssFiniteType F κ] {ι' : Type} [Fintype ι'] (u : ι' → κ)
    (hu : (MvPolynomial.aeval u : MvPolynomial ι' F →ₐ[F] κ).toRingHom.FormallyUnramified)
    (q : ℕ) (hq : ∃ e : ℕ, q = (ringExpChar F) ^ e) :
    Function.Surjective (algebraMap F κ) ∨
      Irreducible (X ^ q + C (algebraMap (MvPolynomial ι' κ) (FractionRing (MvPolynomial ι' κ))
        (∑ i, MvPolynomial.C (u i) * MvPolynomial.X i ^ q))) := by
  obtain ⟨e, rfl⟩ := hq
  have linear : ∀ c : FractionRing (MvPolynomial ι' κ), Irreducible (X ^ 1 + C c) := fun c => by
    rw [pow_one]; exact irreducible_of_degree_eq_one (degree_X_add_C c)
  obtain ⟨p, hchar⟩ := CharP.exists F
  rcases CharP.char_is_prime_or_zero F p with hp | rfl
  · haveI : ExpChar F p := ExpChar.prime hp
    rw [ringExpChar.eq F p]
    rcases Nat.eq_zero_or_pos e with rfl | he
    · right; rw [pow_zero]; exact linear _
    haveI : Fact p.Prime := ⟨hp⟩
    haveI : CharP κ p := charP_of_injective_algebraMap (algebraMap F κ).injective p
    haveI : CharP (FractionRing (MvPolynomial ι' κ)) p :=
      charP_of_injective_algebraMap (IsFractionRing.injective (MvPolynomial ι' κ) _) p
    by_cases hall : ∀ i, u i ∈ Set.range (frobenius κ p)
    · left
      haveI := perfectRing_of_formallyUnramified_of_mem_range_frobenius (F := F) p u hu hall
      haveI := isAlgebraic_of_perfectRing_of_essFiniteType (F := F) (κ := κ) p
      exact IsAlgClosed.algebraMap_bijective_of_isIntegral.2
    · right
      push Not at hall
      obtain ⟨i0, hi0⟩ := hall
      have key : (X ^ p ^ e + C (algebraMap (MvPolynomial ι' κ) (FractionRing (MvPolynomial ι' κ))
          (∑ i, MvPolynomial.C (u i) * MvPolynomial.X i ^ p ^ e)) :
            Polynomial (FractionRing (MvPolynomial ι' κ))) =
          X ^ p ^ e - C (algebraMap (MvPolynomial ι' κ) (FractionRing (MvPolynomial ι' κ))
            (∑ i, MvPolynomial.C (-u i) * MvPolynomial.X i ^ p ^ e)) := by
        simp [sub_eq_add_neg, Finset.sum_neg_distrib]
      rw [key]
      refine irreducible_X_pow_char_pow_sub_C p e ?_
      rintro ⟨w, hw⟩
      refine not_isPthPower_sum_pow p e he (fun i => -u i) ⟨i0, ?_⟩ w hw.symm
      rintro ⟨x, hx⟩
      exact hi0 ⟨-x, by rw [map_neg, hx, neg_neg]⟩
  · haveI : CharZero F := CharP.charP_zero_iff_charZero F |>.1 hchar
    right
    rw [ringExpChar.eq_one, one_pow]
    exact linear _

end KLOS

end
