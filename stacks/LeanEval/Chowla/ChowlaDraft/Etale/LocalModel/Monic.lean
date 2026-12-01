
import LeanEval.Chowla.ChowlaDraft.Etale.LocalModel.Basic
import LeanEval.Chowla.ChowlaDraft.Etale.LocalModel.MonicDatum
import LeanEval.Chowla.ChowlaDraft.Etale.PowerSumMultiset
import LeanEval.Chowla.ChowlaDraft.Etale.LocalModel.MonicConcentration

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 100000

/-!
# The monic interval (node MON)

For `k` algebraically closed and algebraic over a finite field `F₀`, `αs` distinct points of `k`
(`m = #αs`) and `t ≤ m`, the monic interval
`U = {h ∈ 𝔸^t : ∏_{α} (h(α) + α^t) ≠ 0} = U_{fibrePoly (rootsNorm αs t) 1}`
(the polynomials `T^t + h`, `deg h < t`, prime to `g = ∏ (T - α)`) with its quadratic Kummer sheaf has
`H^i_c(U, L) = 0` for `i ≠ t` and `dim H^t_c(U, L) ≤ binom(m - 1, t)`.

This replaces Lemma 2.3 of Sawin–Shusterman: concentration from `CONC`
(`GenPosArrangement.isZero_Hc_of_ne`, Arrangement/Concentration.lean: the closure in `ℙ^t` of the
hyperplanes `h(α) + α^t = 0` together with the hyperplane at infinity is in general position) and the
dimension from point counts (DPC): over `𝔽_{q^n}` the signed sums of the trace function are
`(-1)^t e_t(β^n)` for the `≤ m - 1` inverse roots `β` of `L(χ_g, u)` (ShortInterval/ExtensionPointCounts.lean,
L1), so a Frobenius datum as in the Vandermonde case (LocalModel/Central.lean,
`exists_frobenius_datum_vandermonde`) and `finrank_le_card_of_trace_pow_eq` (PowerSumMultiset.lean)
give the bound.
-/

section

namespace ChowlaDraft
namespace LocalModel

open MvPolynomial

universe u

variable {k : Type u} [Field k] {ℓ : ℕ} [Fact ℓ.Prime]

/-- **MON-a: concentration.** `H^i_c(U, L) = 0` for `i ≠ t` on the monic interval.
Proof: realise `U` as the complement of a general-position arrangement in `ℙ^t`: the forms
`ℓ_α = α^t x₀ + ∑_{j<t} α^j x_{j+1}` (`α ∈ αs`) and `x₀`; any `t + 1` of them are independent
(Vandermonde; with `x₀`: a monic polynomial of degree `t` has at most `t` roots). The Kummer sheaf of
`∏ ℓ_α / x₀^m` has odd multiplicities along every `ℓ_α`, and along `x₀` the multiplicity `m`:
for `m` odd use the arrangement with all `m + 1` forms (`GenPosArrangement.isZero_Hc_of_ne`); for `m` even
`L` extends over `H_∞` and one uses the excision triangle for `H_∞ ∩ U' ⊂ U'`, `U' = ℙ^t ∖ ⋃ H_α`
(Arrangement/Variants.lean; BLUEPRINT-SS21.md node CONC, "Variant"). -/
theorem hc_rootsNorm_one_concentration [IsAlgClosed k] (hℓ2 : ℓ ≠ 2) (hℓK : IsUnit (ℓ : k))
    (hk : ringChar k ≠ 2) {αs : Multiset k} (hnd : αs.Nodup) {t : ℕ}
    (htd : t ≤ Multiset.card αs) (i : ℤ) (hi : i ≠ t) :
    Subsingleton (Kummer.Hc k ℓ (fibrePoly (rootsNorm αs t) 1) hk i) := by
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · exact subsingleton_Hc_monic_zero hk i (by exact_mod_cast hi)
  rcases Nat.even_or_odd (Multiset.card αs) with he | ho
  · rcases htd.eq_or_lt with h | h
    · exact subsingleton_Hc_monic_of_even_eq hℓ2 hk hnd ht h he i
    · rcases Nat.lt_or_ge t 2 with h2 | h2
      · obtain rfl : t = 1 := by omega
        exact subsingleton_Hc_monic_of_even_one hℓ2 hℓK hk hnd h he i (by exact_mod_cast hi)
      · exact subsingleton_Hc_monic_of_even_lt hℓ2 hℓK hk hnd ht h2 htd h he i hi
  · exact subsingleton_Hc_monic_of_odd hℓ2 hℓK hk hnd htd ho i hi

/-- **MON-b: Frobenius datum.** `H^t_c(U, L)` has `ℤ/ℓ`-dimension at most that of a finite-dimensional
vector space `W` over a field `K ⊆ ℂ` (the `ℚ_ℓ`-cohomology of an `𝔽_q`-model of `U`; by MON-a the
`ℤ_ℓ`-cohomology is torsion-free and concentrated in degree `t`) with an invertible endomorphism `F`
(geometric Frobenius) such that `tr(F^n) = e_t(β^n)` for a multiset `β` of at most `m - 1` complex numbers
(the inverse roots of `L(χ_g, u)`; trace formula + `ExtensionPointCounts` (L1):
`∑_{h ∈ U(𝔽_{q^n})} χ(N(T^t + h)) = (-1)^t e_t(β^n)`). Shares its machinery with
`exists_frobenius_datum_vandermonde` (LocalModel/Central.lean). -/
theorem exists_frobenius_datum_monic [IsAlgClosed k] (F₀ : Type*) [Field F₀] [Finite F₀]
    [Algebra F₀ k] [Algebra.IsAlgebraic F₀ k] (hℓ2 : ℓ ≠ 2) (hℓK : IsUnit (ℓ : k))
    (hk : ringChar k ≠ 2) {αs : Multiset k} (hnd : αs.Nodup) {t : ℕ}
    (htd : t ≤ Multiset.card αs) :
    ∃ (K : Type) (_ : Field K) (ι : K →+* ℂ) (W : Type) (_ : AddCommGroup W) (_ : Module K W)
      (_ : FiniteDimensional K W) (F : Module.End K W) (β : Multiset ℂ),
      Module.finrank (ZMod ℓ) (Kummer.Hc k ℓ (fibrePoly (rootsNorm αs t) 1) hk t) ≤
        Module.finrank K W ∧ IsUnit F ∧ Multiset.card β ≤ Multiset.card αs - 1 ∧
      ∀ n ≥ 1, ι (LinearMap.trace K W (F ^ n)) = ((esymmMultiset β t).map (· ^ n)).sum := by
  exact exists_frobenius_datum_monic_of_concentration F₀ hℓ2 hℓK hk hnd htd
    (hc_rootsNorm_one_concentration hℓ2 hℓK hk hnd htd)

/-- **MON (for the model).** The monic interval modulo `g' = ∏_{α ∈ αs} (T - α)` (`d = #αs`, `t ≤ d`):
`H^i_c` vanishes for `i ≠ t` and has dimension `≤ binom(d-1,t)` for `i = t`. -/
theorem hc_rootsNorm_one [IsAlgClosed k] (F₀ : Type*) [Field F₀] [Finite F₀] [Algebra F₀ k]
    [Algebra.IsAlgebraic F₀ k] (hℓ2 : ℓ ≠ 2) (hℓK : IsUnit (ℓ : k))
    (hk : ringChar k ≠ 2) {αs : Multiset k} (hnd : αs.Nodup) {t : ℕ} (htd : t ≤ Multiset.card αs)
    (i : ℤ) :
    (i ≠ t → Subsingleton (Kummer.Hc k ℓ (fibrePoly (rootsNorm αs t) 1) hk i)) ∧
      (i = t → Module.finrank (ZMod ℓ) (Kummer.Hc k ℓ (fibrePoly (rootsNorm αs t) 1) hk i) ≤
        (Multiset.card αs - 1).choose t) := by
  refine ⟨hc_rootsNorm_one_concentration hℓ2 hℓK hk hnd htd i, fun hi => ?_⟩
  subst hi
  obtain ⟨K, _, ι, W, _, _, _, F, β, hle, hF, hβ, htr⟩ :=
    exists_frobenius_datum_monic (ℓ := ℓ) F₀ hℓ2 hℓK hk hnd htd
  refine hle.trans ((finrank_le_card_of_trace_pow_eq ι hF _ htr).trans ?_)
  rw [esymmMultiset_card]
  exact Nat.choose_le_choose t hβ

end LocalModel
end ChowlaDraft
