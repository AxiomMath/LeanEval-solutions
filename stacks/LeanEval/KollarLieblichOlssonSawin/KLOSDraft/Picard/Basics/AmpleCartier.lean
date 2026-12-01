module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.DivisorDefs
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Basic.DivisorGlue

set_option maxSynthPendingDepth 3

/-!
# An ample `ℚ`-Cartier prime divisor has a Cartier multiple

If `X` is quasi-compact and `H` is a prime divisor with `IsAmpleDiv (primeDiv H)` then there is
`N ≥ 1` and for every point `x` a rational function `g` with `ord_y g = N · [y = H]` for all
codimension-one `y` generalizing `x`.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Classical

universe u

namespace KLOS

variable {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X]

theorem ord_pow {f : X.functionField} (hf : f ≠ 0) (k : ℕ) (x : X) :
    X.ord (f ^ k) x = k * X.ord f x := by
  induction k with
  | zero => simp [ord_one]
  | succ k ih =>
    rw [pow_succ, Scheme.ord_mul (pow_ne_zero k hf) hf, ih]
    push_cast; ring

/-- Data of one point of `IsAmpleDiv`: on the affine open `U` the divisor `n D` is principal. -/
theorem ord_eq_of_mem_ampleOpen {D : Div X} {n : ℕ} {f : X.functionField}
    {x : X} (hx : x ∈ (Div.supp (divisorOf f + n • D))ᶜ) (y : CodimOne X)
    (hxy : x ∈ closure {y.1}) : X.ord f y.1 = -(n * D y) := by
  by_contra hne
  apply hx
  simp only [Div.supp, Set.mem_iUnion]
  refine ⟨y, ?_, hxy⟩
  simp only [Function.mem_support, Pi.add_apply, divisorOf, Pi.smul_apply, smul_eq_mul, nsmul_eq_mul, Pi.mul_apply, Pi.natCast_apply]
  omega

/-- Uniform version of `IsAmpleDiv (primeDiv H)` on a quasi-compact scheme: a single exponent
`N ≥ 1` works for every point, both for the Cartier property of `N · [H]` and for the affine
open complements. -/
theorem exists_ample_data [CompactSpace X] (H : CodimOne X)
    (hH : IsAmpleDiv (primeDiv H)) :
    ∃ N : ℕ, 1 ≤ N ∧
      (∀ x : X, ∃ g : X.functionField, g ≠ 0 ∧
        ∀ y : CodimOne X, x ∈ closure {y.1} → X.ord g y.1 = N * primeDiv H y) ∧
      (∀ x : X, ∃ f : X.functionField, f ≠ 0 ∧ 0 ≤ divisorOf f + N • primeDiv H ∧
        ∃ U : X.Opens, IsAffineOpen U ∧ x ∈ U ∧
          (U : Set X) = (Div.supp (divisorOf f + N • primeDiv H))ᶜ) := by
  choose n hn f hf0 hfpos U hUaff hxU hUeq using hH
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover (fun x => (U x : Set X))
    (fun x => (U x).isOpen) (fun x _ => Set.mem_iUnion.mpr ⟨x, hxU x⟩)
  have hN1 : 1 ≤ ∏ x ∈ t, n x := Nat.one_le_iff_ne_zero.mpr
    (Finset.prod_ne_zero_iff.mpr fun x _ => by have := hn x; omega)
  refine ⟨∏ x ∈ t, n x, hN1, fun x' => ?_, fun x' => ?_⟩
  all_goals
    obtain ⟨i, hit, hx'⟩ := by simpa using ht (Set.mem_univ x')
    have hdvd : n i ∣ ∏ x ∈ t, n x := Finset.dvd_prod_of_mem n hit
    obtain ⟨k, hk⟩ := hdvd
    have hnpos : 0 < n i := hn i
    have hkdiv : (∏ x ∈ t, n x) / n i = k := by rw [hk, Nat.mul_div_cancel_left _ hnpos]
    have hkpos : 1 ≤ k := by
      rcases Nat.eq_zero_or_pos k with h0 | h0
      · rw [h0, mul_zero] at hk; omega
      · exact h0
    have hx'c : x' ∈ (Div.supp (divisorOf (f i) + n i • primeDiv H))ᶜ := by
      rw [← hUeq i]; exact hx'
  · refine ⟨((f i)⁻¹) ^ ((∏ x ∈ t, n x) / n i), pow_ne_zero _ (inv_ne_zero (hf0 i)),
      fun y hy => ?_⟩
    have h1 := ord_eq_of_mem_ampleOpen hx'c y hy
    rw [ord_pow (inv_ne_zero (hf0 i)), ord_inv (hf0 i), h1, hkdiv, hk]
    push_cast
    ring
  · refine ⟨(f i) ^ ((∏ x ∈ t, n x) / n i), pow_ne_zero _ (hf0 i), ?_, U i, hUaff i, hx', ?_⟩
    · intro y
      have h0 := hfpos i y
      simp only [Pi.add_apply, divisorOf, Pi.smul_apply, smul_eq_mul, nsmul_eq_mul,
        Pi.mul_apply, Pi.natCast_apply, Pi.zero_apply] at h0 ⊢
      rw [ord_pow (hf0 i), hkdiv, hk]
      push_cast
      nlinarith
    · rw [hUeq i]
      congr 1
      ext z
      simp only [Div.supp, Set.mem_iUnion, Function.mem_support, exists_prop]
      refine exists_congr fun y => and_congr_left fun _ => ?_
      have hval : (divisorOf (f i ^ ((∏ x ∈ t, n x) / n i)) + (∏ x ∈ t, n x) • primeDiv H) y =
          k * (divisorOf (f i) + n i • primeDiv H) y := by
        simp only [Pi.add_apply, divisorOf, Pi.smul_apply, smul_eq_mul, nsmul_eq_mul,
          Pi.mul_apply, Pi.natCast_apply]
        rw [ord_pow (hf0 i), hkdiv, hk]
        push_cast
        ring
      rw [hval]
      have : (k : ℤ) ≠ 0 := by omega
      exact (mul_ne_zero_iff_left this).symm

theorem exists_cartier_multiple [CompactSpace X] (H : CodimOne X)
    (hH : IsAmpleDiv (primeDiv H)) :
    ∃ N : ℕ, 1 ≤ N ∧ ∀ x : X, ∃ g : X.functionField, g ≠ 0 ∧
      ∀ y : CodimOne X, x ∈ closure {y.1} → X.ord g y.1 = N * primeDiv H y := by
  obtain ⟨N, hN, h, -⟩ := exists_ample_data H hH
  exact ⟨N, hN, h⟩

end KLOS

end
