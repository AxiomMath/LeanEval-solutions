module

public import LeanEval.Ore.Lie.GaussAbstract.Avoid2

/-!
# ²E₆ base case, raise step: avoidance for the pair-node parameter

For a pair node the conjugation entry is a polynomial in `(w, θ w)` of degree `≤ 4` in each
variable (`θ = Frob_q`); a nonzero one has at most `4 (1 + q)` bad `w ∈ k`.  For a fixed node the
parameter is in `F_q` and the entry is a univariate polynomial of degree `≤ 4`.
-/

public noncomputable section

namespace CFSG.LeanEval.Ore.TwistedE6Core

open CFSG.LeanEval.Ore.GaussAbstract Polynomial

/-- bivariate polynomials in `(w, θ w)` -/
abbrev R2 (K : Type*) [CommRing K] := MvPolynomial (Fin 2) K

theorem bad_set_P2poly_d {K : Type*} [Field K] {θ : K →+* K} (q d : ℕ) (hq : 1 < q) (hdq : d < q)
    (hFr : ∀ c, θ c = c ^ q) (P : R2 K) (hP : P ≠ 0) (hdeg : ∀ l, P.degreeOf l ≤ d) :
    ∃ B : Finset K, B.card ≤ d * (1 + q) ∧
      ∀ w ∉ B, MvPolynomial.eval ![w, θ w] P ≠ 0 := by
  classical
  have hPf : frobSubst q 2 P ≠ 0 :=
    frobSubst_ne_zero q 2 hq P hP (fun i => lt_of_le_of_lt (hdeg i) hdq)
  refine ⟨(frobSubst q 2 P).roots.toFinset, ?_, fun w hw => ?_⟩
  · refine (Multiset.toFinset_card_le _).trans ((card_roots' _).trans ?_)
    refine (natDegree_frobSubst_le q 2 P).trans ?_
    simp only [Fin.sum_univ_two, Fin.val_zero, Fin.val_one, pow_zero, pow_one]
    have h0 := hdeg 0; have h1 := hdeg 1
    nlinarith [Nat.mul_le_mul_right 1 h0, Nat.mul_le_mul_right q h1]
  · have hne : (frobSubst q 2 P).eval w ≠ 0 := fun e =>
      hw (Multiset.mem_toFinset.2 ((mem_roots hPf).2 e))
    rw [eval_frobSubst] at hne
    have e : (![w, θ w] : Fin 2 → K) = fun i : Fin 2 => w ^ q ^ (i : ℕ) := by
      funext i
      fin_cases i
      · simp
      · simp [hFr]
    rw [e]
    exact hne

theorem exists_notMem_bad_pair {K : Type*} [Field K] [Finite K] {θ : K →+* K} (q : ℕ)
    (hq : 5 ≤ q) (hFr : ∀ c, θ c = c ^ q) (hcard : Nat.card K = q ^ 2)
    (P : R2 K) (hP : P ≠ 0) (hdeg : ∀ l, P.degreeOf l ≤ 4) :
    ∃ w : K, MvPolynomial.eval ![w, θ w] P ≠ 0 := by
  obtain ⟨B, hB, hgood⟩ := bad_set_P2poly_d (θ := θ) q 4 (by omega) (by omega) hFr P hP hdeg
  obtain ⟨w, hw⟩ := exists_notMem_finset B (by
    refine lt_of_le_of_lt hB ?_
    rw [hcard]; nlinarith)
  exact ⟨w, hgood w hw⟩

end CFSG.LeanEval.Ore.TwistedE6Core
