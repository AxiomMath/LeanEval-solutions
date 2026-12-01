module

public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.PowerWidth.SL.IndexTwo
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.Width.Sourour
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.Width.UnipotentSplit

/-!
# `SL_n(K)` for large `n`, every finite field (node `pw-sl`)

Non-scalar `A ∈ SL_n(K)`: `sourour` with `β = γ = 1` gives `A = P (L U) P⁻¹`, `L, U` unitriangular;
`unipotent_eq_mul_indexTwo` writes each of `L, U` as a product of two index-2 matrices (in `SL`);
`isPowProd_four_of_indexTwo` (prime `k ∈ (n/4, n/2]` with `k > q`: Bertrand,
`Nat.exists_prime_lt_and_le_two_mul`). Total `2·2·4 = 16`. Scalar `A`: `A = B (B⁻¹ A)` with `B` and
`B⁻¹A` non-scalar (`n ≥ 2`), so `32`.
-/

public section

namespace NikolovSegal.PowerWidth

open NikolovSegal.Quasisimple.Width

variable {K : Type*} [Field K] [Fintype K]

theorem isPowProd_eight_of_unipotent {q k n : ℕ} (hk : k.Prime)
    (hqk : ∀ ℓ : ℕ, ℓ.Prime → ℓ ∣ q → ℓ < k) (h1 : n ≤ 4 * k) (h2 : 2 * k ≤ n)
    (u : Matrix.SpecialLinearGroup (Fin n) K)
    (hu : IsNilpotent ((u : Matrix (Fin n) (Fin n) K) - 1)) : IsPowProd q 8 u := by
  classical
  obtain ⟨a, b, ha, hb, hab⟩ := unipotent_eq_mul_indexTwo (u : Matrix (Fin n) (Fin n) K) hu
  have : u = slOfIndexTwo a ha * slOfIndexTwo b hb := by
    apply Subtype.ext
    exact hab
  rw [this]
  exact (isPowProd_four_of_indexTwo hk hqk h1 h2 K _ ha).mul
    (isPowProd_four_of_indexTwo hk hqk h1 h2 K _ hb)

theorem isPowProd_sixteen_of_nonscalar {q k n : ℕ} (hk : k.Prime)
    (hqk : ∀ ℓ : ℕ, ℓ.Prime → ℓ ∣ q → ℓ < k) (h1 : n ≤ 4 * k) (h2 : 2 * k ≤ n)
    (A : Matrix.SpecialLinearGroup (Fin n) K)
    (hA : ∀ c : K, (A : Matrix (Fin n) (Fin n) K) ≠ c • 1) : IsPowProd q 16 A := by
  classical
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by have := hk.two_le; omega⟩
  obtain ⟨P, L, U, hL, hU, hLd, hUd, hPLU⟩ := sourour m (A : Matrix (Fin (m+1)) (Fin (m+1)) K)
    (fun _ => 1) (fun _ => 1) (fun _ => one_ne_zero) (fun _ => one_ne_zero) (Or.inr hA)
    (by simp [A.2])
  have hLn : IsNilpotent (L - 1) := by
    refine isNilpotent_of_lowerTriangular_diag_zero ?_ (fun i => by simp [hLd i])
    intro i j hij
    have : i ≠ j := fun h => by subst h; exact lt_irrefl _ hij
    simp [hL hij, Matrix.one_apply_ne this]
  have hUn : IsNilpotent (U - 1) := by
    refine isNilpotent_of_upperTriangular_diag_zero ?_ (fun i => by simp [hUd i])
    intro i j hij
    have : i ≠ j := fun h => by subst h; exact lt_irrefl _ hij
    simp [hU hij, Matrix.one_apply_ne this]
  let Ls : Matrix.SpecialLinearGroup (Fin (m+1)) K := ⟨L, by
    have := det_one_add_of_isNilpotent (L - 1) hLn
    simpa using this⟩
  let Us : Matrix.SpecialLinearGroup (Fin (m+1)) K := ⟨U, by
    have := det_one_add_of_isNilpotent (U - 1) hUn
    simpa using this⟩
  have h8L := isPowProd_eight_of_unipotent hk hqk h1 h2 (q := q) Ls hLn
  have h8U := isPowProd_eight_of_unipotent hk hqk h1 h2 (q := q) Us hUn
  have : A = slConj P (Ls * Us) := by
    apply Subtype.ext
    rw [slConj_coe]
    have h1 : ((Ls * Us : Matrix.SpecialLinearGroup (Fin (m+1)) K) :
        Matrix (Fin (m+1)) (Fin (m+1)) K) = L * U := rfl
    rw [h1]
    exact hPLU
  rw [this]
  exact (h8L.mul h8U).map (slConj P)

theorem isPowProd_thirtytwo {q k n : ℕ} (hk : k.Prime)
    (hqk : ∀ ℓ : ℕ, ℓ.Prime → ℓ ∣ q → ℓ < k) (h1 : n ≤ 4 * k) (h2 : 2 * k ≤ n)
    (A : Matrix.SpecialLinearGroup (Fin n) K) : IsPowProd q 32 A := by
  classical
  have hn : 3 ≤ n := by have := hk.two_le; omega
  by_cases hA : ∀ c : K, (A : Matrix (Fin n) (Fin n) K) ≠ c • 1
  · exact (isPowProd_sixteen_of_nonscalar hk hqk h1 h2 A hA).mono (by norm_num)
  · push Not at hA
    obtain ⟨c, hc⟩ := hA
    let i : Fin n := ⟨0, by omega⟩
    let j : Fin n := ⟨1, by omega⟩
    have hij : i ≠ j := by simp [i, j, Fin.ext_iff]
    let X := trSL i j hij (1 : K)
    have hX : ∀ d : K, (X : Matrix (Fin n) (Fin n) K) ≠ d • 1 := by
      intro d hd
      have := congrFun (congrFun hd i) j
      simp [X, trSL_coe, hij, Matrix.one_apply_ne hij] at this
    have hY : ∀ d : K, ((X⁻¹ * A : Matrix.SpecialLinearGroup (Fin n) K) :
        Matrix (Fin n) (Fin n) K) ≠ d • 1 := by
      intro d hd
      have hXA : (X : Matrix (Fin n) (Fin n) K) *
          ((X⁻¹ * A : Matrix.SpecialLinearGroup (Fin n) K) : Matrix (Fin n) (Fin n) K) =
          (A : Matrix (Fin n) (Fin n) K) :=
        congrArg (fun g : Matrix.SpecialLinearGroup (Fin n) K => (g : Matrix (Fin n) (Fin n) K))
          (mul_inv_cancel_left X A)
      rw [hd, hc] at hXA
      rw [Matrix.mul_smul, Matrix.mul_one] at hXA
      have hd0 : d ≠ 0 := by
        rintro rfl
        have hc0 : c = 0 := by
          have := congrFun (congrFun hXA i) i
          simpa using this.symm
        have hdet := A.2
        rw [hc, hc0, zero_smul] at hdet
        haveI : Nonempty (Fin n) := ⟨i⟩
        exact zero_ne_one ((Matrix.det_zero (n := Fin n) (R := K)).symm.trans hdet)
      apply hX (c * d⁻¹)
      calc (X : Matrix (Fin n) (Fin n) K) = d⁻¹ • (d • (X : Matrix (Fin n) (Fin n) K)) := by
            rw [smul_smul, inv_mul_cancel₀ hd0, one_smul]
        _ = d⁻¹ • (c • (1 : Matrix (Fin n) (Fin n) K)) := by rw [hXA]
        _ = (c * d⁻¹) • (1 : Matrix (Fin n) (Fin n) K) := by rw [smul_smul, mul_comm]
    have h1' := isPowProd_sixteen_of_nonscalar hk hqk h1 h2 X hX (q := q)
    have h2' := isPowProd_sixteen_of_nonscalar hk hqk h1 h2 _ hY (q := q)
    have : A = X * (X⁻¹ * A) := by simp
    rw [this]
    exact h1'.mul h2'

theorem sl_powWidth_largeRank (q : ℕ) (hq : 0 < q) : ∃ m₀ : ℕ, ∀ n : ℕ, m₀ ≤ n →
    ∀ (K : Type*) [Field K] [Fintype K],
      PowWidthLE (Matrix.SpecialLinearGroup (Fin n) K) q 32 := by
  refine ⟨4 * q + 4, fun n hn K _ _ A => ?_⟩
  obtain ⟨k, hk, hk1, hk2⟩ := Nat.exists_prime_lt_and_le_two_mul (n / 4) (by omega)
  refine isPowProd_thirtytwo (k := k) hk ?_ (by omega) (by omega) A
  intro ℓ hℓ hℓq
  have := Nat.le_of_dvd hq hℓq
  omega

end NikolovSegal.PowerWidth
