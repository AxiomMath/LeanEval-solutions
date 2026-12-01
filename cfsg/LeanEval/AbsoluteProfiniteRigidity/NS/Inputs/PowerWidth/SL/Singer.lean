module

public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.PowerWidth.Num
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.FieldTheory.Finite.Extension
public import Mathlib.RingTheory.Norm.Basic
public import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# A Singer-type element of order prime to `q` (node `pw-singer`)

Let `k` be a prime exceeding every prime factor of `q`, `K` a finite field with `r` elements and
`L ⊇ K` of degree `k` (`GaloisField`). Take a generator `ω` of `Lˣ` and `a = ω^{r-1}`.
Multiplication by `a` is a `K`-linear map of `L ≅ K^k` with
* determinant `N_{L/K}(a) = N(ω)^{r-1} = 1`;
* `a^{(r^k-1)/(r-1)} = 1`, so its order divides `1 + r + ⋯ + r^{k-1}`, prime to `q` (`coprime_geom_sum`);
* `a ≠ 1` (the order of `ω` is `r^k - 1 > r - 1`), so multiplication by `a - 1` is invertible.
Its matrix in a `K`-basis of `L` is the required `t`.
-/

public section

namespace NikolovSegal.PowerWidth

open Module

theorem exists_singer {q k : ℕ} (hk : k.Prime) (hqk : ∀ ℓ : ℕ, ℓ.Prime → ℓ ∣ q → ℓ < k)
    (K : Type*) [Field K] [Fintype K] [DecidableEq K] :
    ∃ t : Matrix.SpecialLinearGroup (Fin k) K, Nat.Coprime (orderOf t) q ∧
      ((t : Matrix (Fin k) (Fin k) K) - 1).det ≠ 0 := by
  classical
  obtain ⟨p, hp⟩ := CharP.exists K
  haveI : Fact p.Prime := ⟨CharP.char_is_prime K p⟩
  haveI : NeZero k := ⟨hk.ne_zero⟩
  let L := FiniteField.Extension K p k
  have hfin : finrank K L = k := FiniteField.finrank_extension K p k
  letI : Fintype L := Fintype.ofFinite L
  let b : Basis (Fin k) K L := Module.finBasisOfFinrankEq K L hfin
  set r := Fintype.card K with hr
  have hr2 : 2 ≤ r := Fintype.one_lt_card
  have hcardL : Fintype.card L = r ^ k := by
    rw [← Nat.card_eq_fintype_card, FiniteField.natCard_extension, Nat.card_eq_fintype_card]
  obtain ⟨ω, hω⟩ := IsCyclic.exists_generator (α := Lˣ)
  have hord : orderOf ω = r ^ k - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hω, Nat.card_eq_fintype_card, Fintype.card_units, hcardL]
  set a : L := (ω : L) ^ (r - 1) with ha
  have hnormω : Algebra.norm K (ω : L) ≠ 0 := by
    rw [Ne, Algebra.norm_eq_zero_iff]; exact ω.ne_zero
  have hdet : (Algebra.leftMulMatrix b a).det = 1 := by
    rw [← Algebra.norm_eq_matrix_det, ha, map_pow]
    exact FiniteField.pow_card_sub_one_eq_one _ hnormω
  have hm : a ^ (∑ i ∈ Finset.range k, r ^ i) = 1 := by
    rw [ha, ← pow_mul]
    have h1 : (r - 1) * ∑ i ∈ Finset.range k, r ^ i = r ^ k - 1 := by
      have h := geom_sum_mul (r : ℤ) k
      have hk1 : 1 ≤ r ^ k := Nat.one_le_pow _ _ (by omega)
      zify [show 1 ≤ r by omega, hk1]
      rw [mul_comm]; exact h
    rw [h1]
    have : ω ^ (r ^ k - 1) = 1 := by rw [← hord]; exact pow_orderOf_eq_one ω
    have := congrArg (fun x : Lˣ => (x : L)) this
    simpa using this
  have ha1 : a ≠ 1 := by
    intro h
    have h1 : ω ^ (r - 1) = 1 := by
      apply Units.ext; simpa [ha] using h
    have := orderOf_dvd_of_pow_eq_one h1
    rw [hord] at this
    have hle := Nat.le_of_dvd (by omega) this
    have : r < r ^ k := by
      calc r = r ^ 1 := (pow_one r).symm
        _ < r ^ k := Nat.pow_lt_pow_right hr2 hk.one_lt
    omega
  let T : Matrix.SpecialLinearGroup (Fin k) K := ⟨Algebra.leftMulMatrix b a, hdet⟩
  have hT : (T : Matrix (Fin k) (Fin k) K) = Algebra.leftMulMatrix b a := rfl
  refine ⟨T, ?_, ?_⟩
  · refine Nat.Coprime.coprime_dvd_left ?_ (coprime_geom_sum hk hqk r)
    apply orderOf_dvd_of_pow_eq_one
    apply Subtype.ext
    rw [Matrix.SpecialLinearGroup.coe_pow, hT, ← map_pow, hm, map_one]
    rfl
  · rw [hT]
    have : Algebra.leftMulMatrix b a - 1 = Algebra.leftMulMatrix b (a - 1) := by
      rw [map_sub, map_one]
    rw [this, ← Algebra.norm_eq_matrix_det, Ne, Algebra.norm_eq_zero_iff]
    exact sub_ne_zero.2 ha1

end NikolovSegal.PowerWidth
