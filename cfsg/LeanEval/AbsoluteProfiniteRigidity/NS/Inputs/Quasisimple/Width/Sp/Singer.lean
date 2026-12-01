module

public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.Width.Sp.Basic
public import Mathlib.FieldTheory.Finite.Extension
public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.FieldTheory.Normal.Basic
public import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# A Singer-type matrix without fixed symmetric matrices (node `wSp-singer`)

For `n ≥ 3` and `K` finite there is `ℓ ∈ GL_n(K)` such that `S ↦ ℓ S ℓᵀ - S` is injective (hence, on
symmetric matrices, bijective).  Proof: `ℓ` = matrix of multiplication by a generator `ε` of
`E^×`, `E` the degree-`n` extension (`FiniteField.Extension`). If `ℓSℓᵀ = S` then `ℓ S = S (ℓ⁻¹)ᵀ`, so
`f(ℓ) S = S f(ℓ⁻¹)ᵀ` for all polynomials `f`; take `f = minpoly ε⁻¹`: `f(ℓ⁻¹) = 0` and `f(ℓ)` is invertible,
because `f(ε) ≠ 0` (else `ε⁻¹ = ε^{q^i}` by `FiniteField.exists_forall_apply_eq_pow`, i.e.
`q^n - 1 ∣ q^i + 1` with `i < n`, impossible for `n ≥ 3`).
-/

public section

namespace NikolovSegal.Quasisimple.Width.Sp

open Matrix

variable {n : ℕ} {K : Type} [Field K]

open Polynomial

theorem pow_intertwine {m : Type*} [Fintype m] [DecidableEq m] {R : Type*} [Field R]
    (P Q S : Matrix m m R) (h : P * S = S * Qᵀ) (k : ℕ) : P ^ k * S = S * (Q ^ k)ᵀ := by
  induction k with
  | zero => simp
  | succ k ih =>
    calc P ^ (k + 1) * S = P * (P ^ k * S) := by rw [pow_succ', Matrix.mul_assoc]
      _ = (P * S) * (Q ^ k)ᵀ := by rw [ih, Matrix.mul_assoc]
      _ = S * (Qᵀ * (Q ^ k)ᵀ) := by rw [h, Matrix.mul_assoc]
      _ = S * (Q ^ (k + 1))ᵀ := by rw [pow_succ, transpose_mul]

theorem poly_intertwine {m : Type*} [Fintype m] [DecidableEq m] {R : Type*} [Field R]
    (P Q S : Matrix m m R) (h : P * S = S * Qᵀ) (f : R[X]) :
    aeval P f * S = S * (aeval Q f)ᵀ := by
  induction f using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, map_add, Matrix.add_mul, transpose_add, Matrix.mul_add, hp, hq]
  | monomial k c =>
    rw [aeval_monomial, aeval_monomial, Algebra.algebraMap_eq_smul_one]
    simp only [Matrix.smul_mul, Matrix.one_mul, transpose_smul, Matrix.mul_smul]
    rw [pow_intertwine P Q S h k]

/-- The hypothesis under which a Singer-type matrix exists: `n ≥ 3`, or `n = 2` and `|K| ≥ 3`. -/
@[expose] def SingerOK (n : ℕ) (K : Type) : Prop := 2 ≤ n ∧ (3 ≤ n ∨ 3 ≤ Nat.card K)

theorem SingerOK.of_three {n : ℕ} {K : Type} (hn : 3 ≤ n) : SingerOK n K := ⟨by omega, Or.inl hn⟩

theorem not_dvd_aux (q n m : ℕ) (hq : 2 ≤ q) (hn : 2 ≤ n) (h3 : 3 ≤ n ∨ 3 ≤ q) (hm : m < n) :
    ¬ (q ^ n - 1 ∣ q ^ m + 1) := by
  intro h
  have hle := Nat.le_of_dvd (by positivity) h
  have h1 : q ^ m ≤ q ^ (n - 1) := Nat.pow_le_pow_right (by omega) (by omega)
  have h2 : q ^ n = q * q ^ (n - 1) := by
    rw [← pow_succ']; congr 1; omega
  have h4 : q ^ (n - 1) + 3 ≤ q * q ^ (n - 1) := by
    rcases h3 with h3 | h3
    · have : 4 ≤ q ^ (n - 1) :=
        calc 4 = 2 ^ 2 := by norm_num
          _ ≤ q ^ 2 := Nat.pow_le_pow_left hq 2
          _ ≤ q ^ (n - 1) := Nat.pow_le_pow_right (by omega) (by omega)
      have := Nat.mul_le_mul_right (q ^ (n - 1)) hq
      omega
    · have : 3 ≤ q ^ (n - 1) :=
        calc 3 ≤ q := h3
          _ = q ^ 1 := (pow_one q).symm
          _ ≤ q ^ (n - 1) := Nat.pow_le_pow_right (by omega) (by omega)
      have := Nat.mul_le_mul_right (q ^ (n - 1)) h3
      omega
  omega

theorem pow_card_pow_pow {E : Type*} [Field E] {r : ℕ} (hE : ∀ x : E, x ^ r = x) (x : E) (t : ℕ) :
    x ^ (r ^ t) = x := by
  induction t with
  | zero => simp
  | succ t ih => rw [pow_succ, pow_mul, ih, hE]

theorem exists_singer [Finite K] (hn : SingerOK n K) :
    ∃ ℓ : GL (Fin n) K, ∀ S : Matrix (Fin n) (Fin n) K,
      (ℓ : Matrix (Fin n) (Fin n) K) * S * (ℓ : Matrix (Fin n) (Fin n) K)ᵀ = S → S = 0 := by
  obtain ⟨p, hp⟩ := CharP.exists K
  haveI : Fact p.Prime := ⟨CharP.char_is_prime K p⟩
  haveI : NeZero n := ⟨by have := hn.1; omega⟩
  let E := FiniteField.Extension K p n
  have hfr : Module.finrank K E = n := FiniteField.finrank_extension K p n
  let b : Module.Basis (Fin n) K E := Module.finBasisOfFinrankEq K E hfr
  obtain ⟨ε, hε⟩ := IsCyclic.exists_generator (α := Eˣ)
  let L : E →ₐ[K] Matrix (Fin n) (Fin n) K := Algebra.leftMulMatrix b
  let ℓ : GL (Fin n) K := Units.map (L : E →* Matrix (Fin n) (Fin n) K) ε
  refine ⟨ℓ, fun S hS => ?_⟩
  set e : E := (ε : E) with he
  set e' : E := ((ε⁻¹ : Eˣ) : E) with he'
  have hee' : e * e' = 1 := by simp [he, he']
  have he'e : e' * e = 1 := by simp [he, he']
  have hℓ : (ℓ : Matrix (Fin n) (Fin n) K) = L e := rfl
  rw [hℓ] at hS
  have hLL' : L e' * L e = 1 := by rw [← map_mul, he'e, map_one]
  have hT : (L e)ᵀ * (L e')ᵀ = 1 := by rw [← transpose_mul, hLL', transpose_one]
  have step1 : L e * S = S * (L e')ᵀ :=
    calc L e * S = L e * S * ((L e)ᵀ * (L e')ᵀ) := by rw [hT, Matrix.mul_one]
      _ = (L e * S * (L e)ᵀ) * (L e')ᵀ := by simp only [Matrix.mul_assoc]
      _ = S * (L e')ᵀ := by rw [hS]
  -- the key non-vanishing
  have hfe : Polynomial.aeval e (minpoly K e') ≠ 0 := by
    intro hz
    obtain ⟨σ, hσ⟩ := minpoly.exists_algEquiv_of_root (K := K) (L := E) (x := e) (y := e')
      (Algebra.IsAlgebraic.isAlgebraic e') hz
    obtain ⟨i, hi⟩ := FiniteField.exists_forall_apply_eq_pow K p E σ
    have h1 : e ^ (Nat.card K ^ i) = e' := by rw [← hi, hσ]
    have hcardE : Nat.card E = Nat.card K ^ n := FiniteField.natCard_extension K p n
    have hE : ∀ x : E, x ^ (Nat.card K ^ n) = x := by
      intro x
      have := Fintype.ofFinite E
      rw [← hcardE, Nat.card_eq_fintype_card]
      exact FiniteField.pow_card x
    have hq : 2 ≤ Nat.card K := Finite.one_lt_card
    have h2 : e ^ (Nat.card K ^ (i % n)) = e' := by
      rw [← h1]
      have : Nat.card K ^ i = (Nat.card K ^ n) ^ (i / n) * Nat.card K ^ (i % n) := by
        rw [← pow_mul, ← pow_add, Nat.div_add_mod i n]
      rw [this, pow_mul, pow_card_pow_pow hE e]
    have h3 : e ^ (Nat.card K ^ (i % n) + 1) = 1 := by rw [pow_succ, h2, he'e]
    have h4 : ε ^ (Nat.card K ^ (i % n) + 1) = 1 := Units.ext (by simpa [he] using h3)
    have h5 : orderOf ε ∣ Nat.card K ^ (i % n) + 1 := orderOf_dvd_of_pow_eq_one h4
    have h6 : orderOf ε = Nat.card K ^ n - 1 := by
      rw [orderOf_eq_card_of_forall_mem_zpowers hε, Nat.card_units, hcardE]
    rw [h6] at h5
    exact not_dvd_aux _ n _ hq hn.1 hn.2 (Nat.mod_lt _ (by have := hn.1; omega)) h5
  have hf0 : Polynomial.aeval (L e') (minpoly K e') = 0 := by
    rw [Polynomial.aeval_algHom_apply, minpoly.aeval, map_zero]
  have h := poly_intertwine (L e) (L e') S step1 (minpoly K e')
  rw [hf0, transpose_zero, Matrix.mul_zero, Polynomial.aeval_algHom_apply] at h
  have hinv : L (Polynomial.aeval e (minpoly K e'))⁻¹ * L (Polynomial.aeval e (minpoly K e')) = 1 := by
    rw [← map_mul, inv_mul_cancel₀ hfe, map_one]
  calc S = (L (Polynomial.aeval e (minpoly K e'))⁻¹ * L (Polynomial.aeval e (minpoly K e'))) * S := by
        rw [hinv, Matrix.one_mul]
    _ = 0 := by rw [Matrix.mul_assoc, h, Matrix.mul_zero]

/-- Surjectivity on symmetric matrices. -/
theorem exists_singer_surj [Finite K] (hn : SingerOK n K) :
    ∃ ℓ : GL (Fin n) K, ∀ T : Matrix (Fin n) (Fin n) K, Tᵀ = T →
      ∃ S : Matrix (Fin n) (Fin n) K, Sᵀ = S ∧
        (ℓ : Matrix (Fin n) (Fin n) K) * S * (ℓ : Matrix (Fin n) (Fin n) K)ᵀ - S = T := by
  obtain ⟨ℓ, hℓ⟩ := exists_singer (K := K) hn
  refine ⟨ℓ, fun T hT => ?_⟩
  let Φ : {S : Matrix (Fin n) (Fin n) K // Sᵀ = S} → {S : Matrix (Fin n) (Fin n) K // Sᵀ = S} :=
    fun S => ⟨(ℓ : Matrix (Fin n) (Fin n) K) * S.1 * (ℓ : Matrix (Fin n) (Fin n) K)ᵀ - S.1, by
      rw [transpose_sub, transpose_mul, transpose_mul, transpose_transpose, S.2, Matrix.mul_assoc]⟩
  have hinj : Function.Injective Φ := by
    intro S1 S2 h
    have h' := congrArg Subtype.val h
    apply Subtype.ext
    have : (ℓ : Matrix (Fin n) (Fin n) K) * (S1.1 - S2.1) * (ℓ : Matrix (Fin n) (Fin n) K)ᵀ =
        S1.1 - S2.1 := by
      have h'' : (ℓ : Matrix (Fin n) (Fin n) K) * S1.1 * (ℓ : Matrix (Fin n) (Fin n) K)ᵀ - S1.1 =
          (ℓ : Matrix (Fin n) (Fin n) K) * S2.1 * (ℓ : Matrix (Fin n) (Fin n) K)ᵀ - S2.1 := h'
      rw [Matrix.mul_sub, Matrix.sub_mul]
      rw [sub_eq_sub_iff_sub_eq_sub] at h''
      exact h''
    exact sub_eq_zero.mp (hℓ _ this)
  have hsurj := Finite.injective_iff_surjective.mp hinj
  obtain ⟨S, hS⟩ := hsurj ⟨T, hT⟩
  exact ⟨S.1, S.2, congrArg Subtype.val hS⟩

end NikolovSegal.Quasisimple.Width.Sp
