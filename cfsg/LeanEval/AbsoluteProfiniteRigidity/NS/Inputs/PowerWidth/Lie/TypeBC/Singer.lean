module

public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.Width.Sp.Singer

/-! # An `SL_m` Singer element without fixed symmetric matrices (`m ≥ 3`)

Same as `Width.Sp.exists_singer`, but for `ε' = ε^{|K|-1}`: its order is `(|K|^m-1)/(|K|-1)`, which does
not divide `|K|^i + 1` for `i < m`, `m ≥ 3`; and `det ℓ' = (det ℓ)^{|K|-1} = 1`. -/

public section

namespace NikolovSegal.PowerWidth

open Matrix Polynomial NikolovSegal.Quasisimple.Width.Sp

theorem not_dvd_aux2 (q n i N : ℕ) (hq : 2 ≤ q) (hn : 3 ≤ n) (hi : i < n)
    (hN : N * (q - 1) = q ^ n - 1) : ¬ N ∣ q ^ i + 1 := by
  intro h
  have hle := Nat.le_of_dvd (by positivity) h
  obtain ⟨q0, rfl⟩ : ∃ q0, q = q0 + 1 := ⟨q - 1, by omega⟩
  have hq0 : 1 ≤ q0 := by omega
  have h1 : (q0 + 1) ^ i ≤ (q0 + 1) ^ (n - 1) := Nat.pow_le_pow_right (by omega) (by omega)
  have h2 : (q0 + 1) ^ n = (q0 + 1) * (q0 + 1) ^ (n - 1) := by
    rw [← pow_succ']; congr 1; omega
  have h3 : (q0 + 1) ^ 2 ≤ (q0 + 1) ^ (n - 1) := Nat.pow_le_pow_right (by omega) (by omega)
  have hpos : 1 ≤ (q0 + 1) ^ n := Nat.one_le_pow _ _ (by omega)
  simp only [Nat.add_sub_cancel] at hN
  set Q := (q0 + 1) ^ (n - 1)
  rw [h2] at hN hpos
  have : N * q0 + 1 = (q0 + 1) * Q := by omega
  nlinarith

variable {n : ℕ} {K : Type} [Field K]

theorem exists_singer_det_one [Finite K] (hn : 3 ≤ n) :
    ∃ ℓ : GL (Fin n) K, (ℓ : Matrix (Fin n) (Fin n) K).det = 1 ∧
      ∀ S : Matrix (Fin n) (Fin n) K,
        (ℓ : Matrix (Fin n) (Fin n) K) * S * (ℓ : Matrix (Fin n) (Fin n) K)ᵀ = S → S = 0 := by
  obtain ⟨p, hp⟩ := CharP.exists K
  haveI : Fact p.Prime := ⟨CharP.char_is_prime K p⟩
  haveI : NeZero n := ⟨by omega⟩
  let E := FiniteField.Extension K p n
  have hfr : Module.finrank K E = n := FiniteField.finrank_extension K p n
  let b : Module.Basis (Fin n) K E := Module.finBasisOfFinrankEq K E hfr
  obtain ⟨ε₀, hε⟩ := IsCyclic.exists_generator (α := Eˣ)
  let ε : Eˣ := ε₀ ^ (Nat.card K - 1)
  let L : E →ₐ[K] Matrix (Fin n) (Fin n) K := Algebra.leftMulMatrix b
  let ℓ : GL (Fin n) K := Units.map (L : E →* Matrix (Fin n) (Fin n) K) ε
  have _ := Fintype.ofFinite K
  refine ⟨ℓ, ?_, fun S hS => ?_⟩
  · -- determinant
    have hℓ : ℓ = (Units.map (L : E →* Matrix (Fin n) (Fin n) K) ε₀) ^ (Nat.card K - 1) := by
      simp [ℓ, ε, map_pow]
    have hd : ((ℓ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K).det =
        (((Units.map (L : E →* Matrix (Fin n) (Fin n) K) ε₀ : GL (Fin n) K) :
          Matrix (Fin n) (Fin n) K).det) ^ (Nat.card K - 1) := by
      rw [hℓ, Units.val_pow_eq_pow_val, Matrix.det_pow]
    rw [hd, Nat.card_eq_fintype_card]
    apply FiniteField.pow_card_sub_one_eq_one
    have := (Units.map (L : E →* Matrix (Fin n) (Fin n) K) ε₀).isUnit
    exact ((Matrix.isUnit_iff_isUnit_det _).1 this).ne_zero
  set e : E := (ε : E) with he
  set e' : E := ((ε⁻¹ : Eˣ) : E) with he'
  have he'e : e' * e = 1 := by simp [he, he']
  have hℓ : (ℓ : Matrix (Fin n) (Fin n) K) = L e := rfl
  rw [hℓ] at hS
  have hLL' : L e' * L e = 1 := by rw [← map_mul, he'e, map_one]
  have hT : (L e)ᵀ * (L e')ᵀ = 1 := by rw [← transpose_mul, hLL', transpose_one]
  have step1 : L e * S = S * (L e')ᵀ :=
    calc L e * S = L e * S * ((L e)ᵀ * (L e')ᵀ) := by rw [hT, Matrix.mul_one]
      _ = (L e * S * (L e)ᵀ) * (L e')ᵀ := by simp only [Matrix.mul_assoc]
      _ = S * (L e')ᵀ := by rw [hS]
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
    have h6 : orderOf ε₀ = Nat.card K ^ n - 1 := by
      rw [orderOf_eq_card_of_forall_mem_zpowers hε, Nat.card_units, hcardE]
    have hdvd : Nat.card K - 1 ∣ orderOf ε₀ := by
      rw [h6]
      simpa using Nat.sub_dvd_pow_sub_pow (Nat.card K) 1 n
    have hne : Nat.card K - 1 ≠ 0 := by omega
    have h7 : orderOf ε = orderOf ε₀ / (Nat.card K - 1) := orderOf_pow_of_dvd hne hdvd
    have h8 : orderOf ε * (Nat.card K - 1) = Nat.card K ^ n - 1 := by
      rw [h7, ← h6]; exact Nat.div_mul_cancel hdvd
    exact not_dvd_aux2 _ n _ _ hq hn (Nat.mod_lt _ (by omega)) h8 h5
  have hf0 : Polynomial.aeval (L e') (minpoly K e') = 0 := by
    rw [Polynomial.aeval_algHom_apply, minpoly.aeval, map_zero]
  have h := poly_intertwine (L e) (L e') S step1 (minpoly K e')
  rw [hf0, transpose_zero, Matrix.mul_zero, Polynomial.aeval_algHom_apply] at h
  have hinv : L (Polynomial.aeval e (minpoly K e'))⁻¹ * L (Polynomial.aeval e (minpoly K e')) = 1 := by
    rw [← map_mul, inv_mul_cancel₀ hfe, map_one]
  calc S = (L (Polynomial.aeval e (minpoly K e'))⁻¹ * L (Polynomial.aeval e (minpoly K e'))) * S := by
        rw [hinv, Matrix.one_mul]
    _ = 0 := by rw [Matrix.mul_assoc, h, Matrix.mul_zero]

end NikolovSegal.PowerWidth
