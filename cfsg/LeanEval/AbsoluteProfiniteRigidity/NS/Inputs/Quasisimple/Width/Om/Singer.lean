module

public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.Width.Sp.Singer
public import Mathlib.FieldTheory.Finite.Extension
public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# A Singer-type matrix of determinant one (node `wOm-singer`)

For `m ≥ 3` and `K` finite there is `a ∈ SL_m(K)` such that
(P1) `a S aᵀ = S → S = 0` and (P2) `a x = x → x = 0` (so `a - 1` is invertible).
Adapt `Width.Sp.exists_singer`: take `a = L(η)` (left multiplication matrix of `η = ε^{q-1}` on the degree-`m`
extension `E` of `K`, `ε` a generator of `E^×`).  `det a = (det L ε)^{q-1} = 1`; the nonvanishing
of `minpoly(η⁻¹)(η)` needs `orderOf η = (q^m-1)/(q-1) ∤ q^i + 1` for `i < m`, which holds for `m ≥ 3`
because `0 < q^i+1 < (q^m-1)/(q-1)`.  (P2): `η ≠ 1`.
-/

public section

namespace NikolovSegal.Quasisimple.Width.Om

open Matrix

variable {K : Type} [Field K]

theorem om_singer_not_dvd (q m i M : ℕ) (hq : 2 ≤ q) (hm : 3 ≤ m) (hi : i < m)
    (hM : M * (q - 1) = q ^ m - 1) : ¬ (M ∣ q ^ i + 1) := by
  intro h
  have hle := Nat.le_of_dvd (by positivity) h
  obtain ⟨r, rfl⟩ : ∃ r, q = r + 1 := ⟨q - 1, by omega⟩
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = (r + 1) ^ (m - 1) := ⟨_, rfl⟩
  have h1 : (r + 1) ^ i ≤ Q := hQ ▸ Nat.pow_le_pow_right (by omega) (by omega)
  have h2 : (r + 1) ^ m = (r + 1) * Q := by
    rw [hQ, ← pow_succ']; congr 1; omega
  have h3 : (r + 1) ^ 2 ≤ Q := hQ ▸ Nat.pow_le_pow_right (by omega) (by omega)
  have hpos : 1 ≤ (r + 1) * Q := by nlinarith
  simp only [Nat.add_sub_cancel] at hM
  rw [h2] at hM
  have h4 : M * r + 1 = (r + 1) * Q := by omega
  have h5 : M * r ≤ (Q + 1) * r := Nat.mul_le_mul_right r (by omega)
  nlinarith

theorem om_singer [Finite K] {m : ℕ} (hm : 3 ≤ m) :
    ∃ a : GL (Fin m) K, (a : Matrix (Fin m) (Fin m) K).det = 1 ∧
      (∀ S : Matrix (Fin m) (Fin m) K,
        (a : Matrix (Fin m) (Fin m) K) * S * (a : Matrix (Fin m) (Fin m) K)ᵀ = S → S = 0) ∧
      (∀ x : Fin m → K, (a : Matrix (Fin m) (Fin m) K) *ᵥ x = x → x = 0) := by
  obtain ⟨p, hp⟩ := CharP.exists K
  haveI : Fact p.Prime := ⟨CharP.char_is_prime K p⟩
  haveI : NeZero m := ⟨by omega⟩
  let E := FiniteField.Extension K p m
  have hfr : Module.finrank K E = m := FiniteField.finrank_extension K p m
  let b : Module.Basis (Fin m) K E := Module.finBasisOfFinrankEq K E hfr
  obtain ⟨ε, hε⟩ := IsCyclic.exists_generator (α := Eˣ)
  let L : E →ₐ[K] Matrix (Fin m) (Fin m) K := Algebra.leftMulMatrix b
  have hq : 2 ≤ Nat.card K := Finite.one_lt_card
  set q := Nat.card K with hqdef
  let η : Eˣ := ε ^ (q - 1)
  let a : GL (Fin m) K := Units.map (L : E →* Matrix (Fin m) (Fin m) K) η
  have hcardE : Nat.card E = q ^ m := FiniteField.natCard_extension K p m
  have hordε : orderOf ε = q ^ m - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hε, Nat.card_units, hcardE]
  have hdvd : q - 1 ∣ orderOf ε := by
    rw [hordε]; exact Nat.sub_one_dvd_pow_sub_one q m
  have hordη : orderOf η = orderOf ε / (q - 1) := orderOf_pow_of_dvd (by omega) hdvd
  obtain ⟨M, hM⟩ : ∃ M, M = orderOf η := ⟨_, rfl⟩
  have hMq : M * (q - 1) = q ^ m - 1 := by
    rw [hM, hordη, Nat.div_mul_cancel hdvd, hordε]
  have hη1 : η ≠ 1 := by
    intro h
    have : M = 1 := by rw [hM, h, orderOf_one]
    subst this
    have : q ^ 2 ≤ q ^ m := Nat.pow_le_pow_right (by omega) (by omega)
    have : q * q ≤ q ^ 2 := by rw [pow_two]
    rw [one_mul] at hMq
    have : q * q ≥ 2 * q := Nat.mul_le_mul_right q hq
    omega
  have hdet : (a : Matrix (Fin m) (Fin m) K).det = 1 := by
    have h1 : (a : Matrix (Fin m) (Fin m) K) = (L (ε : E)) ^ (q - 1) := by
      show L ((η : Eˣ) : E) = _
      simp [η, map_pow]
    rw [h1, det_pow]
    have hne : (L (ε : E)).det ≠ 0 := by
      have : IsUnit (L (ε : E)) := (Units.map (L : E →* Matrix (Fin m) (Fin m) K) ε).isUnit
      exact (Matrix.isUnit_iff_isUnit_det _).mp this |>.ne_zero
    have := Fintype.ofFinite K
    rw [hqdef, Nat.card_eq_fintype_card]
    exact FiniteField.pow_card_sub_one_eq_one _ hne
  refine ⟨a, hdet, fun S hS => ?_, fun x hx => ?_⟩
  · set e : E := (η : E) with he
    set e' : E := ((η⁻¹ : Eˣ) : E) with he'
    have he'e : e' * e = 1 := by simp [he, he']
    have hℓ : (a : Matrix (Fin m) (Fin m) K) = L e := rfl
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
      have h1 : e ^ (q ^ i) = e' := by rw [← hi, hσ]
      have hE : ∀ x : E, x ^ (q ^ m) = x := by
        intro x
        have := Fintype.ofFinite E
        rw [← hcardE, Nat.card_eq_fintype_card]
        exact FiniteField.pow_card x
      have h2 : e ^ (q ^ (i % m)) = e' := by
        rw [← h1]
        have : q ^ i = (q ^ m) ^ (i / m) * q ^ (i % m) := by
          rw [← pow_mul, ← pow_add, Nat.div_add_mod i m]
        rw [this, pow_mul, Sp.pow_card_pow_pow hE e]
      have h3 : e ^ (q ^ (i % m) + 1) = 1 := by rw [pow_succ, h2, he'e]
      have h4 : η ^ (q ^ (i % m) + 1) = 1 := Units.ext (by simpa [he] using h3)
      have h5 : M ∣ q ^ (i % m) + 1 := hM ▸ orderOf_dvd_of_pow_eq_one h4
      exact om_singer_not_dvd q m _ M hq hm (Nat.mod_lt _ (by omega)) hMq h5
    have hf0 : Polynomial.aeval (L e') (minpoly K e') = 0 := by
      rw [Polynomial.aeval_algHom_apply, minpoly.aeval, map_zero]
    have h := Sp.poly_intertwine (L e) (L e') S step1 (minpoly K e')
    rw [hf0, transpose_zero, Matrix.mul_zero, Polynomial.aeval_algHom_apply] at h
    have hinv : L (Polynomial.aeval e (minpoly K e'))⁻¹ * L (Polynomial.aeval e (minpoly K e')) = 1 := by
      rw [← map_mul, inv_mul_cancel₀ hfe, map_one]
    calc S = (L (Polynomial.aeval e (minpoly K e'))⁻¹ * L (Polynomial.aeval e (minpoly K e'))) * S := by
          rw [hinv, Matrix.one_mul]
      _ = 0 := by rw [Matrix.mul_assoc, h, Matrix.mul_zero]
  · have hne : ((η : Eˣ) : E) - 1 ≠ 0 := by
      intro h
      exact hη1 (Units.ext (by simpa [sub_eq_zero] using h))
    have hℓ : (a : Matrix (Fin m) (Fin m) K) = L (η : E) := rfl
    rw [hℓ] at hx
    have h1 : L ((η : E) - 1) *ᵥ x = 0 := by
      rw [map_sub, map_one, Matrix.sub_mulVec, hx, Matrix.one_mulVec, sub_self]
    have hinv : L ((η : E) - 1)⁻¹ * L ((η : E) - 1) = 1 := by
      rw [← map_mul, inv_mul_cancel₀ hne, map_one]
    calc x = (L ((η : E) - 1)⁻¹ * L ((η : E) - 1)) *ᵥ x := by rw [hinv, Matrix.one_mulVec]
      _ = 0 := by rw [← Matrix.mulVec_mulVec, h1, Matrix.mulVec_zero]

end NikolovSegal.Quasisimple.Width.Om
