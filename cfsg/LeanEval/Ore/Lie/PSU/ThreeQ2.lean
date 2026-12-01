module

public import CFSG.Open.StatedDefs
public import LeanEval.Ore.Lie.PSU.ThreeQ2Cert
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card
public import CFSG.Quasithin.Background.SzG11G94Solv

public section

namespace CFSG.LeanEval.Ore

open Matrix

lemma cayley3 {K : Type} [Field K] (A : Matrix (Fin 3) (Fin 3) K) :
    A ^ 3 - trace A • A ^ 2 + trace (adjugate A) • A - det A • (1 : Matrix (Fin 3) (Fin 3) K) = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [adjugate_fin_three, trace_fin_three, det_fin_three, pow_succ, Matrix.mul_apply,
      Fin.sum_univ_three] <;> ring

lemma charTwo_of_card_four (K : Type) [Field K] [Finite K] (h : Nat.card K = 4) : (2 : K) = 0 := by
  have := Fintype.ofFinite K
  obtain ⟨n, hp, hcard⟩ := FiniteField.card K (ringChar K)
  have hp' := hp
  rw [← Nat.card_eq_fintype_card, h] at hcard
  have hd : ringChar K ∣ 2 ^ 2 := by
    rw [show (2 : ℕ) ^ 2 = 4 by norm_num, hcard]
    exact dvd_pow_self _ n.ne_zero
  have h2 : ringChar K = 2 :=
    (Nat.prime_dvd_prime_iff_eq hp' Nat.prime_two).1 (hp'.dvd_of_dvd_pow hd)
  have : ((2 : ℕ) : K) = 0 := (ringChar.spec K 2).mpr (by rw [h2])
  exact_mod_cast this

lemma pow_four_of_card_four (K : Type) [Field K] [Finite K] (h : Nat.card K = 4) (x : K) :
    x ^ 4 = x := by
  have := Fintype.ofFinite K
  have := FiniteField.pow_card x
  rwa [← Nat.card_eq_fintype_card, h] at this

lemma unitary_eq_one (K : Type) [Field K] [Finite K] (hK : Nat.card K = 4)
    (A : Matrix (Fin 3) (Fin 3) K) (hdet : A.det = 1)
    (hu : (A.map (· ^ 2))ᵀ * A = 1) (r : ℕ) (hr : r = 5 ∨ r = 7) (hA : A ^ r = 1) : A = 1 := by
  have h2 := charTwo_of_card_four K hK
  have ht4 := pow_four_of_card_four K hK
  have e : ∀ X : Matrix (Fin 3) (Fin 3) K, X + X = 0 := fun X => by
    rw [← two_smul K X, h2, zero_smul]
  have hadj : adjugate A = (A.map (· ^ 2))ᵀ := by
    have h1 : A * (A.map (· ^ 2))ᵀ = 1 := mul_eq_one_comm.mp hu
    calc adjugate A = adjugate A * (A * (A.map (· ^ 2))ᵀ) := by rw [h1, Matrix.mul_one]
      _ = (adjugate A * A) * (A.map (· ^ 2))ᵀ := by rw [Matrix.mul_assoc]
      _ = _ := by rw [adjugate_mul, hdet]; simp
  have hs : trace (adjugate A) = (trace A) ^ 2 := by
    rw [hadj, trace_fin_three, trace_fin_three]
    simp only [Matrix.transpose_apply, Matrix.map_apply]
    linear_combination (-(A 0 0 * A 1 1 + A 0 0 * A 2 2 + A 1 1 * A 2 2)) * h2
  have hp : A ^ 3 + trace A • A ^ 2 + (trace A) ^ 2 • A + 1 = 0 := by
    have := cayley3 A
    rw [hdet, hs, one_smul] at this
    calc A ^ 3 + trace A • A ^ 2 + (trace A) ^ 2 • A + 1
        = (A ^ 3 - trace A • A ^ 2 + (trace A) ^ 2 • A - 1) + (trace A • A ^ 2 + trace A • A ^ 2)
          + (1 + 1) := by abel
      _ = 0 := by rw [this, e, e 1]; simp
  have key : ∀ a b : Polynomial K, (Polynomial.X + 1 : Polynomial K) =
      a * (Polynomial.X ^ 3 + Polynomial.C (trace A) * Polynomial.X ^ 2 +
        Polynomial.C (trace A) ^ 2 * Polynomial.X + 1) + b * (Polynomial.X ^ r + 1) → A = 1 := by
    intro a b hab
    have := congrArg (Polynomial.aeval A) hab
    simp only [map_add, map_mul, map_pow, Polynomial.aeval_X, Polynomial.aeval_C, map_one,
      Algebra.algebraMap_eq_smul_one] at this
    simp only [smul_mul_assoc, one_mul, smul_pow, one_pow] at this
    rw [hp, hA, mul_zero, zero_add, e 1, mul_zero] at this
    calc A = (A + 1) + 1 := by rw [add_assoc, e 1, add_zero]
      _ = 1 := by rw [this, zero_add]
  rcases hr with rfl | rfl
  · exact key _ _ (poly_cert5 K (trace A) h2 (ht4 _))
  · exact key _ _ (poly_cert7 K (trace A) h2 (ht4 _))

open CFSG.Open in
lemma mem_SU_q2 (K : Type) [Field K] [Finite K] (hK : Nat.card K = 4) (g : GL (Fin 3) K)
    (hg : g ∈ StatedSU 3 2 K) :
    (g : Matrix (Fin 3) (Fin 3) K).det = 1 ∧
      ((g : Matrix (Fin 3) (Fin 3) K).map (· ^ 2))ᵀ * (g : Matrix (Fin 3) (Fin 3) K) = 1 := by
  have h2 := charTwo_of_card_four K hK
  have ht4 := pow_four_of_card_four K hK
  let f : K →+* K :=
    { toFun := fun x => x ^ 2, map_one' := one_pow 2, map_mul' := fun x y => mul_pow x y 2,
      map_zero' := zero_pow (by norm_num),
      map_add' := fun x y => by linear_combination (x * y) * h2 }
  have hf : ∀ M : Matrix (Fin 3) (Fin 3) K, M.map (· ^ 2) = M.map f := fun M => rfl
  unfold StatedSU at hg
  induction hg using Subgroup.closure_induction with
  | mem x hx => exact hx
  | one => simp
  | mul x y _ _ hx hy =>
    refine ⟨by simp [hx.1, hy.1], ?_⟩
    have e1 : (((x * y : GL (Fin 3) K) : Matrix (Fin 3) (Fin 3) K).map (· ^ 2)) =
        (x : Matrix (Fin 3) (Fin 3) K).map (· ^ 2) * (y : Matrix (Fin 3) (Fin 3) K).map (· ^ 2) := by
      rw [hf, hf, hf, Units.val_mul, Matrix.map_mul]
    rw [e1, Matrix.transpose_mul, Units.val_mul]
    calc _ = ((y : Matrix (Fin 3) (Fin 3) K).map (· ^ 2))ᵀ *
          ((((x : Matrix (Fin 3) (Fin 3) K).map (· ^ 2))ᵀ * (x : Matrix (Fin 3) (Fin 3) K)) *
            (y : Matrix (Fin 3) (Fin 3) K)) := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hx.2, Matrix.one_mul, hy.2]
  | inv x _ hx =>
    have hinv : ((x⁻¹ : GL (Fin 3) K) : Matrix (Fin 3) (Fin 3) K) =
        ((x : Matrix (Fin 3) (Fin 3) K).map (· ^ 2))ᵀ := by
      rw [Matrix.coe_units_inv]
      exact Matrix.inv_eq_left_inv hx.2
    rw [hinv]
    have hdd : (((x : Matrix (Fin 3) (Fin 3) K).map (· ^ 2))ᵀ).det = 1 := by
      have := congrArg Matrix.det hx.2
      rw [Matrix.det_mul, hx.1, mul_one, Matrix.det_one] at this
      exact this
    refine ⟨hdd, ?_⟩
    have hback : ((((x : Matrix (Fin 3) (Fin 3) K).map (· ^ 2))ᵀ).map (· ^ 2))ᵀ =
        (x : Matrix (Fin 3) (Fin 3) K) := by
      ext i j
      simp only [Matrix.transpose_apply, Matrix.map_apply]
      rw [← pow_mul]; exact ht4 _
    rw [hback]
    exact mul_eq_one_comm.mpr hx.2

open CFSG.Open in
lemma psu3_q2_solvable (K : Type) [Field K] [Finite K] (hK : Nat.card K = 4) :
    Group.IsSolvable (StatedProj (StatedSU 3 2 K)) := by
  classical
  have : Fintype K := Fintype.ofFinite K
  refine CFSG.Quasithin.SzG11G94.isSolvable_of_prime_divisors (p := 2) (q := 3) fun r hr hrd => ?_
  have hdvd : Nat.card (StatedProj (StatedSU 3 2 K)) ∣ Nat.card (StatedSU 3 2 K) :=
    Subgroup.index_dvd_card _
  have hH : Nat.card (StatedSU 3 2 K) ∣ Nat.card (GL (Fin 3) K) := Subgroup.card_subgroup_dvd_card _
  have hGL : Nat.card (GL (Fin 3) K) = 2 ^ 6 * 3 ^ 4 * 5 * 7 := by
    have := Matrix.card_GL_field (𝔽 := K) 3
    rw [this, Fin.prod_univ_three]
    have hc : Fintype.card K = 4 := by rw [← Nat.card_eq_fintype_card, hK]
    simp [hc]
  have hrH : r ∣ Nat.card (StatedSU 3 2 K) := hrd.trans hdvd
  have hr' : r ∣ 2 ^ 6 * 3 ^ 4 * 5 * 7 := hGL ▸ hrH.trans hH
  by_contra hne
  push Not at hne
  have h57 : r = 5 ∨ r = 7 := by
    rcases (Nat.Prime.dvd_mul hr).1 hr' with h | h
    · rcases (Nat.Prime.dvd_mul hr).1 h with h | h
      · rcases (Nat.Prime.dvd_mul hr).1 h with h | h
        · exact absurd ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).1 (hr.dvd_of_dvd_pow h)) hne.1
        · exact absurd ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_three).1 (hr.dvd_of_dvd_pow h)) hne.2
      · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hr (by norm_num)).1 h)
    · exact Or.inr ((Nat.prime_dvd_prime_iff_eq hr (by norm_num)).1 h)
  haveI : Fact r.Prime := ⟨hr⟩
  obtain ⟨g, hg⟩ := exists_prime_orderOf_dvd_card' (G := StatedSU 3 2 K) r hrH
  have hpow : g ^ r = 1 := by rw [← hg]; exact pow_orderOf_eq_one g
  have hM := mem_SU_q2 K hK g.1 g.2
  have hMr : ((g.1 : GL (Fin 3) K) : Matrix (Fin 3) (Fin 3) K) ^ r = 1 := by
    have := congrArg (fun u : StatedSU 3 2 K => ((u.1 : GL (Fin 3) K) : Matrix (Fin 3) (Fin 3) K)) hpow
    simpa using this
  have h1 := unitary_eq_one K hK _ hM.1 hM.2 r h57 hMr
  have : g = 1 := Subtype.ext (Units.ext h1)
  rw [this, orderOf_one] at hg
  exact hr.one_lt.ne hg

end CFSG.LeanEval.Ore
