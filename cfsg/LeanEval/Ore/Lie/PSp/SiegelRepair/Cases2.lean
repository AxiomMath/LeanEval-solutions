module

public import LeanEval.Ore.Lie.PSp.SiegelRepair.Cases

/-!
# The reflection case `A = -1 + 2E` (`q = 3`, `n` odd) of `repair_BC0`
-/

public section

namespace CFSG.LeanEval.Ore

open CFSG.Open Matrix PSpTorus

variable {n : ℕ} {K : Type} [Field K]

lemma three_eq_zero_psp [Finite K] (hcard : Nat.card K = 3) : (3 : K) = 0 := by
  have : Fintype K := Fintype.ofFinite K
  have h := FiniteField.cast_card_eq_zero K
  rw [← Nat.card_eq_fintype_card, hcard] at h
  exact_mod_cast h

lemma two_ne_zero_of_three [Finite K] (hcard : Nat.card K = 3) : (2 : K) ≠ 0 := by
  intro h
  have h3 := three_eq_zero_psp hcard
  have : (3 : K) = 2 + 1 := by norm_num
  rw [this, h] at h3
  simp at h3

lemma servable_n2 [Finite K] (hcard : Nat.card K = 3) {i j k : Fin n} (hij : i ≠ j) (hik : i ≠ k)
    (hjk : j ≠ k) :
    SiegelServable n K ((-1 : K) • 1 + (2 : K) • Eu i i - (2 : K) • Eu j k) := by
  have h2 := two_ne_zero_of_three (K := K) hcard
  refine ⟨?_, ?_, ?_⟩
  · intro c h
    have h1 := congrFun₂ h i i
    have h3 := congrFun₂ h j j
    simp [Eu_apply, Matrix.one_apply, hij, hik, hjk, hij.symm, hjk.symm, hik.symm] at h1 h3
    apply h2
    linear_combination h1 - h3
  · rintro - ⟨u, v, h⟩
    refine rank1_a hij hik hjk (a := -2) (by simpa using h2) 2 (-2) ⟨u, v, ?_⟩
    rw [h]; module
  · rintro - ⟨u, v, h⟩
    refine rank1_b hij hik hjk (a := 0) (b := 2) (c := -2) (by simpa using h2) (by simpa using h2)
      ⟨u, v, ?_⟩
    rw [h]; module

theorem case_n2 [Finite K] (hn : 3 ≤ n) (hcard : Nat.card K = 3) {u v : Fin n → K} (hu : u ≠ 0)
    (hv : v ≠ 0) (hc : v ⬝ᵥ u = 2) {A : Matrix (Fin n) (Fin n) K}
    (hA : A = (-1 : K) • 1 + vecMulVec u v)
    (hdet : A.det = 1) (g : GL (Fin n ⊕ Fin n) K) (k0 : StatedSp n K)
    (hk0 : ((((k0 : StatedSp n K) : GL (Fin n ⊕ Fin n) K) * g *
      ((k0 : StatedSp n K) : GL (Fin n ⊕ Fin n) K)⁻¹ : GL (Fin n ⊕ Fin n) K) :
        Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K) = levM A) :
    SiegelCell n K g := by
  have h2 := two_ne_zero_of_three (K := K) hcard
  obtain ⟨i, R, hR, hRe, hvR⟩ := nf_ne u v hu hv (by rw [hc]; exact h2)
  rw [hc] at hvR
  obtain ⟨j, k, hij, hik, hjk⟩ := exists_two_other i hn
  have i1 : R⁻¹ * R = 1 := Matrix.nonsing_inv_mul _ hR
  have i2 : R * R⁻¹ = 1 := Matrix.mul_nonsing_inv _ hR
  have hAnf := conj_normal hR hA hRe hvR
  have e : vecMulVec (Pi.single i (1 : K)) ((2 : K) • Pi.single i (1 : K)) = (2 : K) • Eu i i := by
    rw [Eu_eq_vecMulVec]; ext a b; simp [vecMulVec_apply]; ring
  rw [e] at hAnf
  have hinv := n2_inv (K := K) i
  have hAnfu : IsUnit ((-1 : K) • 1 + (2 : K) • Eu i i : Matrix (Fin n) (Fin n) K).det :=
    Matrix.isUnit_det_of_right_inverse hinv
  have hdA : ((-1 : K) • 1 + (2 : K) • Eu i i : Matrix (Fin n) (Fin n) K).det = 1 := by
    rw [← hAnf, det_conj i1, hdet]
  have hsymm1 : (Eu i j + Eu j i : Matrix (Fin n) (Fin n) K)ᵀ = Eu i j + Eu j i := by
    rw [Matrix.transpose_add, Eu_transpose, Eu_transpose, add_comm]
  have hsymm2 : (Eu i k + Eu k i : Matrix (Fin n) (Fin n) K)ᵀ = Eu i k + Eu k i := by
    rw [Matrix.transpose_add, Eu_transpose, Eu_transpose, add_comm]
  refine finish i1 i2 hAnf hAnfu (B0 := Eu i j + Eu j i) (C0 := Eu i k + Eu k i)
    (P := (-1 : K) • 1 + (2 : K) • Eu i i - (2 : K) • Eu j k) hsymm1 hsymm2
    (n2_move hij hik hjk) ?_ (servable_n2 hcard hij hik hjk) g k0 hk0
  have : ((-1 : K) • 1 + (2 : K) • Eu i i - (2 : K) • Eu j k : Matrix (Fin n) (Fin n) K) =
      ((-1 : K) • 1 + (2 : K) • Eu i i) + (-2 : K) • Eu j k := by module
  rw [this, det_add_Eu hAnfu j k (-2), hdA]
  rw [Matrix.inv_eq_right_inv hinv]
  simp [Eu_apply, Matrix.one_apply, hjk.symm, hik.symm, hik, hjk]

end CFSG.LeanEval.Ore
