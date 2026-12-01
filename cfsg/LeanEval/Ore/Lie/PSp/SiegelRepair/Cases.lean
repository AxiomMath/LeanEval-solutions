module

public import LeanEval.Ore.Lie.PSp.SiegelRepair.Calc
public import LeanEval.Ore.Lie.PSp.SiegelRepair.Finish
public import Mathlib.FieldTheory.Finite.Basic

/-!
# The two normal-form cases of `repair_BC0`
-/

public section

namespace CFSG.LeanEval.Ore

open CFSG.Open Matrix PSpTorus

variable {n : ℕ} {K : Type} [Field K]

lemma det_conj {A Q Q' : Matrix (Fin n) (Fin n) K} (hQ : Q * Q' = 1) : (Q * A * Q').det = A.det := by
  have : Q.det * Q'.det = 1 := by rw [← det_mul, hQ, det_one]
  rw [det_mul, det_mul]
  calc Q.det * A.det * Q'.det = (Q.det * Q'.det) * A.det := by ring
    _ = A.det := by rw [this, one_mul]

lemma exists_other {i j : Fin n} (hn : 3 ≤ n) : ∃ k : Fin n, i ≠ k ∧ j ≠ k := by
  by_contra hcon
  push Not at hcon
  have a := hcon ⟨0, by omega⟩
  have b := hcon ⟨1, by omega⟩
  have c := hcon ⟨2, by omega⟩
  simp only [ne_eq, Fin.ext_iff, Fin.val_mk] at a b c ⊢
  omega

lemma exists_two_other (i : Fin n) (hn : 3 ≤ n) : ∃ j k : Fin n, i ≠ j ∧ i ≠ k ∧ j ≠ k := by
  by_contra hcon
  push Not at hcon
  have a := hcon ⟨0, by omega⟩ ⟨1, by omega⟩
  have b := hcon ⟨0, by omega⟩ ⟨2, by omega⟩
  have c := hcon ⟨1, by omega⟩ ⟨2, by omega⟩
  simp only [ne_eq, Fin.ext_iff, Fin.val_mk] at a b c
  omega

/-- conjugating `s + u vᵀ` to the normal form -/
lemma conj_normal {R A : Matrix (Fin n) (Fin n) K} (hR : IsUnit R.det) {s : K} {u v w z : Fin n → K}
    (hA : A = s • 1 + vecMulVec u v) (hu : R *ᵥ w = u) (hv : v ᵥ* R = z) :
    R⁻¹ * A * R = s • 1 + vecMulVec w z := by
  have i1 : R⁻¹ * R = 1 := Matrix.nonsing_inv_mul _ hR
  have hw : R⁻¹ *ᵥ u = w := by rw [← hu, mulVec_mulVec, i1, one_mulVec]
  rw [hA, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, i1,
    Matrix.mul_vecMulVec, vecMulVec_mul, hw, hv]

lemma servable_n1 [Finite K] {i j k : Fin n} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (s : K) :
    SiegelServable n K (s • 1 + Eu i j + Eu j k) := by
  refine ⟨?_, ?_, ?_⟩
  · intro c h
    have := congrFun₂ h i j
    simp [Eu_apply, Matrix.one_apply, hij, hjk, hik, hij.symm] at this
  · rintro - ⟨u, v, h⟩
    refine rank1_c hij hik hjk (s - 1) ⟨u, v, ?_⟩
    rw [h]; module
  · rintro - ⟨u, v, h⟩
    refine rank1_c hij hik hjk (s + 1) ⟨u, v, ?_⟩
    rw [h]; module

theorem case_n1 [Finite K] (hn : 3 ≤ n) {s : K} (hs : s * s = 1) {u v : Fin n → K} (hu : u ≠ 0)
    (hv : v ≠ 0) (hc : v ⬝ᵥ u = 0) {A : Matrix (Fin n) (Fin n) K} (hA : A = s • 1 + vecMulVec u v)
    (hdet : A.det = 1) (g : GL (Fin n ⊕ Fin n) K) (k0 : StatedSp n K)
    (hk0 : ((((k0 : StatedSp n K) : GL (Fin n ⊕ Fin n) K) * g *
      ((k0 : StatedSp n K) : GL (Fin n ⊕ Fin n) K)⁻¹ : GL (Fin n ⊕ Fin n) K) :
        Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K) = levM A) :
    SiegelCell n K g := by
  obtain ⟨i, j, hij, R, hR, hRe, hvR⟩ := nf_zero u v hu hv hc
  obtain ⟨k, hik, hjk⟩ := exists_other (i := i) (j := j) hn
  have i1 : R⁻¹ * R = 1 := Matrix.nonsing_inv_mul _ hR
  have i2 : R * R⁻¹ = 1 := Matrix.mul_nonsing_inv _ hR
  have hAnf := conj_normal hR hA hRe hvR
  rw [← Eu_eq_vecMulVec] at hAnf
  have hinv := n1_inv_psp hij hs
  have hAnfu : IsUnit (s • 1 + Eu i j : Matrix (Fin n) (Fin n) K).det :=
    Matrix.isUnit_det_of_right_inverse hinv
  have hdA : (s • 1 + Eu i j : Matrix (Fin n) (Fin n) K).det = 1 := by
    rw [← hAnf, det_conj i1, hdet]
  have hsymm : (Eu i k + Eu k i : Matrix (Fin n) (Fin n) K)ᵀ = Eu i k + Eu k i := by
    rw [Matrix.transpose_add, Eu_transpose, Eu_transpose, add_comm]
  refine finish i1 i2 hAnf hAnfu (B0 := Eu j j) (C0 := Eu i k + Eu k i)
    (P := s • 1 + Eu i j + Eu j k) (by rw [Eu_transpose]) hsymm
    (n1_move hij hik hjk hs) ?_ (servable_n1 hij hik hjk s) g k0 hk0
  have : (s • 1 + Eu i j + Eu j k : Matrix (Fin n) (Fin n) K) = (s • 1 + Eu i j) + (1 : K) • Eu j k := by
    rw [one_smul]
  rw [this, det_add_Eu hAnfu j k 1, hdA]
  rw [n1_inv_psp' hij hs]
  simp [Eu_apply, Matrix.one_apply, hjk.symm, hik.symm, hik, hjk]

end CFSG.LeanEval.Ore
