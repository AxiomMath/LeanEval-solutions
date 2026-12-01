module

public import Mathlib.Algebra.CharP.Invertible
public import Mathlib.LinearAlgebra.QuadraticForm.Basic
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.LinEquiv.Rationality.ConicProof.DescentLemmas

set_option maxSynthPendingDepth 3

/-!
# Conic proof assembly: linear algebra helpers (diagonalising a ternary quadratic form)
-/

@[expose] public noncomputable section

namespace KLOS.Conic.Assembly

open scoped Matrix

lemma diag_aux {E : Type*} [CommRing E] (P B : Fin 3 → Fin 3 → E) (z d : Fin 3 → E)
    (h : ∀ a b, ∑ i, ∑ j, P i a * B i j * P j b = if a = b then d a else 0) :
    ∑ i, ∑ j, B i j * ((∑ a, P i a * z a) * (∑ b, P j b * z b)) = ∑ a, d a * z a ^ 2 := by
  have h' : ∀ a b, ∑ i, ∑ j, P i a * B i j * P j b = if a = b then d a else 0 := h
  have e : ∀ a b, (∑ i, ∑ j, P i a * B i j * P j b) = if a = b then d a else 0 := h'
  simp only [Fin.sum_univ_three] at e ⊢
  have e00 := e 0 0; have e01 := e 0 1; have e02 := e 0 2
  have e10 := e 1 0; have e11 := e 1 1; have e12 := e 1 2
  have e20 := e 2 0; have e21 := e 2 1; have e22 := e 2 2
  simp at e00 e01 e02 e10 e11 e12 e20 e21 e22
  linear_combination (z 0 * z 0) * e00 + (z 0 * z 1) * e01 + (z 0 * z 2) * e02
    + (z 1 * z 0) * e10 + (z 1 * z 1) * e11 + (z 1 * z 2) * e12
    + (z 2 * z 0) * e20 + (z 2 * z 1) * e21 + (z 2 * z 2) * e22

lemma exists_diag_relation {k : Type*} [Field k] [CharZero k] {E : Type*} [CommRing E] [Algebra k E]
    (B : Matrix (Fin 3) (Fin 3) k) (hB : B.IsSymm) (hdet : B.det ≠ 0) (w : Fin 3 → E)
    (hrel : ∑ i, ∑ j, algebraMap k E (B i j) * (w i * w j) = 0) :
    ∃ (T : Matrix (Fin 3) (Fin 3) k) (d : Fin 3 → k), T.det ≠ 0 ∧ (∀ i, d i ≠ 0) ∧
      ∑ i, algebraMap k E (d i) * (∑ j, algebraMap k E (T i j) * w j) ^ 2 = 0 := by
  have hsymm : LinearMap.IsSymm (Matrix.toBilin' B) := by
    refine ⟨fun x y => ?_⟩
    simp only [Matrix.toBilin'_apply']
    simp only [RingHom.id_apply]
    rw [Matrix.dotProduct_mulVec, dotProduct_comm y, ← Matrix.vecMul_transpose, hB.eq]
  obtain ⟨v0, hv0⟩ := LinearMap.BilinForm.exists_orthogonal_basis hsymm
  let e : Fin (Module.finrank k (Fin 3 → k)) ≃ Fin 3 := finCongr (by simp)
  let v := v0.reindex e
  have hv : ∀ a c, a ≠ c → Matrix.toBilin' B (v a) (v c) = 0 := by
    intro a c hac
    have := hv0 (i := e.symm a) (j := e.symm c) (fun h => hac (e.symm.injective h))
    simpa [v] using this
  let P : Matrix (Fin 3) (Fin 3) k := (Pi.basisFun k (Fin 3)).toMatrix v
  have hP : ∀ i a, P i a = v a i := by
    intro i a; simp [P, Module.Basis.toMatrix_apply]
  have hPdet : P.det ≠ 0 := by
    have := (Pi.basisFun k (Fin 3)).isUnit_det v
    rw [Module.Basis.det_apply] at this
    exact this.ne_zero
  let d : Fin 3 → k := fun a => ∑ i, ∑ j, P i a * B i j * P j a
  have hD : ∀ a b, ∑ i, ∑ j, P i a * B i j * P j b = if a = b then d a else 0 := by
    intro a b
    split_ifs with hab
    · subst hab; rfl
    · have := hv a b hab
      rw [Matrix.toBilin'_apply'] at this
      rw [← this]
      simp only [hP, dotProduct, Matrix.mulVec, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      ring
  have hDm : Pᵀ * B * P = Matrix.diagonal d := by
    ext a b
    rw [Matrix.mul_assoc, Matrix.mul_apply]
    simp only [Matrix.transpose_apply, Matrix.mul_apply, Finset.sum_mul, Matrix.diagonal_apply]
    rw [← hD a b]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  have hdd : ∀ a, d a ≠ 0 := by
    have h1 : (Matrix.diagonal d).det ≠ 0 := by
      rw [← hDm, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
      exact mul_ne_zero (mul_ne_zero hPdet hdet) hPdet
    rw [Matrix.det_diagonal] at h1
    intro a ha
    exact h1 (Finset.prod_eq_zero (Finset.mem_univ a) ha)
  have hPT : P * P⁻¹ = 1 := Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hPdet)
  refine ⟨P⁻¹, d, ?_, hdd, ?_⟩
  · rw [Matrix.det_nonsing_inv]
    simp [hPdet]
  · set z : Fin 3 → E := fun a => ∑ j, algebraMap k E (P⁻¹ a j) * w j with hz
    have hw : ∀ i, w i = ∑ a, algebraMap k E (P i a) * z a := by
      intro i
      have : ∀ i j, ∑ a, P i a * P⁻¹ a j = if i = j then 1 else 0 := by
        intro i j
        have := congrFun (congrFun hPT i) j
        simpa [Matrix.mul_apply, Matrix.one_apply] using this
      simp only [hz, Finset.mul_sum, ← mul_assoc]
      rw [Finset.sum_comm]
      simp only [← Finset.sum_mul, ← map_mul, ← map_sum, this]
      simp
    have key := diag_aux (fun i a => algebraMap k E (P i a)) (fun i j => algebraMap k E (B i j))
      z (fun a => algebraMap k E (d a)) (by
        intro a b
        have := congrArg (algebraMap k E) (hD a b)
        simp only [map_sum, map_mul] at this
        rw [this]
        split_ifs <;> simp)
    have hrel' : ∑ i, ∑ j, algebraMap k E (B i j) *
        ((∑ a, algebraMap k E (P i a) * z a) * (∑ b, algebraMap k E (P j b) * z b)) = 0 := by
      rw [← hrel]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [← hw i, ← hw j]
    rw [hrel'] at key
    exact key.symm

/-- An invertible change of basis preserves linear independence. -/
lemma linearIndependent_matrix_comb {R M : Type*} [Field R] [AddCommGroup M] [Module R M]
    {n : ℕ} (w : Fin n → M) (hw : LinearIndependent R w) (T : Matrix (Fin n) (Fin n) R)
    (hT : T.det ≠ 0) : LinearIndependent R (fun i => ∑ j, T i j • w j) := by
  rw [Fintype.linearIndependent_iff] at hw ⊢
  intro c hc
  have h1 : ∀ j, (c ᵥ* T) j = 0 := by
    apply hw
    simp only [Matrix.vecMul, dotProduct, Finset.sum_smul, mul_smul]
    rw [Finset.sum_comm]
    simpa [Finset.smul_sum] using hc
  have h2 : c ᵥ* T = 0 := funext h1
  have hu : IsUnit T := (Matrix.isUnit_iff_isUnit_det T).mpr (isUnit_iff_ne_zero.mpr hT)
  have h3 := congrArg (fun x => x ᵥ* T⁻¹) h2
  simp only [Matrix.vecMul_vecMul, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hT),
    Matrix.vecMul_one, Matrix.zero_vecMul] at h3
  exact fun i => congrFun h3 i

end KLOS.Conic.Assembly

end
