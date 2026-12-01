module

public import LeanEval.FiveTransitive.PattonSRFin
public import LeanEval.FiveTransitive.PattonV
public import CFSG.Quasithin.Background.G1Module

@[expose] public section

namespace CFSG.Applications.LeanEval.FiveTransitive.Patton

open Matrix

variable {F : Type} [Field F] {r : ℕ}

/-- Every transvection `1 + u vᵀ` of `SL(r+2,F)` is conjugate to some `tau φ`, `φ ≠ 0`. -/
theorem exists_conj_tau {u v : Fin (r + 2) → F} (hu : u ≠ 0) (hv : v ≠ 0) (huv : v ⬝ᵥ u = 0)
    (T : SL r F) (hT : (T : Matrix (Fin (r + 2)) (Fin (r + 2)) F) = 1 + vecMulVec u v) :
    ∃ (g : SL r F) (φ : Vz r F), φ ≠ 0 ∧ g * T * g⁻¹ = tau φ := by
  obtain ⟨g0, hg0⟩ := CFSG.Quasithin.G1.exists_smul_single_eq (n := r + 2) (by omega) 0 hu
  rw [CFSG.Quasithin.G1.smul_eq_mulVec'] at hg0
  have hinv : ((g0⁻¹ : SL r F) : Matrix (Fin (r + 2)) (Fin (r + 2)) F) *
      (g0 : Matrix (Fin (r + 2)) (Fin (r + 2)) F) = 1 := by
    rw [← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel]; rfl
  have hinv' : (g0 : Matrix (Fin (r + 2)) (Fin (r + 2)) F) *
      ((g0⁻¹ : SL r F) : Matrix (Fin (r + 2)) (Fin (r + 2)) F) = 1 := by
    rw [← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel]; rfl
  have hge : ((g0⁻¹ : SL r F) : Matrix (Fin (r + 2)) (Fin (r + 2)) F) *ᵥ u = e0 r F := by
    rw [← hg0, Matrix.mulVec_mulVec, hinv, Matrix.one_mulVec]
    simp [e0]
  have hφ0 : (v ᵥ* (g0 : Matrix (Fin (r + 2)) (Fin (r + 2)) F)) 0 = 0 := by
    have : (v ᵥ* (g0 : Matrix (Fin (r + 2)) (Fin (r + 2)) F)) ⬝ᵥ (Pi.single 0 1) = v ⬝ᵥ u := by
      rw [← Matrix.dotProduct_mulVec, hg0]
    simpa [huv] using this
  refine ⟨g0⁻¹, ⟨v ᵥ* (g0 : Matrix (Fin (r + 2)) (Fin (r + 2)) F), hφ0⟩, ?_, ?_⟩
  · intro h
    apply hv
    have h' : v ᵥ* (g0 : Matrix (Fin (r + 2)) (Fin (r + 2)) F) = 0 := congrArg Subtype.val h
    calc v = v ᵥ* ((g0 : Matrix (Fin (r + 2)) (Fin (r + 2)) F) *
          ((g0⁻¹ : SL r F) : Matrix (Fin (r + 2)) (Fin (r + 2)) F)) := by rw [hinv', Matrix.vecMul_one]
      _ = 0 := by rw [← Matrix.vecMul_vecMul, h', Matrix.zero_vecMul]
  · apply Subtype.ext
    rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul, hT, inv_inv]
    change _ = 1 + vecMulVec (e0 r F) _
    rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, hinv, Matrix.mul_vecMulVec,
      Matrix.vecMulVec_mul, hge]

/-- The reindexing `Fin 2 ⊕ Fin r ≃ Fin (r + 2)`. -/
def eqv (r : ℕ) : Fin 2 ⊕ Fin r ≃ Fin (r + 2) := finSumFinEquiv.trans (finCongr (add_comm 2 r))

/-- Transport of `GS` to `SL r F`. -/
def PhiHom (r : ℕ) (F : Type) [Field F] : SR.GS r F →* SL r F where
  toFun g := ⟨(g : Matrix (Fin 2 ⊕ Fin r) (Fin 2 ⊕ Fin r) F).submatrix (eqv r).symm (eqv r).symm, by
    rw [Matrix.det_submatrix_equiv_self]; exact g.2⟩
  map_one' := by
    apply Subtype.ext
    exact Matrix.submatrix_one_equiv (eqv r).symm
  map_mul' g h := by
    apply Subtype.ext
    change (((g * h : SR.GS r F)) : Matrix (Fin 2 ⊕ Fin r) (Fin 2 ⊕ Fin r) F).submatrix
        (eqv r).symm (eqv r).symm = _
    rw [Matrix.SpecialLinearGroup.coe_mul]
    exact (Matrix.submatrix_mul_equiv _ _ _ (eqv r).symm _).symm

theorem PhiHom_coe (g : SR.GS r F) :
    ((PhiHom r F g : SL r F) : Matrix (Fin (r + 2)) (Fin (r + 2)) F) =
      (g : Matrix (Fin 2 ⊕ Fin r) (Fin 2 ⊕ Fin r) F).submatrix (eqv r).symm (eqv r).symm := rfl

theorem PhiHom_surjective : Function.Surjective (PhiHom r F) := by
  intro h
  refine ⟨⟨(h : Matrix (Fin (r + 2)) (Fin (r + 2)) F).submatrix (eqv r) (eqv r), by
    rw [Matrix.det_submatrix_equiv_self]; exact h.2⟩, ?_⟩
  apply Subtype.ext
  show ((h : Matrix (Fin (r + 2)) (Fin (r + 2)) F).submatrix (eqv r) (eqv r)).submatrix
    (eqv r).symm (eqv r).symm = (h : Matrix (Fin (r + 2)) (Fin (r + 2)) F)
  rw [Matrix.submatrix_submatrix]
  simp

/-- The image of a rank-one element of `V₂` is a transvection `1 + u vᵀ`. -/
theorem PhiHom_uG (a : Fin 2 → F) (b : Fin r → F) :
    ((PhiHom r F (SR.uG (vecMulVec a b)) : SL r F) : Matrix (Fin (r + 2)) (Fin (r + 2)) F) =
      1 + vecMulVec (fun i => Sum.elim a (0 : Fin r → F) ((eqv r).symm i)) (fun i => Sum.elim (0 : Fin 2 → F) b ((eqv r).symm i)) := by
  rw [PhiHom_coe]
  ext i j
  have h1 : ((SR.uG (vecMulVec a b) : SR.GS r F) : Matrix (Fin 2 ⊕ Fin r) (Fin 2 ⊕ Fin r) F) =
      fromBlocks 1 (vecMulVec a b) 0 1 := rfl
  rw [h1]
  simp only [Matrix.submatrix_apply, Matrix.add_apply, vecMulVec_apply]
  have hij : (1 : Matrix (Fin (r + 2)) (Fin (r + 2)) F) i j =
      if (eqv r).symm i = (eqv r).symm j then 1 else 0 := by
    simp [Matrix.one_apply, (eqv r).symm.injective.eq_iff]
  rw [hij]
  generalize (eqv r).symm i = x
  generalize (eqv r).symm j = y
  rcases x with x | x <;> rcases y with y | y <;> simp [Matrix.one_apply, vecMulVec_apply]

theorem noRankOne_comap (H : Subgroup (SL r F))
    (hsr : ∀ (g : SL r F) (φ : Vz r F), g⁻¹ * tau φ * g ∈ H → φ = 0) :
    SR.NoRankOne (H.comap (PhiHom r F)) := by
  intro x a b ha hb hmem
  set T := PhiHom r F (SR.uG (vecMulVec a b)) with hTdef
  have hT := PhiHom_uG (F := F) (r := r) a b
  have hmem' : (PhiHom r F x)⁻¹ * T * PhiHom r F x ∈ H := by
    have := hmem
    rw [Subgroup.mem_comap, map_mul, map_mul, map_inv] at this
    exact this
  have hu : (fun i => Sum.elim a (0 : Fin r → F) ((eqv r).symm i)) ≠ (0 : Fin (r + 2) → F) := by
    intro h
    obtain ⟨i, hi⟩ := Function.ne_iff.mp ha
    have := congrFun h (eqv r (Sum.inl i))
    simp at this
    exact hi this
  have hv : (fun i => Sum.elim (0 : Fin 2 → F) b ((eqv r).symm i)) ≠ (0 : Fin (r + 2) → F) := by
    intro h
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hb
    have := congrFun h (eqv r (Sum.inr i))
    simp at this
    exact hi this
  have huv : (fun i => Sum.elim (0 : Fin 2 → F) b ((eqv r).symm i)) ⬝ᵥ (fun i => Sum.elim a (0 : Fin r → F) ((eqv r).symm i)) = 0 := by
    apply Finset.sum_eq_zero
    intro i _
    rcases h : (eqv r).symm i with x | x <;> simp [h]
  obtain ⟨g, φ, hφ, hg⟩ := exists_conj_tau hu hv huv T hT
  apply hφ
  apply hsr (g * PhiHom r F x) φ
  have : (g * PhiHom r F x)⁻¹ * tau φ * (g * PhiHom r F x) = (PhiHom r F x)⁻¹ * T * PhiHom r F x := by
    rw [← hg]; group
  rw [this]; exact hmem'

end CFSG.Applications.LeanEval.FiveTransitive.Patton
