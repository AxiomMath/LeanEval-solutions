module

public import LeanEval.Ore.Lie.ExcResidue.F4Three.Cover.Reduce

/-!
# F4(3), Levi a: the cover `cover_F4a`

Statement of piece (3) of `F4Three/Pending.lean`, over the four sources `srcF4a` of `Cover/Data.lean`.
-/

@[expose] public section

namespace CFSG.LeanEval.Ore.ExcResidue.F4Three

open Matrix

theorem det_rep3 : ∀ i : Fin 12, (rep3 i.val).det = 1 := by decide +kernel
theorem det_rep2 : ∀ j : Fin 5, (rep2 j.val).det = 1 := by decide +kernel

theorem coe_rep3S (i : Fin 12) : ((rep3S i.val : Matrix.SpecialLinearGroup (Fin 3) F3) :
    Matrix (Fin 3) (Fin 3) F3) = rep3 i.val := by
  simp [rep3S, det_rep3 i]

theorem coe_rep2S (j : Fin 5) : ((rep2S j.val : Matrix.SpecialLinearGroup (Fin 2) F3) :
    Matrix (Fin 2) (Fin 2) F3) = rep2 j.val := by
  simp [rep2S, det_rep2 j]

def mkSL3 (R : Matrix (Fin 3) (Fin 3) F3) (h : R.det = 1) : Matrix.SpecialLinearGroup (Fin 3) F3 :=
  ⟨R, h⟩

@[simp] theorem coe_mkSL3 (R : Matrix (Fin 3) (Fin 3) F3) (h : R.det = 1) :
    (mkSL3 R h : Matrix (Fin 3) (Fin 3) F3) = R := rfl

/-- Conjugation in `SL₃(3)` from an invertible matrix intertwiner (up to sign). -/
theorem sl3_conj (A : Matrix.SpecialLinearGroup (Fin 3) F3) (i : Fin 12)
    (R : Matrix (Fin 3) (Fin 3) F3) (hR : R.det ≠ 0) (h : (A : Matrix (Fin 3) (Fin 3) F3) * R = R * rep3 i.val) :
    ∃ S : Matrix.SpecialLinearGroup (Fin 3) F3, A = S * rep3S i.val * S⁻¹ := by
  have hdet : R.det = 1 ∨ R.det = -1 := by
    revert hR; generalize R.det = x; revert x; decide
  rcases hdet with hd | hd
  · refine ⟨mkSL3 R hd, ?_⟩
    rw [eq_mul_inv_iff_mul_eq]
    ext1; simp [coe_rep3S, h]
  · refine ⟨mkSL3 (-R) (by rw [Matrix.det_neg, hd, Fintype.card_fin]; decide), ?_⟩
    rw [eq_mul_inv_iff_mul_eq]
    ext1; simp [coe_rep3S, h]

theorem gl2_conj (A : Matrix.SpecialLinearGroup (Fin 2) F3) (j : Fin 5)
    (R : Matrix (Fin 2) (Fin 2) F3) (hR : R.det ≠ 0) (h : (A : Matrix (Fin 2) (Fin 2) F3) * R = R * rep2 j.val) :
    ∃ S : Matrix.GeneralLinearGroup (Fin 2) F3,
      Matrix.SpecialLinearGroup.toGL A = S * Matrix.SpecialLinearGroup.toGL (rep2S j.val) * S⁻¹ := by
  have hd : IsUnit R.det := by
    have key : ∀ x : F3, x ≠ 0 → x = 1 ∨ x = -1 := by decide
    rcases key _ hR with h | h <;> rw [h]
    exacts [isUnit_one, isUnit_one.neg]
  have hu : IsUnit R := (Matrix.isUnit_iff_isUnit_det R).2 hd
  refine ⟨hu.unit, ?_⟩
  rw [eq_mul_inv_iff_mul_eq]
  ext1
  simpa [coe_rep2S] using h

theorem conj_aux {G : Type*} [Group G] (R P c Q d : G) :
    R * (P * c * P⁻¹ * (Q * d * Q⁻¹)) * R⁻¹ =
      R * P * c * (R * P)⁻¹ * (R * Q * d * (R * Q)⁻¹) := by
  group

theorem cover_F4a : ∀ A : Matrix.SpecialLinearGroup (Fin 3) F3 × Matrix.SpecialLinearGroup (Fin 2) F3,
    ∃ c ∈ srcF4a, ∃ opt : Bool, ∃ P Q : LGrp,
      incG1 A = P * c * P⁻¹ * (Q * partner opt c * Q⁻¹) := by
  rintro ⟨A1, A2⟩
  obtain ⟨i, hi, R1, hR1, h1⟩ := red3 A1 A1.2
  obtain ⟨j, hj, R2, hR2, h2⟩ := red2 A2 A2.2
  obtain ⟨S1, hS1⟩ := sl3_conj A1 ⟨i, hi⟩ R1 hR1 h1
  obtain ⟨S2, hS2⟩ := gl2_conj A2 ⟨j, hj⟩ R2 hR2 h2
  have hcore := core_ok ⟨i, hi⟩ ⟨j, hj⟩
  simp only [Fin.val_mk] at hcore hS1 hS2
  obtain ⟨hsrc, heq⟩ := hcore
  refine ⟨srcL (coreSrc (5 * i + j)), ?_, srcOpt (coreSrc (5 * i + j)), (S1, S2) * (corePQ (5 * i + j)).1,
    (S1, S2) * (corePQ (5 * i + j)).2, ?_⟩
  · exact List.mem_map.2 ⟨coreSrc (5 * i + j), List.mem_range.2 hsrc, rfl⟩
  · have hA : incG1 (A1, A2) = (S1, S2) * incG1 (rep3S i, rep2S j) * (S1, S2)⁻¹ := by
      refine Prod.ext ?_ ?_
      · exact hS1
      · exact hS2
    rw [hA, heq]
    exact conj_aux _ _ _ _ _

end CFSG.LeanEval.Ore.ExcResidue.F4Three
