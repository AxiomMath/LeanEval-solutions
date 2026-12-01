module

public import LeanEval.Ore.Lie.PSU.Small2.Q3.Field
public import LeanEval.Ore.Lie.PSU.Small2.Q3.Check
public import LeanEval.Ore.Lie.PSU.Small2.Q3.Cyc

/-!
Transport of the `F9` tables to a field `K` with a root `θ` of `X² = X + 1`.
-/

public section

namespace CFSG.LeanEval.Ore.SUn.Small2.Q3

open Matrix Polynomial CFSG.LeanEval.Ore

variable {K : Type*} [Field K] [CharP K 3]

theorem det3_eq_det (A : M3) : det3 A = A.det := by
  rw [Matrix.det_fin_three]; simp only [det3]

theorem map_det3 (θ : K) (hθ : θ ^ 2 = θ + 1) (A : M3) :
    (A.map (F9.ev θ hθ)).det = F9.ev θ hθ (det3 A) := by
  rw [det3_eq_det]
  exact (RingHom.map_det (F9.ev θ hθ) A).symm

theorem lift_okc (θ : K) (hθ : θ ^ 2 = θ + 1) {M : M3} {v : Fin 3 → F9} {a0 a1 a2 : F9}
    (h : okc M v a0 a1 a2) :
    GLCore.IsCyc (M.map (F9.ev θ hθ))
      (cubic (F9.ev θ hθ a0) (F9.ev θ hθ a1) (F9.ev θ hθ a2)) := by
  obtain ⟨ht, hs, hd, hk⟩ := h
  set ev := F9.ev θ hθ with hev
  have hmap : ∀ i j, (M.map ev) i j = ev (M i j) := fun i j => rfl
  refine isCyc_of_krylov (v := ev ∘ v) ?_ ?_
  · refine charpoly_eq_cubic _ ?_ ?_ ?_
    · simp only [hmap]
      have := congrArg ev ht
      simpa only [tr3, map_add, map_neg] using this
    · simp only [hmap]
      have := congrArg ev hs
      simpa only [s23, map_add, map_sub, map_mul] using this
    · rw [map_det3, hd, map_neg]
  · have hkm : krylovMat (M.map ev) (ev ∘ v) = (kry3 M v).map ev := by
      ext i j
      fin_cases j
      · simp [krylovMat, kry3]
      · simp [krylovMat, kry3, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
      · simp [krylovMat, kry3, Matrix.mulVec, dotProduct, Fin.sum_univ_three, pow_succ, Matrix.mul_apply]
    rw [hkm, Matrix.isUnit_iff_isUnit_det, map_det3]
    exact isUnit_iff_ne_zero.2 (fun h0 => hk ((F9.ev_injective θ hθ) (by rw [h0, map_zero])))

theorem isCyc_compM (a0 a1 a2 : K) : GLCore.IsCyc (compM a0 a1 a2) (cubic a0 a1 a2) := by
  refine isCyc_of_krylov (v := Pi.single 0 1) ?_ ?_
  · refine charpoly_eq_cubic _ ?_ ?_ ?_
    · simp [compM]
    · simp [compM]
    · rw [Matrix.det_fin_three]; simp [compM]
  · have : krylovMat (compM a0 a1 a2) (Pi.single 0 1) = 1 := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [krylovMat, compM, pow_succ, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
          Matrix.mul_apply, Pi.single_apply]
    rw [this]; exact isUnit_one
  
theorem map_compM (θ : K) (hθ : θ ^ 2 = θ + 1) (a0 a1 a2 : F9) :
    (compM a0 a1 a2).map (F9.ev θ hθ) = compM (F9.ev θ hθ a0) (F9.ev θ hθ a1) (F9.ev θ hθ a2) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [compM]

theorem fact_conj {f g : K[X]} {M0 B0 E0 : Matrix (Fin 3) (Fin 3) K} (hM : M0 = B0 * E0)
    (hB : GLCore.IsCyc B0 f) (hE : GLCore.IsCyc E0 g) (P : GL (Fin 3) K) (M : Matrix (Fin 3) (Fin 3) K)
    (hMP : M = (P : Matrix (Fin 3) (Fin 3) K) * M0 * (P⁻¹ : GL (Fin 3) K)) :
    ∃ B E : Matrix (Fin 3) (Fin 3) K, M = B * E ∧ GLCore.IsCyc B f ∧ GLCore.IsCyc E g := by
  have h1 : (P : Matrix (Fin 3) (Fin 3) K) * (P⁻¹ : GL (Fin 3) K) = 1 := by
    rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
  have h2 : (P⁻¹ : GL (Fin 3) K) * (P : Matrix (Fin 3) (Fin 3) K) = 1 := by
    rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
  refine ⟨_, _, ?_, GLCore.isCyc_conjM _ _ h1 h2 hB, GLCore.isCyc_conjM _ _ h1 h2 hE⟩
  rw [hMP, hM]
  calc (P : Matrix (Fin 3) (Fin 3) K) * (B0 * E0) * (P⁻¹ : GL (Fin 3) K)
      = (P : Matrix (Fin 3) (Fin 3) K) * B0 * ((P⁻¹ : GL (Fin 3) K) * P) * E0 * (P⁻¹ : GL (Fin 3) K) := by
        rw [h2, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    _ = _ := by simp only [Matrix.mul_assoc]

theorem charpoly_cubic_of (M : Matrix (Fin 3) (Fin 3) K) :
    M.charpoly = cubic (-M.det) (M 0 0 * M 1 1 - M 0 1 * M 1 0 + (M 0 0 * M 2 2 - M 0 2 * M 2 0) +
        (M 1 1 * M 2 2 - M 1 2 * M 2 1)) (-(M 0 0 + M 1 1 + M 2 2)) :=
  charpoly_eq_cubic M (by simp) rfl (neg_neg _).symm

/-- the cyclic case of the `3 × 3` factorisation, from a checked table -/
theorem cyc_case [Fintype K] (hK : Fintype.card K = 9) (θ : K) (hθ : θ ^ 2 = θ + 1)
    {p0 f0 f1 f2 g0 g1 g2 : Nat} {tab : List (List Nat)} (hT : CycOK p0 f0 f1 f2 g0 g1 g2 tab)
    (M : Matrix (Fin 3) (Fin 3) K) (hM : GLCore.IsCyc M M.charpoly)
    (hdet : M.det = -F9.ev θ hθ (fe p0)) :
    ∃ B E : Matrix (Fin 3) (Fin 3) K, M = B * E ∧
      GLCore.IsCyc B (cubic (F9.ev θ hθ (fe f0)) (F9.ev θ hθ (fe f1)) (F9.ev θ hθ (fe f2))) ∧
      GLCore.IsCyc E (cubic (F9.ev θ hθ (fe g0)) (F9.ev θ hθ (fe g1)) (F9.ev θ hθ (fe g2))) := by
  have hs := F9.ev_surjective hK θ hθ
  obtain ⟨z1, hz1⟩ := hs (M 0 0 * M 1 1 - M 0 1 * M 1 0 + (M 0 0 * M 2 2 - M 0 2 * M 2 0) +
        (M 1 1 * M 2 2 - M 1 2 * M 2 1))
  obtain ⟨z2, hz2⟩ := hs (-(M 0 0 + M 1 1 + M 2 2))
  obtain ⟨c1, hc1, rfl⟩ := fe_surj z1
  obtain ⟨c2, hc2, rfl⟩ := fe_surj z2
  obtain ⟨e, he, he0, he1⟩ := hT.2 c1 hc1 c2 hc2
  obtain ⟨hlen, hprod, hB, hE⟩ := hT.1 e he
  rw [he0, he1] at hprod
  have hprodK := congrArg (fun A : M3 => A.map (F9.ev θ hθ)) hprod
  simp only [Matrix.map_mul, map_compM] at hprodK
  have hcub : M.charpoly = cubic (F9.ev θ hθ (fe p0)) (F9.ev θ hθ (fe c1)) (F9.ev θ hθ (fe c2)) := by
    rw [charpoly_cubic_of, hdet, hz1, hz2, neg_neg]
  have hC := isCyc_compM (F9.ev θ hθ (fe p0)) (F9.ev θ hθ (fe c1)) (F9.ev θ hθ (fe c2))
  rw [← hcub] at hC
  obtain ⟨P, hP⟩ := GLCore.isCyc_conj hC hM
  exact fact_conj hprodK.symm (lift_okc θ hθ hB) (lift_okc θ hθ hE) P M hP

end CFSG.LeanEval.Ore.SUn.Small2.Q3
