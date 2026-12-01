module

public import LeanEval.Ore.Lie.PSU.Small2.Q3.Lift
public import LeanEval.Ore.Lie.PSU.Small2.Q3.Rk1
public import LeanEval.Ore.Lie.PSU.Small2.Q3.NonCyc

/-!
The rank-one-shift case of the `3 × 3` factorisation.
-/

public section

namespace CFSG.LeanEval.Ore.SUn.Small2.Q3

open Matrix Polynomial CFSG.LeanEval.Ore

variable {K : Type*} [Field K]

theorem rank_one_outer3 {N : Matrix (Fin 3) (Fin 3) K} (h : N.rank = 1) :
    ∃ u w : Fin 3 → K, u ≠ 0 ∧ w ≠ 0 ∧ N = vecMulVec u w := by
  have hfr : Module.finrank K (LinearMap.range N.mulVecLin) = 1 := h
  obtain ⟨v, hv0, hv⟩ := (finrank_eq_one_iff' (K := K) (V := LinearMap.range N.mulVecLin)).mp hfr
  have hmem : ∀ j : Fin 3, N *ᵥ Pi.single j (1 : K) ∈ LinearMap.range N.mulVecLin :=
    fun j => ⟨Pi.single j 1, rfl⟩
  choose φ hφ using fun j => hv ⟨N *ᵥ Pi.single j (1 : K), hmem j⟩
  have hN : N = vecMulVec (v : Fin 3 → K) φ := by
    ext i j
    have h1 := congrArg (fun w : LinearMap.range N.mulVecLin => (w : Fin 3 → K) i) (hφ j)
    simp only [Submodule.coe_smul, Pi.smul_apply, smul_eq_mul] at h1
    rw [vecMulVec_apply, mul_comm, h1]
    simp
  have hv' : (v : Fin 3 → K) ≠ 0 := fun h0 => hv0 (Subtype.ext h0)
  refine ⟨v, φ, hv', ?_, hN⟩
  intro hφ0
  rw [hφ0] at hN
  have : N = 0 := by rw [hN]; simp
  rw [this, Matrix.rank_zero] at h
  omega

theorem fact_conj' {f g : K[X]} {M0 B0 E0 : Matrix (Fin 3) (Fin 3) K} (hM : M0 = B0 * E0)
    (hB : GLCore.IsCyc B0 f) (hE : GLCore.IsCyc E0 g) (P Pi : Matrix (Fin 3) (Fin 3) K)
    (h1 : P * Pi = 1) (h2 : Pi * P = 1) (M : Matrix (Fin 3) (Fin 3) K) (hMP : M = P * M0 * Pi) :
    ∃ B E : Matrix (Fin 3) (Fin 3) K, M = B * E ∧ GLCore.IsCyc B f ∧ GLCore.IsCyc E g := by
  refine ⟨_, _, ?_, GLCore.isCyc_conjM _ _ h1 h2 hB, GLCore.isCyc_conjM _ _ h1 h2 hE⟩
  rw [hMP, hM]
  calc P * (B0 * E0) * Pi = P * B0 * (Pi * P) * E0 * Pi := by
        rw [h2, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    _ = _ := by simp only [Matrix.mul_assoc]

variable [CharP K 3]

theorem rk_case [Fintype K] (hK : Fintype.card K = 9) (θ : K) (hθ : θ ^ 2 = θ + 1)
    {d0 f0 f1 f2 g0 g1 g2 : Nat} {tab : List (List Nat)} (hT : RkOK d0 f0 f1 f2 g0 g1 g2 tab)
    (hd0 : fe d0 ≠ 0) (M : Matrix (Fin 3) (Fin 3) K) (c : K)
    (hr : (M - c • (1 : Matrix (Fin 3) (Fin 3) K)).rank = 1) (hdet : M.det = F9.ev θ hθ (fe d0)) :
    ∃ B E : Matrix (Fin 3) (Fin 3) K, M = B * E ∧
      GLCore.IsCyc B (cubic (F9.ev θ hθ (fe f0)) (F9.ev θ hθ (fe f1)) (F9.ev θ hθ (fe f2))) ∧
      GLCore.IsCyc E (cubic (F9.ev θ hθ (fe g0)) (F9.ev θ hθ (fe g1)) (F9.ev θ hθ (fe g2))) := by
  obtain ⟨u, w, hu, hw, hN⟩ := rank_one_outer3 hr
  obtain ⟨P, hPu, hPN⟩ := rk1_conj u w hu hw
  set t := w ⬝ᵥ u with ht
  set M1 : Matrix (Fin 3) (Fin 3) K := c • 1 + Rt t with hM1
  have hMc : M = c • 1 + vecMulVec u w := by rw [← hN]; abel
  have hMP : M * P = P * M1 := by
    rw [hMc, hM1, Matrix.add_mul, hPN, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
      Matrix.mul_one]
  have hdetM1 : M1.det = (c + t) * c * c := by
    simp [hM1, Rt, Matrix.det_fin_three]
  have hdetM : M.det = M1.det := by
    have h := congrArg Matrix.det hMP
    rw [Matrix.det_mul, Matrix.det_mul] at h
    exact mul_right_cancel₀ hPu.ne_zero (by rw [h, mul_comm])
  have hev0 : F9.ev θ hθ (fe d0) ≠ 0 := fun h => hd0 ((F9.ev_injective θ hθ) (by rw [h, map_zero]))
  have hc0 : c ≠ 0 := by
    rintro rfl
    apply hev0
    rw [← hdet, hdetM, hdetM1]; ring
  obtain ⟨z, hz⟩ := F9.ev_surjective hK θ hθ c
  obtain ⟨cc, hcc, rfl⟩ := fe_surj z
  have hcc0 : cc ≠ 0 := by
    rintro rfl
    apply hc0
    rw [← hz]
    have : fe 0 = 0 := by decide
    rw [this, map_zero]
  obtain ⟨e, he, he4⟩ := hT.2 cc hcc hcc0
  obtain ⟨hlen, hprod, hB, hE, hd, hshape⟩ := hT.1 e he
  rw [he4] at hshape
  have hprodK := congrArg (fun A : M3 => A.map (F9.ev θ hθ)) hprod
  simp only [Matrix.map_mul] at hprodK
  set b := fe (e.getD 0 0) with hb
  have hdb : b * fe cc * fe cc = fe d0 := by
    rw [← hd, hshape]; simp [det3, rep3]
  have hevb : F9.ev θ hθ b = c + t := by
    have h1 : F9.ev θ hθ b * c * c = (c + t) * c * c :=
      calc F9.ev θ hθ b * c * c = F9.ev θ hθ (b * fe cc * fe cc) := by rw [map_mul, map_mul, hz]
        _ = F9.ev θ hθ (fe d0) := by rw [hdb]
        _ = M.det := hdet.symm
        _ = (c + t) * c * c := by rw [hdetM, hdetM1]
    exact mul_right_cancel₀ hc0 (mul_right_cancel₀ hc0 h1)
  have hM0 : (fm e 0).map (F9.ev θ hθ) = M1 := by
    rw [hshape]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [rep3, hM1, Rt, hevb, hz, Matrix.one_apply]
  rw [hM0] at hprodK
  have h1 : P * P⁻¹ = 1 := Matrix.mul_nonsing_inv P hPu
  have h2 : P⁻¹ * P = 1 := Matrix.nonsing_inv_mul P hPu
  refine fact_conj' hprodK.symm (lift_okc θ hθ hB) (lift_okc θ hθ hE) P P⁻¹ h1 h2 M ?_
  calc M = M * P * P⁻¹ := by rw [Matrix.mul_assoc, h1, Matrix.mul_one]
    _ = P * M1 * P⁻¹ := by rw [hMP]

end CFSG.LeanEval.Ore.SUn.Small2.Q3
