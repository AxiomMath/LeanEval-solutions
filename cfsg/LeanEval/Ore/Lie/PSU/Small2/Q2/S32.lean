module

public import LeanEval.Ore.Lie.PSU.Small2.Q2.Quad

/-!
# S3-2: `SL₃` over a field with four elements

Every nonscalar, non-transvection `M ∈ SL₃(K)`, `Nat.card K = 4`, is `B * E` with `B` cyclic of
characteristic polynomial `X³ + X² + 1` and `E` cyclic of characteristic polynomial `X³ + X + 1`
(`= frev (X³ + X² + 1)`).
-/

public section

namespace CFSG.LeanEval.Ore.SUn.Small2.Q2

open Matrix Polynomial CFSG.LeanEval.Ore CFSG.LeanEval.Ore.GLCore

variable {K : Type*} [Field K] [Fintype K]

theorem quad_rel_of_not_cyc (M : Matrix (Fin 3) (Fin 3) K) (hnc : ¬ IsCyc M M.charpoly)
    (hns : ∀ c : K, M ≠ c • (1 : Matrix (Fin 3) (Fin 3) K)) :
    ∃ s t : K, M * M = s • M + t • (1 : Matrix (Fin 3) (Fin 3) K) := by
  have hint : IsIntegral K M := Algebra.IsIntegral.isIntegral _
  have hmon := minpoly.monic hint
  have hdvd : minpoly K M ∣ M.charpoly := Matrix.minpoly_dvd_charpoly M
  have hne : minpoly K M ≠ M.charpoly := fun h => hnc ⟨rfl, h⟩
  have hdeg : M.charpoly.natDegree = 3 := by
    rw [Matrix.charpoly_natDegree_eq_dim]; simp
  have hlt : (minpoly K M).natDegree < 3 := by
    by_contra hge
    push Not at hge
    obtain ⟨r, hr⟩ := hdvd
    have hrmon : r.Monic := Polynomial.Monic.of_mul_monic_left hmon (hr ▸ M.charpoly_monic)
    have h1 := Polynomial.Monic.natDegree_mul hmon hrmon
    rw [← hr, hdeg] at h1
    have h0 : r.natDegree = 0 := by omega
    have : r = 1 := by
      have h1' := Polynomial.eq_C_of_natDegree_eq_zero h0
      have h2' : r.coeff 0 = 1 := by simpa [h0] using hrmon.coeff_natDegree
      rw [h1', h2', map_one]
    apply hne
    rw [hr, this, mul_one]
  have hq := minpoly.aeval K M
  have hqe : minpoly K M = X ^ (minpoly K M).natDegree +
      ∑ i ∈ Finset.range (minpoly K M).natDegree, C ((minpoly K M).coeff i) * X ^ i := hmon.as_sum
  rw [hqe] at hq
  generalize (minpoly K M).natDegree = d at hlt hq
  interval_cases d
  · simp at hq
  · simp [aeval_X, aeval_C, Algebra.algebraMap_eq_smul_one] at hq
    exfalso
    exact hns (-(minpoly K M).coeff 0) (by rw [neg_smul]; exact eq_neg_of_add_eq_zero_left hq)
  · simp [aeval_X, aeval_C, Algebra.algebraMap_eq_smul_one, pow_two, Finset.sum_range_succ] at hq
    refine ⟨-(minpoly K M).coeff 1, -(minpoly K M).coeff 0, ?_⟩
    rw [eq_neg_of_add_eq_zero_left hq]
    module


section assembly

theorem tr3_compM {R : Type*} [CommRing R] (x y : R) : tr3 (compM x y) = x := by
  simp [tr3, compM]

theorem c2m3_compM {R : Type*} [CommRing R] (x y : R) : c2m3 (compM x y) = -y := by
  simp [c2m3, compM]

theorem det3_compM {R : Type*} [CommRing R] (x y : R) : det3 (compM x y) = 1 := by
  simp [det3, compM]

theorem det3_kry3_compM {R : Type*} [CommRing R] (x y : R) :
    det3 (kry3 (compM x y) ![1, 0, 0]) = 1 := by
  simp [det3, kry3, compM, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

theorem conj_mul {B E : Matrix (Fin 3) (Fin 3) K} (P Pi : Matrix (Fin 3) (Fin 3) K)
    (h1 : P * Pi = 1) (h2 : Pi * P = 1) : P * (B * E) * Pi = (P * B * Pi) * (P * E * Pi) := by
  symm
  calc (P * B * Pi) * (P * E * Pi) = P * B * (Pi * P) * E * Pi := by simp only [Matrix.mul_assoc]
    _ = P * B * E * Pi := by rw [h2, Matrix.mul_one]
    _ = P * (B * E) * Pi := by simp only [Matrix.mul_assoc]

theorem s3_two (hK : Fintype.card K = 4) (M : Matrix (Fin 3) (Fin 3) K) (hdet : M.det = 1)
    (hns : ∀ c : K, M ≠ c • (1 : Matrix (Fin 3) (Fin 3) K))
    (hnt : ¬ CFSG.LeanEval.Ore.SUn.Small2.IsTransv M) :
    ∃ B E : Matrix (Fin 3) (Fin 3) K, M = B * E ∧ IsCyc B (fPoly K) ∧ IsCyc E (gPoly K) := by
  have h2 := two_eq_zero_of_card4 hK
  let e : K ≃+* F4 := FiniteField.ringEquivOfCardEq (hK.trans F4.card_F4.symm)
  let φ : F4 →+* K := e.symm.toRingHom
  have hφ : ∀ x : K, φ (e x) = x := fun x => e.symm_apply_apply x
  by_cases hcyc : IsCyc M M.charpoly
  · -- cyclic case: conjugate to the companion matrix
    obtain ⟨r, -, -, -, hcomp, hBnum, hEnum⟩ := coverC (e (tr3 M)) (e (c2m3 M))
    set B0 := (dm4 r.2.2.1).map φ with hB0
    set E0 := (dm4 r.2.2.2.1).map φ with hE0
    have hBc : IsCyc B0 (fPoly K) := isCyc_f_of_cert φ _ _ hBnum
    have hEc : IsCyc E0 (gPoly K) := isCyc_g_of_cert φ _ _ hEnum
    have hC' : (compM (e (tr3 M)) (e (c2m3 M))).map φ = compM (tr3 M) (c2m3 M) := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [compM, hφ]
    have hCeq : compM (tr3 M) (c2m3 M) = B0 * E0 := by
      rw [← hC', hcomp, Matrix.map_mul]
    have hchar : (compM (tr3 M) (c2m3 M)).charpoly = M.charpoly := by
      rw [charpoly_three, charpoly_three, tr3_compM, c2m3_compM, det3_compM, det3_eq' M, hdet]
      have h2' : (2 : K[X]) = 0 := by
        rw [show (2 : K[X]) = C 2 from (map_ofNat C 2).symm, h2, map_zero]
      have : (C (-c2m3 M) : K[X]) = C (c2m3 M) := by
        rw [map_neg]; linear_combination (-(C (c2m3 M))) * h2'
      rw [this]
    have hCc : IsCyc (compM (tr3 M) (c2m3 M)) M.charpoly := by
      rw [← hchar]
      exact isCyc_of_kry3 _ ![1, 0, 0] (by rw [det3_kry3_compM]; exact one_ne_zero)
    obtain ⟨g, hg⟩ := isCyc_conj hCc hcyc
    have hg1 : (g : Matrix (Fin 3) (Fin 3) K) * (g⁻¹ : GL (Fin 3) K) = 1 := Units.mul_inv g
    have hg2 : ((g⁻¹ : GL (Fin 3) K) : Matrix (Fin 3) (Fin 3) K) * g = 1 := Units.inv_mul g
    refine ⟨g * B0 * (g⁻¹ : GL (Fin 3) K), g * E0 * (g⁻¹ : GL (Fin 3) K), ?_,
      isCyc_conjM _ _ hg1 hg2 hBc, isCyc_conjM _ _ hg1 hg2 hEc⟩
    rw [← conj_mul _ _ hg1 hg2, ← hCeq]; exact hg
  · -- noncyclic case: `M = a + N` with `N² = 0`
    obtain ⟨s, t, hst⟩ := quad_rel_of_not_cyc M hcyc hns
    obtain ⟨a, ha0, hNsq⟩ := quad_form hK M hdet hns s t hst
    have hN0 : M - a • (1 : Matrix (Fin 3) (Fin 3) K) ≠ 0 := fun h => hns a (sub_eq_zero.1 h)
    have ha1 : a ≠ 1 := by
      intro h
      apply hnt
      apply isTransv_of_sq M _ (by simpa using hns 1)
      have := hNsq
      rwa [h, one_smul] at this
    obtain ⟨P, hPu, hNP⟩ := nil_basis _ hNsq hN0
    have hqM : qM a = a • (1 : Matrix (Fin 3) (Fin 3) K) + !![0, 0, 0; 1, 0, 0; 0, 0, 0] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [qM]
    have hMP : M * P = P * qM a := by
      have h1 : M = (M - a • (1 : Matrix (Fin 3) (Fin 3) K)) + a • 1 := by abel
      rw [hqM, Matrix.mul_add, ← hNP, Matrix.mul_smul, Matrix.mul_one, h1, Matrix.add_mul,
        Matrix.smul_mul, Matrix.one_mul]
      abel
    have ha'0 : e a ≠ 0 := by simpa using ha0
    have ha'1 : e a ≠ 1 := by
      intro h; apply ha1; simpa using h
    obtain ⟨r, -, -, hQ, hBnum, hEnum⟩ := coverQ (e a) ha'0 ha'1
    set B0 := (dm4 r.2.1).map φ with hB0
    set E0 := (dm4 r.2.2.1).map φ with hE0
    have hBc : IsCyc B0 (fPoly K) := isCyc_f_of_cert φ _ _ hBnum
    have hEc : IsCyc E0 (gPoly K) := isCyc_g_of_cert φ _ _ hEnum
    have hqeq : qM a = B0 * E0 := by
      have : (qM (e a)).map φ = qM a := by
        ext i j; fin_cases i <;> fin_cases j <;> simp [qM, hφ]
      rw [← this, hQ, Matrix.map_mul]
    have hPi1 : P * P⁻¹ = 1 := Matrix.mul_nonsing_inv P hPu
    have hPi2 : P⁻¹ * P = 1 := Matrix.nonsing_inv_mul P hPu
    refine ⟨P * B0 * P⁻¹, P * E0 * P⁻¹, ?_, isCyc_conjM _ _ hPi1 hPi2 hBc,
      isCyc_conjM _ _ hPi1 hPi2 hEc⟩
    rw [← conj_mul _ _ hPi1 hPi2, ← hqeq, ← hMP, Matrix.mul_assoc, hPi1, Matrix.mul_one]

/-- transvections are products of two cyclic matrices of type `f` -/
theorem s3_transv (hK : Fintype.card K = 4) (M : Matrix (Fin 3) (Fin 3) K)
    (hT : CFSG.LeanEval.Ore.SUn.Small2.IsTransv M) :
    ∃ B E : Matrix (Fin 3) (Fin 3) K, M = B * E ∧ IsCyc B (fPoly K) ∧ IsCyc E (fPoly K) := by
  let e : K ≃+* F4 := FiniteField.ringEquivOfCardEq (hK.trans F4.card_F4.symm)
  let φ : F4 →+* K := e.symm.toRingHom
  have hN0 : M - 1 ≠ 0 := by
    intro h
    have h1 := hT.1
    rw [h, Matrix.rank_zero] at h1
    exact zero_ne_one h1
  obtain ⟨P, hPu, hNP⟩ := nil_basis _ hT.2 hN0
  obtain ⟨hBn, hEn, hQ⟩ := coverT
  set B0 := (dm4 70660).map φ with hB0
  set E0 := (dm4 20565).map φ with hE0
  have hBc : IsCyc B0 (fPoly K) := isCyc_f_of_cert φ _ _ hBn
  have hEc : IsCyc E0 (fPoly K) := isCyc_f_of_cert φ _ _ hEn
  have hqM : qM (1 : K) = (1 : K) • (1 : Matrix (Fin 3) (Fin 3) K) + !![0, 0, 0; 1, 0, 0; 0, 0, 0] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [qM]
  have hMP : M * P = P * qM (1 : K) := by
    have h3 : M * P = P * !![0, 0, 0; 1, 0, 0; 0, 0, 0] + P := by
      calc M * P = ((M - 1) + 1) * P := by rw [sub_add_cancel]
        _ = (M - 1) * P + P := by rw [Matrix.add_mul, Matrix.one_mul]
        _ = _ := by rw [hNP]
    rw [hqM, one_smul, Matrix.mul_add, Matrix.mul_one, h3, add_comm]
  have hqeq : qM (1 : K) = B0 * E0 := by
    have : (qM (1 : F4)).map φ = qM (1 : K) := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [qM]
    rw [← this, hQ, Matrix.map_mul]
  have hPi1 : P * P⁻¹ = 1 := Matrix.mul_nonsing_inv P hPu
  have hPi2 : P⁻¹ * P = 1 := Matrix.nonsing_inv_mul P hPu
  refine ⟨P * B0 * P⁻¹, P * E0 * P⁻¹, ?_, isCyc_conjM _ _ hPi1 hPi2 hBc, isCyc_conjM _ _ hPi1 hPi2 hEc⟩
  rw [← conj_mul _ _ hPi1 hPi2, ← hqeq, ← hMP, Matrix.mul_assoc, hPi1, Matrix.mul_one]

end assembly

end CFSG.LeanEval.Ore.SUn.Small2.Q2
