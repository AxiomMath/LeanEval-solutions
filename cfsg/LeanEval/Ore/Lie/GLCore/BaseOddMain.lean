module

public import LeanEval.Ore.Lie.GLCore.BaseOddData

/-!
# GLCore: base case of the odd-characteristic construction

Characteristic-polynomial computations (`polyL_f`, `polyL_phi`: the cubic `(X² + X - 1)(X + 1)` and its quadratic factor), Krylov-matrix compatibility with ring maps (`mapMatrix_krylov`, `mapMatrix_vecMulVec`) and the main assembly of the small base case.
-/

public section

namespace CFSG.LeanEval.Ore.GLCore

open Matrix Polynomial CFSG.LeanEval.Ore CFSG.LeanEval.Ore.RCF

variable {K : Type*} [Field K]

theorem polyL_f : (polyL fCoef : K[X]) = (X ^ 2 + X - 1) * (X + 1) := by
  simp [polyL, fCoef]; rw [show (C (2 : K) : K[X]) = 2 from map_ofNat C 2]; ring

theorem polyL_phi : (polyL phiCoef : K[X]) = X ^ 2 + X - 1 := by
  simp [polyL, phiCoef]; ring

theorem f_monic : ((X ^ 2 + X - 1) * (X + 1) : K[X]).Monic := by
  monicity!

theorem f_natDegree : ((X ^ 2 + X - 1) * (X + 1) : K[X]).natDegree = 3 := by
  compute_degree!

theorem length_le_sum_of_ne_nil {α : Type*} : ∀ L : List (List α), (∀ c ∈ L, c ≠ []) →
    L.length ≤ (L.map List.length).sum
  | [], _ => by simp
  | c :: L, h => by
    have hc : c ≠ [] := h c (by simp)
    have := length_le_sum_of_ne_nil L (fun d hd => h d (by simp [hd]))
    have := List.length_pos_iff.2 hc
    simp only [List.length_cons, List.map_cons, List.sum_cons]; omega


section MapLemmas

variable {R S : Type*} [Field R] [Field S]

theorem mapMatrix_krylov (g : R →+* S) {n : ℕ} (B : Matrix (Fin n) (Fin n) R) (v : Fin n → R) :
    krylovMat (g.mapMatrix B) (fun i => g (v i)) = g.mapMatrix (krylovMat B v) := by
  ext i j
  simp only [krylovMat, Matrix.of_apply, RingHom.mapMatrix_apply, Matrix.map_apply]
  have hp : B.map g ^ (j : ℕ) = (B ^ (j : ℕ)).map g := (map_pow g.mapMatrix B j).symm
  rw [hp, RingHom.map_mulVec]
  rfl

theorem mapMatrix_vecMulVec (g : R →+* S) {n : ℕ} (u s : Fin n → R) :
    g.mapMatrix (vecMulVec u s) = vecMulVec (fun i => g (u i)) (fun i => g (s i)) := by
  ext i j; simp [vecMulVec]

theorem mapMatrix_mulVec (g : R →+* S) {n : ℕ} (M : Matrix (Fin n) (Fin n) R) (v : Fin n → R) :
    g.mapMatrix M *ᵥ (fun i => g (v i)) = fun i => g ((M *ᵥ v) i) := by
  ext i
  rw [RingHom.mapMatrix_apply, RingHom.map_mulVec]; rfl

end MapLemmas


theorem base_three_odd_main (hK : Nat.card K = 3) (A : Matrix (Fin 3) (Fin 3) K) (hA : A.det = 1)
    (htr : A = 1 ∨ 2 ≤ (A - 1).rank) (c0 r0 : Fin 3 → K) (hc : c0 ≠ 0) (hr : r0 ≠ 0) :
    PhiFact (X ^ 2 + X - 1 : K[X]) ((X ^ 2 + X - 1) * (X + 1)) A c0 r0 := by
  haveI : Finite K := Nat.finite_of_card_ne_zero (by omega)
  haveI : Fintype K := Fintype.ofFinite K
  have hcard : Fintype.card K = 3 := by rw [← Nat.card_eq_fintype_card]; exact hK
  obtain ⟨g, ginv, hg1, hg2⟩ : ∃ (g : ZMod 3 →+* K) (ginv : K → ZMod 3),
      (∀ x, g (ginv x) = x) ∧ (∀ y, ginv (g y) = y) :=
    ⟨(ZMod.ringEquivOfPrime K Nat.prime_three hcard : ZMod 3 ≃+* K).toRingHom,
      (ZMod.ringEquivOfPrime K Nat.prime_three hcard).symm,
      fun x => (ZMod.ringEquivOfPrime K Nat.prime_three hcard).apply_symm_apply x,
      fun y => (ZMod.ringEquivOfPrime K Nat.prime_three hcard).symm_apply_apply y⟩
  have hginj : Function.Injective g := fun a b h => by rw [← hg2 a, h, hg2]
  have hφinj : Function.Injective (g.mapMatrix : Matrix (Fin 3) (Fin 3) F3 → Matrix (Fin 3) (Fin 3) K) := by
    intro (M : Matrix (Fin 3) (Fin 3) F3) N h
    ext i j
    exact hginj (congrFun (congrFun h i) j)
  obtain ⟨L, hL, hsum, T, Ti, hTTi, hTiT, hTAT⟩ := exists_conj_bdMat A
  set L0 : List (List F3) := L.map (List.map ginv) with hL0
  have hLL : L0.map (List.map g) = L := by
    simp [hL0, List.map_map, Function.comp_def, hg1]
  have hbd : bdMat L 3 = g.mapMatrix (bdMat L0 3) := by
    have := bdMat_map g L0 3
    rwa [hLL] at this
  have hmem : L0 ∈ gen 3 3 := by
    refine mem_gen 3 3 L0 ?_ ?_ ?_
    · intro c hcm
      obtain ⟨c', hc', rfl⟩ := List.mem_map.1 hcm
      simpa using hL c' hc'
    · simpa [hL0, List.map_map, Function.comp_def] using hsum
    · have := length_le_sum_of_ne_nil L hL
      simp only [hL0, List.length_map]; omega
  obtain ⟨t, ht⟩ := checkAllO_sound _ _ oddTbl_check L0 hmem
  have hAeq : A = Ti * bdMat L 3 * T := by
    rw [← hTAT]
    calc A = (Ti * T) * A * (Ti * T) := by rw [hTiT, Matrix.one_mul, Matrix.mul_one]
      _ = Ti * (T * A * Ti) * T := by simp only [Matrix.mul_assoc]
  cases t with
  | skip =>
    have hd : (bdMat L0 3).det ≠ 1 := by simpa [validO] using ht
    have h1 : T.det * Ti.det = 1 := by rw [← det_mul, hTTi, det_one]
    have h2 := congrArg Matrix.det hTAT
    rw [det_mul, det_mul, hA, mul_one, h1] at h2
    rw [hbd, ← RingHom.map_det] at h2
    exact (hd (hginj (by rw [map_one]; exact h2.symm))).elim
  | rk1 u v =>
    obtain ⟨hne, hrk⟩ : bdMat L0 3 ≠ 1 ∧ bdMat L0 3 - 1 = vecMulVec (vecF 3 u) (vecF 3 v) := by
      simpa [validO] using ht
    exfalso
    have hM1 : bdMat L 3 - 1 =
        vecMulVec (fun i => g (vecF 3 u i)) (fun i => g (vecF 3 v i)) := by
      have : bdMat L 3 - 1 = g.mapMatrix (bdMat L0 3 - 1) := by rw [hbd, map_sub, map_one]
      rw [this, hrk]; exact mapMatrix_vecMulVec g _ _
    have hA1 : A - 1 = vecMulVec (Ti *ᵥ (fun i => g (vecF 3 u i)))
        ((fun i => g (vecF 3 v i)) ᵥ* T) := by
      have : A - 1 = Ti * (bdMat L 3 - 1) * T := by
        calc A - 1 = Ti * bdMat L 3 * T - Ti * T := by rw [← hAeq, hTiT]
          _ = Ti * (bdMat L 3 - 1) * T := by rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one]
      rw [this, hM1, Matrix.mul_vecMulVec, Matrix.vecMulVec_mul]
    rcases htr with h | h
    · apply hne
      apply hφinj
      have : bdMat L 3 = 1 := by rw [← hTAT, h, Matrix.mul_one, hTTi]
      rw [← hbd, this, map_one]
    · rw [hA1] at h
      have := Matrix.rank_vecMulVec_le (Ti *ᵥ (fun i => g (vecF 3 u i)))
        ((fun i => g (vecF 3 v i)) ᵥ* T)
      omega
  | good Ai ws =>
    have hv := ht
    simp only [validO, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hv
    obtain ⟨⟨h1, h2⟩, h3⟩ := hv
    have hc0' : T *ᵥ c0 ≠ 0 := by
      intro h; apply hc
      have : Ti *ᵥ (T *ᵥ c0) = c0 := by rw [Matrix.mulVec_mulVec, hTiT, Matrix.one_mulVec]
      rw [← this, h, Matrix.mulVec_zero]
    have hr0' : r0 ᵥ* Ti ≠ 0 := by
      intro h; apply hr
      have : (r0 ᵥ* Ti) ᵥ* T = r0 := by rw [Matrix.vecMul_vecMul, hTiT, Matrix.vecMul_one]
      rw [← this, h, Matrix.zero_vecMul]
    set c0' : Fin 3 → K := T *ᵥ c0 with hc0'def
    set r0' : Fin 3 → K := r0 ᵥ* Ti with hr0'def
    let c0F : Fin 3 → F3 := fun i => ginv (c0' i)
    let r0F : Fin 3 → F3 := fun i => ginv (r0' i)
    have hc0F : (fun i => g (c0F i)) = c0' := funext fun i => hg1 _
    have hr0F : (fun i => g (r0F i)) = r0' := funext fun i => hg1 _
    have hc0Fne : c0F ≠ 0 := by
      intro h; apply hc0'
      rw [← hc0F, h]; funext i; simp
    have hr0Fne : r0F ≠ 0 := by
      intro h; apply hr0'
      rw [← hr0F, h]; funext i; simp
    have hcov := h3
    simp only [coverOK, List.all_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hcov
    obtain ⟨w, hw, hcond⟩ : ∃ w ∈ ws, condW w c0F r0F = true := by
      rcases hcov c0F (mem_vecs3 _) r0F (mem_vecs3 _) with (h | h) | h
      · exact absurd h hc0Fne
      · exact absurd h hr0Fne
      · exact List.any_eq_true.1 h
    simp only [condW, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hcond
    have hw' := h2 w hw
    simp only [witOK, decide_eq_true_eq] at hw'
    obtain ⟨hBBi, hfB, hfE, hK1, hK2, hphiB, hk1, hk2⟩ := hw'
    obtain ⟨hcondc, hcondr⟩ := hcond
    have hmem3 : ∀ x : F3, x ∈ ([0, 1, 2] : List F3) := by decide
    have hdot : ∀ (a b : Fin 3 → F3), (fun i => g (a i)) ⬝ᵥ (fun i => g (b i)) = g (a ⬝ᵥ b) :=
      fun a b => by simp [dotProduct, map_sum, map_mul]
    have hAA : bdMat L 3 * g.mapMatrix (matF 3 Ai) = 1 := by
      rw [hbd, ← map_mul, h1, map_one]
    have hBB : g.mapMatrix (matF 3 w.B) * g.mapMatrix (matF 3 w.Bi) = 1 := by
      rw [← map_mul, hBBi, map_one]
    have hB0 : aeval (g.mapMatrix (matF 3 w.B)) ((X ^ 2 + X - 1) * (X + 1) : K[X]) = 0 := by
      rw [← polyL_f, aeval_polyL, ← map_evalM g, hfB, map_zero]
    have hE0 : aeval (g.mapMatrix (matF 3 Ai) * g.mapMatrix (matF 3 w.B))
        ((X ^ 2 + X - 1) * (X + 1) : K[X]) = 0 := by
      rw [← map_mul, ← polyL_f, aeval_polyL, ← map_evalM g, hfE, map_zero]
    have hk1' : krylovMat (g.mapMatrix (matF 3 w.B)) (fun i => g (vecF 3 w.v i)) *
        g.mapMatrix (matF 3 w.K1) = 1 := by
      rw [mapMatrix_krylov, ← map_mul, hK1, map_one]
    have hk2' : krylovMat (g.mapMatrix (matF 3 Ai) * g.mapMatrix (matF 3 w.B))
        (fun i => g (vecF 3 w.w i)) * g.mapMatrix (matF 3 w.K2) = 1 := by
      rw [← map_mul, mapMatrix_krylov, ← map_mul, hK2, map_one]
    have hφB : aeval (g.mapMatrix (matF 3 w.B)) (X ^ 2 + X - 1 : K[X]) =
        vecMulVec (fun i => g (vecF 3 w.u i)) (fun i => g (vecF 3 w.s i)) := by
      rw [← polyL_phi, aeval_polyL, ← map_evalM g, hphiB, mapMatrix_vecMulVec]
    have hker1 : aeval (g.mapMatrix (matF 3 Ai) * g.mapMatrix (matF 3 w.B)) (X ^ 2 + X - 1 : K[X]) *ᵥ
        (fun i => g (vecF 3 w.p1 i)) = 0 := by
      rw [← map_mul, ← polyL_phi, aeval_polyL, ← map_evalM g, mapMatrix_mulVec, hk1]
      funext i; simp
    have hker2 : aeval (g.mapMatrix (matF 3 Ai) * g.mapMatrix (matF 3 w.B)) (X ^ 2 + X - 1 : K[X]) *ᵥ
        (fun i => g (vecF 3 w.p2 i)) = 0 := by
      rw [← map_mul, ← polyL_phi, aeval_polyL, ← map_evalM g, mapMatrix_mulVec, hk2]
      funext i; simp
    have hcK : ∀ k : K, c0' ≠ k • (fun i => g (vecF 3 w.u i)) := by
      intro k hk
      apply hcondc (ginv k) (hmem3 _)
      funext i
      apply hginj
      have := congrFun hk i
      rw [← hc0F] at this
      simpa [hg1] using this
    have hrK : r0' ⬝ᵥ (fun i => g (vecF 3 w.p1 i)) ≠ 0 ∨ r0' ⬝ᵥ (fun i => g (vecF 3 w.p2 i)) ≠ 0 := by
      rw [← hr0F, hdot, hdot]
      rcases hcondr with h | h
      · left; intro h0; exact h (hginj (by rw [h0, map_zero]))
      · right; intro h0; exact h (hginj (by rw [h0, map_zero]))
    have key := phiFact_of_cert (φ := (X ^ 2 + X - 1 : K[X])) f_monic f_natDegree (bdMat L 3)
      (g.mapMatrix (matF 3 w.B)) (g.mapMatrix (matF 3 w.Bi)) (g.mapMatrix (matF 3 Ai)) hAA hBB
      hB0 hE0 (fun i => g (vecF 3 w.v i)) (fun i => g (vecF 3 w.w i))
      (g.mapMatrix (matF 3 w.K1)) (g.mapMatrix (matF 3 w.K2)) hk1' hk2' c0' r0'
      (fun i => g (vecF 3 w.u i)) (fun i => g (vecF 3 w.s i)) (fun i => g (vecF 3 w.p1 i))
      (fun i => g (vecF 3 w.p2 i)) hφB hker1 hker2 hcK hrK
    have key2 := PhiFact.conj Ti T hTiT hTTi key
    have e1 : Ti * bdMat L 3 * T = A := hAeq.symm
    have e2 : Ti *ᵥ c0' = c0 := by rw [hc0'def, Matrix.mulVec_mulVec, hTiT, Matrix.one_mulVec]
    have e3 : r0' ᵥ* T = r0 := by rw [hr0'def, Matrix.vecMul_vecMul, hTiT, Matrix.vecMul_one]
    rwa [e1, e2, e3] at key2

end CFSG.LeanEval.Ore.GLCore
