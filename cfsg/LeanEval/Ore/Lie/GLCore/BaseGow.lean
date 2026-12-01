module

public import LeanEval.Ore.Lie.GLCore.BaseTable

/-!
# GLCore: Gow-type base case from a table

`gow_of_table`: for a prime field `K = 𝔽_p`, a monic polynomial `φ` given by coefficients in `ZMod p`, and a kernel-checked table (`globOk`, `tableOk`) of configurations, an explicit property of matrices `A` of determinant one holds.  Helper lemmas: `kry_map` (Krylov matrices commute with ring maps), `isUnit_det_of_inv`.
-/

public section

namespace CFSG.LeanEval.Ore.GLCore

open Matrix Polynomial

theorem kry_map {R S : Type*} [CommRing R] [CommRing S] (F : R →+* S) {e : ℕ}
    (B : Matrix (Fin e) (Fin e) R) (v : Fin e → R) :
    kry (B.map F) (fun i => F (v i)) = (kry B v).map F := by
  ext i j
  have h1 : (B.map F) ^ (j : ℕ) = (B ^ (j : ℕ)).map F := (map_pow F.mapMatrix B j).symm
  simp only [kry, Matrix.of_apply, Matrix.map_apply, h1]
  exact (RingHom.map_mulVec F (B ^ (j : ℕ)) v i).symm

theorem isUnit_det_of_inv {R : Type*} [CommRing R] {e : ℕ} {P Pi : Matrix (Fin e) (Fin e) R}
    (h1 : P * Pi = 1) : IsUnit P.det :=
  isUnit_iff_exists_inv.2 ⟨Pi.det, by rw [← det_mul, h1, det_one]⟩

theorem gow_of_table {K : Type*} [Field K] {p e : ℕ} (hp : p.Prime) (hK : Nat.card K = p)
    (cs : List (ZMod p)) (φ : K[X]) (hm : φ.Monic) (hd : φ.natDegree = e)
    (hφ : ∀ F : ZMod p →+* K, φ = listPoly (cs.map F))
    (elems : List (ZMod p)) (hel : ∀ x, x ∈ elems) (ents : List Ent)
    (hglob : globOk p e cs = true)
    (htab : tableOk p e cs (allLists elems e e) ents = true)
    (A : Matrix (Fin e) (Fin e) K) (hA : A.det = 1)
    (hneg : A ≠ -1 ∨ ents.all (fun t => !t.isNeg) = true)
    (htr : A = 1 ∨ 2 ≤ (A - 1).rank) : CycFact φ A := by
  haveI : Finite K := Nat.finite_of_card_ne_zero (by rw [hK]; exact hp.ne_zero)
  haveI : Fintype K := Fintype.ofFinite K
  have hc : Fintype.card K = p := by rw [← Nat.card_eq_fintype_card]; exact hK
  let e0 : ZMod p ≃+* K := ZMod.ringEquivOfPrime K hp hc
  let F : ZMod p →+* K := (e0 : ZMod p →+* K)
  have hFinj : Function.Injective F := e0.injective
  obtain ⟨L, hsum, hne, P, Pi, h1, h2, hPAP⟩ := exists_compM_conj A
  set L' : List (List (ZMod p)) := L.map (List.map e0.symm) with hL'
  have hLL : L'.map (List.map F) = L := by
    have hFs : ∀ x, F (e0.symm x) = x := fun x => e0.apply_symm_apply x
    simp [hL', List.map_map, Function.comp_def, hFs]
  have hmem : L' ∈ allLists elems e e := by
    refine mem_allLists hel e e L' ?_ ?_ le_rfl
    · simpa [hL', List.map_map, Function.comp_def] using hsum
    · intro c hc
      obtain ⟨c0, hc0, rfl⟩ := List.mem_map.1 hc
      have := hne c0 hc0
      simpa using this
  obtain ⟨t, htm, ht⟩ := tableOk_spec p e cs _ _ htab L' hmem
  set Mp := matOf p e L' with hMp
  have hMK : P * A * Pi = Mp.map F := by
    rw [hPAP]
    ext i j
    have := compM_map F L' i j
    rw [hLL] at this
    simpa [hMp, matOf] using this
  have hAeq : A = Pi * (Mp.map F) * P := by
    rw [← hMK]
    calc A = (Pi * P) * A * (Pi * P) := by rw [h2, Matrix.one_mul, Matrix.mul_one]
      _ = _ := by simp only [Matrix.mul_assoc]
  have hdetM : (Mp.map F).det = 1 := by
    rw [← hMK, det_mul, det_mul, hA, mul_one, ← det_mul, h1, det_one]
  have hPu : IsUnit P.det := isUnit_det_of_inv h1
  have hPiu : IsUnit Pi.det := isUnit_det_of_inv h2
  have hrk : (Mp.map F - 1).rank = (A - 1).rank := by
    have : Mp.map F - 1 = P * (A - 1) * Pi := by
      rw [← hMK, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, h1]
    rw [this, Matrix.rank_mul_eq_left_of_isUnit_det _ _ hPiu,
      Matrix.rank_mul_eq_right_of_isUnit_det _ _ hPu]
  cases t with
  | cyc B C KB KC =>
    simp only [entOk, decide_eq_true_eq] at ht
    obtain ⟨hAC, hB, hC, hKB, hKC, hCu⟩ := ht
    simp only [globOk, decide_eq_true_eq] at hglob
    obtain ⟨hg1, hg2⟩ := hglob
    rw [ldet_eq] at hKB hKC hCu
    have hu : ∀ {x : ZMod p}, x ≠ 0 → IsUnit (F x) := fun hx =>
      isUnit_iff_ne_zero.2 (fun h => hx (hFinj (by rw [h, map_zero])))
    have key : CycFact φ (Mp.map F) := by
      refine cycFact_of_cert2 hm hd (Mp.map F) ((zmat p e B).map F) ((zmat p e C).map F)
        ((compMat p e cs).map F) ((zmat p e KB).map F) ((zmat p e KC).map F)
        (fun i => F (e0vec p e i)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
      · rw [hφ F, aeval_listPoly, evalMat_map, hg1]; simp
      · rw [kry_map, hg2]; simp
      · rw [← Matrix.map_mul, hAC]
      · rw [← Matrix.map_mul, ← Matrix.map_mul, hB]
      · rw [← Matrix.map_mul, ← Matrix.map_mul, hC]
      · rw [← RingHom.mapMatrix_apply, ← RingHom.map_det]; exact hu hKB
      · rw [← RingHom.mapMatrix_apply, ← RingHom.map_det]; exact hu hKC
      · rw [← RingHom.mapMatrix_apply, ← RingHom.map_det]; exact hu hCu
    have := CycFact.conj Pi P h2 h1 key
    rwa [← hAeq] at this
  | det =>
    simp only [entOk, decide_eq_true_eq] at ht
    rw [ldet_eq] at ht
    exfalso; apply ht
    apply hFinj
    rw [map_one, RingHom.map_det, RingHom.mapMatrix_apply, hdetM]
  | zrow i =>
    simp only [entOk, decide_eq_true_eq] at ht
    obtain ⟨hi, hz⟩ := ht
    have : (Mp.map F).det = 0 := by
      apply Matrix.det_eq_zero_of_row_eq_zero ⟨i, hi⟩
      intro j
      simp [Matrix.map_apply, hz j]
    rw [hdetM] at this
    exact absurd this one_ne_zero
  | neg =>
    simp only [entOk, decide_eq_true_eq] at ht
    have hn : (-1 : Matrix (Fin e) (Fin e) (ZMod p)).map F = -1 := by
      ext i j; by_cases hij : i = j <;> simp [Matrix.map_apply, Matrix.one_apply, hij]
    have hAn : A = -1 := by
      rw [hAeq, ht, hn, Matrix.mul_neg, Matrix.mul_one, Matrix.neg_mul, h2]
    rcases hneg with h | h
    · exact absurd hAn h
    · have := List.all_eq_true.1 h _ htm
      simp [Ent.isNeg] at this
  | rk1 u v =>
    simp only [entOk, decide_eq_true_eq] at ht
    exfalso
    obtain ⟨hne1, hu⟩ := ht
    have hle : (Mp.map F - 1).rank ≤ 1 := by
      have : Mp.map F - 1 = Matrix.vecMulVec (fun i => F (zvec p e u i)) (fun i => F (zvec p e v i)) := by
        have h := congrArg F.mapMatrix hu
        rw [map_sub, map_one] at h
        simp only [RingHom.mapMatrix_apply] at h
        rw [h]; ext i j; simp [Matrix.vecMulVec_apply]
      rw [this]; exact Matrix.rank_vecMulVec_le _ _
    rcases htr with h | h
    · apply hne1
      have hm1 : Mp.map F = 1 := by rw [← hMK, h, Matrix.mul_one, h1]
      ext i j; apply hFinj
      have := congrFun (congrFun hm1 i) j
      by_cases hij : i = j <;> simp [Matrix.one_apply, hij, Matrix.map_apply] at this ⊢ <;> exact this
    · omega
  | fail => simp [entOk] at ht

end CFSG.LeanEval.Ore.GLCore
