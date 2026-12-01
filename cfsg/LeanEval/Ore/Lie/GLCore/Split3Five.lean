module

public import LeanEval.Ore.Lie.GLCore.S3Aux
public import LeanEval.Ore.Lie.GLCore.S3ChunkB0
public import LeanEval.Ore.Lie.GLCore.S3ChunkB1
public import LeanEval.Ore.Lie.GLCore.S3ChunkB2
public import LeanEval.Ore.Lie.GLCore.S3ChunkB3
public import LeanEval.Ore.Lie.GLCore.S3ChunkB4
public import LeanEval.Ore.Lie.GLCore.S3ChunkB5
public import LeanEval.Ore.Lie.GLCore.S3ChunkB6
public import LeanEval.Ore.Lie.GLCore.S3ChunkB7
public import LeanEval.Ore.Lie.GLCore.S3ChunkB8
public import LeanEval.Ore.Lie.GLCore.S3ChunkB9
public import LeanEval.Ore.Lie.GLCore.S3ChunkB10
public import LeanEval.Ore.Lie.GLCore.S3ChunkB11
public import LeanEval.Ore.Lie.GLCore.S3ChunkB12
public import LeanEval.Ore.Lie.GLCore.S3ChunkB13
public import LeanEval.Ore.Lie.GLCore.S3ChunkB14
public import LeanEval.Ore.Lie.GLCore.S3ChunkB15

/-!
`split_three_five`: the `N = 5` case of `split_three`, by the rational canonical form lemma, the
kernel-checked table over `ZMod 3` (`chunk*_ok`), and transport along `ZMod 3 ≃+* K`.
-/

public section

namespace CFSG.LeanEval.Ore.GLCore

open Matrix

theorem table5_all (L : List (List (ZMod 3))) (h : L ∈ cfgsF 5 5) : Chk5 L := by
  obtain ⟨i, hi, hL⟩ := mem_chunks L h
  interval_cases i
  · exact s3chunkB0_ok L hL
  · exact s3chunkB1_ok L hL
  · exact s3chunkB2_ok L hL
  · exact s3chunkB3_ok L hL
  · exact s3chunkB4_ok L hL
  · exact s3chunkB5_ok L hL
  · exact s3chunkB6_ok L hL
  · exact s3chunkB7_ok L hL
  · exact s3chunkB8_ok L hL
  · exact s3chunkB9_ok L hL
  · exact s3chunkB10_ok L hL
  · exact s3chunkB11_ok L hL
  · exact s3chunkB12_ok L hL
  · exact s3chunkB13_ok L hL
  · exact s3chunkB14_ok L hL
  · exact s3chunkB15_ok L hL

theorem split_three_five {K : Type*} [Field K] [Finite K] (hK : Nat.card K = 3)
    (A : Matrix (Fin (2 + 3)) (Fin (2 + 3)) K) (hdet : A.det = 1) (hA : Good3 A) (h1 : A ≠ 1)
    (c0 r0 : Fin (2 + 3) → K) (hc : c0 ≠ 0) (hr : r0 ≠ 0) : SplitData 2 A c0 r0 Good3 := by
  haveI : Fintype K := Fintype.ofFinite K
  have hK' : Fintype.card K = 3 := by rw [← Nat.card_eq_fintype_card]; exact hK
  obtain ⟨ha, hb⟩ : 2 ≤ (A - 1).rank ∧ 2 ≤ (A + 1).rank := by
    rcases hA with h | h
    · exact absurd h h1
    · exact h
  obtain ⟨L, hne, hsum, T, Ti, hT1, hT2, hTAT⟩ := CFSG.LeanEval.Ore.RCF.exists_conj_bdMat (n := 5) A
  let e : ZMod 3 ≃+* K := ZMod.ringEquivOfPrime K Nat.prime_three hK'
  set L' : List (List (ZMod 3)) := L.map (List.map e.symm) with hL'
  have hLL : L'.map (List.map e) = L := by
    simp [hL', List.map_map, Function.comp_def]
  set B' : Matrix (Fin 5) (Fin 5) (ZMod 3) := CFSG.LeanEval.Ore.RCF.bdMat L' 5 with hB'
  have hBK : B'.map e = T * A * Ti := by
    rw [hB', s3_bdMat_map, hLL, hTAT]
  have hmem : L' ∈ cfgsF 5 5 := by
    apply mem_cfgsF 5 5 L' _ _ le_rfl
    · intro c hcL
      obtain ⟨c0', hc0', rfl⟩ := List.mem_map.1 hcL
      intro h0
      apply hne c0' hc0'
      simpa using h0
    · simpa [hL', List.map_map, Function.comp_def] using hsum
  -- goodness of the block matrix over `ZMod 3`
  have hdetB : B'.det = 1 := by
    have h2 : (B'.map e).det = e B'.det := (RingHom.map_det e.toRingHom B').symm
    have h3 : (T * A * Ti).det = 1 := by
      rw [Matrix.det_mul, Matrix.det_mul, hdet, mul_one, ← Matrix.det_mul, hT1, Matrix.det_one]
    rw [hBK, h3] at h2
    exact e.injective (by rw [← h2, map_one])
  have hsubm : (B'.map e) - 1 = (B' - 1).map e := by
    ext p q; by_cases hpq : p = q <;> simp [Matrix.sub_apply, Matrix.one_apply, hpq]
  have hsubp : (B'.map e) + 1 = (B' + 1).map e := by
    ext p q; by_cases hpq : p = q <;> simp [Matrix.add_apply, Matrix.one_apply, hpq]
  have hrk1 : ((B' - 1).map e).rank = (A - 1).rank := by
    rw [← hsubm, hBK]
    have : T * A * Ti - 1 = T * (A - 1) * Ti := by
      rw [Matrix.mul_sub, Matrix.sub_mul, mul_one, hT1]
    rw [this]; exact rank_conj_eq T Ti _ hT1 hT2
  have hrk2 : ((B' + 1).map e).rank = (A + 1).rank := by
    rw [← hsubp, hBK]
    have : T * A * Ti + 1 = T * (A + 1) * Ti := by
      rw [Matrix.mul_add, Matrix.add_mul, mul_one, hT1]
    rw [this]; exact rank_conj_eq T Ti _ hT1 hT2
  have hgood : Good5 B' := by
    refine ⟨hdetB, ?_, ?_⟩
    · intro hmz
      have : ((B' - 1).map e).rank ≤ 1 := by
        apply rank_le_one_of_minors
        intro i k j l
        have := congrArg e (hmz i k j l)
        simpa using this
      omega
    · intro hmz
      have : ((B' + 1).map e).rank ≤ 1 := by
        apply rank_le_one_of_minors
        intro i k j l
        have := congrArg e (hmz i k j l)
        simpa using this
      omega
  obtain ⟨hv, hcov⟩ := table5_all L' hmem hgood
  have hTc : T *ᵥ c0 ≠ 0 := by
    intro h0
    apply hc
    have := congrArg (fun z => Ti *ᵥ z) h0
    simpa [Matrix.mulVec_mulVec, hT2] using this
  have hrT : r0 ᵥ* Ti ≠ 0 := by
    intro h0
    apply hr
    have := congrArg (fun z => z ᵥ* T) h0
    simpa [Matrix.vecMul_vecMul, hT2] using this
  have hc' : e.symm ∘ (T *ᵥ c0) ≠ 0 := by
    intro h0; apply hTc; funext i; exact e.symm.injective (by simpa using congrFun h0 i)
  have hr' : e.symm ∘ (r0 ᵥ* Ti) ≠ 0 := by
    intro h0; apply hrT; funext i; exact e.symm.injective (by simpa using congrFun h0 i)
  have hw := specTW_of_cover B' (certOf L') hv hcov _ _ hc' hr'
  have hw2 := specTW_map e B' _ _ hw
  have e2 : e ∘ (e.symm ∘ (T *ᵥ c0)) = T *ᵥ c0 := by funext i; simp
  have e3 : e ∘ (e.symm ∘ (r0 ᵥ* Ti)) = r0 ᵥ* Ti := by funext i; simp
  rw [hBK, e2, e3] at hw2
  have hS := specT_conj (A := A) (c0 := c0) (r0 := r0) T Ti hT1 hT2 (specTW_specT _ _ _ hw2)
  exact specT_splitData A c0 r0 hS

end CFSG.LeanEval.Ore.GLCore
