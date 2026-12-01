module

public import LeanEval.Ore.Lie.PSp.Four.Rep
public import CFSG.ClassicalInvolution.Orders.Symplectic
public import LeanEval.Ore.Lie.PSp.Four.Chunks
public import LeanEval.Ore.Lie.PSp.Four.Q5Bounds
public import LeanEval.Ore.Sporadic.ParLab
public import LeanEval.Ore.Lie.PSp.Four.Q5Rng.G0
public import LeanEval.Ore.Lie.PSp.Four.Q5Rng.G1
public import LeanEval.Ore.Lie.PSp.Four.Q5Rng.G2
public import LeanEval.Ore.Lie.PSp.Four.Q5Chunks.G0
public import LeanEval.Ore.Lie.PSp.Four.Q5Chunks.G1
public import LeanEval.Ore.Lie.PSp.Four.Q5Chunks.G2
public import LeanEval.Ore.Lie.PSp.Four.Q5Chunks.G3
public import LeanEval.Ore.Lie.PSp.Four.Q5Chunks.G4
public import LeanEval.Ore.Lie.PSp.Four.Q5Chunks.G5
public import LeanEval.Ore.Lie.PSp.Four.Q5Chunks.G6
public import LeanEval.Ore.Lie.PSp.Four.Q5Chunks.G7
public import LeanEval.Ore.Lie.PSp.Four.Q5Chunks.G8
public import LeanEval.Ore.Lie.PSp.Four.Q5Chunks.G9
public import LeanEval.Ore.Lie.PSp.Four.Q5Chunks.G10
public import LeanEval.Ore.Lie.PSp.Four.Q5Chunks.G11

set_option maxRecDepth 100000
set_option exponentiation.threshold 100000

/-!
# Ore for `PSp_4(5)` by a counting certificate

`g ↦ g ⊗ g` (`Rep.lean`) and the tables of `Q5Tab` (checked row by row in `Q5Rng`) exhibit
`4680000 = |PSp_4(5)|` commutators of tree words with pairwise distinct images of a base vector
(`ore_of_tables`, `Sporadic/MatCert2.lean`).
-/

public section

namespace CFSG.LeanEval.Ore.PSp4.Q5

open Matrix CFSG.Open CFSG.ClassicalInvolution.Models.SymplecticPairs CFSG.LeanEval.Ore.Sporadic
open CFSG.LieType.Universal.Symplectic.SpExtras (mat)

instance : Fact (Nat.Prime 5) := ⟨by norm_num⟩

/-- The generators `a, a⁻¹, b, b⁻¹` as `4 × 4` matrices (basis `inl 0, inl 1, inr 0, inr 1`). -/
@[expose] def gen4 : ℕ → Matrix (Fin 4) (Fin 4) (ZMod 5)
  | 0 => !![1, 0, 3, 0; 3, 2, 4, 2; 0, 3, 1, 4; 2, 2, 1, 0]
  | 1 => !![1, 1, 2, 1; 4, 0, 0, 3; 0, 3, 1, 3; 2, 3, 0, 2]
  | 2 => !![3, 1, 0, 1; 0, 2, 1, 4; 0, 3, 1, 1; 2, 0, 2, 4]
  | _ => !![1, 2, 0, 4; 1, 4, 4, 1; 0, 3, 3, 0; 2, 0, 1, 2]

@[expose] def genM (k : ℕ) : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) (ZMod 5) :=
  reindex finSumFinEquiv.symm finSumFinEquiv.symm (gen4 k)

theorem genM_symp (k : ℕ) : (genM k)ᵀ * gram (ZMod 5) 2 * genM k = gram (ZMod 5) 2 := by
  rcases Nat.lt_or_ge k 3 with h | h
  · interval_cases k <;> decide +kernel
  · have : genM k = genM 3 := by simp only [genM, gen4]; split <;> first | omega | rfl
    rw [this]; decide +kernel

@[expose] noncomputable def lt (k : ℕ) : StatedProj (StatedSp 2 (ZMod 5)) :=
  QuotientGroup.mk (ofSymplecticMat (genM k) (genM_symp k))

theorem lt_inv : ∀ k < 4, lt (k ^^^ 1) = (lt k)⁻¹ := by
  intro k hk
  refine eq_inv_of_mul_eq_one_left ?_
  rw [lt, lt, ← QuotientGroup.mk_mul]
  convert (QuotientGroup.mk_one _ : (QuotientGroup.mk (1 : StatedSp 2 (ZMod 5)) :
    StatedProj (StatedSp 2 (ZMod 5))) = 1) using 2
  refine Subtype.ext (Units.ext ?_)
  show genM (k ^^^ 1) * genM k = 1
  interval_cases k <;> decide +kernel

theorem ρ_lt (k : ℕ) : ρ (ZMod 5) (lt k) = kron16 (gen4 k) := by
  rw [lt, ρ_mk, mat_ofSymplecticMat]
  simp [genM, m4]

-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0 in
theorem letM_ok : ∀ k < 4, Q5Tab.letM.getD k 0 = cM 512 (ρ (ZMod 5) (lt k)) := by
  intro k hk
  rw [ρ_lt]
  interval_cases k <;> decide +kernel

@[expose] def v0 : Fin 16 → ZMod 5 := fun i => (([2, 3, 0, 0, 2, 4, 4, 3, 2, 1, 1, 1, 2, 1, 3, 0] : List ℕ).getD i 0 : ℕ)

-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0 in
theorem idc_ok : Q5Tab.idc = cM 512 (1 : Matrix (Fin 16) (Fin 16) (ZMod 5)) := by
  decide +kernel

-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0 in
theorem v0_ok : Q5Tab.v0c = cV 512 v0 := by
  decide +kernel

-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0 in
theorem par_ok : ∀ k < 8100, 0 < k → Q5Tab.par.getD k 0 < k := by
  have hl : Q5Tab.par.length = 8100 := by decide +kernel
  have hb : parAux Q5Tab.par 0 = true := by decide +kernel
  intro k hk hk0
  have := parAux_spec _ 0 hb k (by omega) (by omega)
  simpa using this

-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0 in
theorem lab_ok : ∀ k < 8100, Q5Tab.lab.getD k 0 < 4 := by
  have hl : Q5Tab.lab.length = 8100 := by decide +kernel
  have hb : Q5Tab.lab.all (fun x => decide (x < 4)) = true := by decide +kernel
  intro k hk
  exact labAll_spec _ hb k (by omega)

theorem hB : ((512 ^ 16) ^ 16) ^ 8100 = Q5Tab.B ^ 27 :=
  table_pow_eq rfl (by norm_num)

-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0 in
theorem bounds_ok : Q5Tab.S < ((512 ^ 16) ^ 16) ^ 8100 ∧ Q5Tab.T < ((512 ^ 16) ^ 16) ^ 8100 ∧
    Q5Tab.W < (512 ^ 16) ^ 8100 := by
  rw [hB]
  exact ⟨Q5Tab.S_lt, Q5Tab.T_lt, by decide +kernel⟩

open Q5Tab in
theorem tab_all : ∀ i < 8100, tabC 512 5 16 9 letM par lab idc v0c S T W i = true := by
  have h := rangeOK_append (rangeOK_append (rgrp0) rgrp1) rgrp2
  intro i hi
  exact h i (Nat.zero_le _) hi

theorem card_le : Nat.card (StatedProj (StatedSp 2 (ZMod 5))) ≤ 4680000 := by
  rw [CFSG.ClassicalInvolution.card_statedProj_statedSp_eq_ordBC (p := 5) (f := 1)
    (by norm_num) (by norm_num) (by simp) (by norm_num)]
  decide

open Q5Tab in
theorem chunks_ok : ChunksValid (itemsA2 D p d w s S T W) (grp0 ++ (grp1 ++ (grp2 ++ (grp3 ++ (grp4 ++ (grp5 ++ (grp6 ++ (grp7 ++ (grp8 ++ (grp9 ++ (grp10 ++ (grp11)))))))))))) 0 :=
  chunksValid_append (grp0_ok) (by rw [grp0_last]; exact chunksValid_append (grp1_ok) (by rw [grp1_last]; exact chunksValid_append (grp2_ok) (by rw [grp2_last]; exact chunksValid_append (grp3_ok) (by rw [grp3_last]; exact chunksValid_append (grp4_ok) (by rw [grp4_last]; exact chunksValid_append (grp5_ok) (by rw [grp5_last]; exact chunksValid_append (grp6_ok) (by rw [grp6_last]; exact chunksValid_append (grp7_ok) (by rw [grp7_last]; exact chunksValid_append (grp8_ok) (by rw [grp8_last]; exact chunksValid_append (grp9_ok) (by rw [grp9_last]; exact chunksValid_append (grp10_ok) (by rw [grp10_last]; exact grp11_ok)))))))))))

open Q5Tab in
theorem chunks_sum : ((grp0 ++ (grp1 ++ (grp2 ++ (grp3 ++ (grp4 ++ (grp5 ++ (grp6 ++ (grp7 ++ (grp8 ++ (grp9 ++ (grp10 ++ (grp11)))))))))))).map (·.1)).sum = 4680000 := by
  simp only [List.map_append, List.sum_append, grp0_sum, grp1_sum, grp2_sum, grp3_sum, grp4_sum, grp5_sum, grp6_sum, grp7_sum, grp8_sum, grp9_sum, grp10_sum, grp11_sum]

open Q5Tab in
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0 in
theorem ore : commutatorSet (StatedProj (StatedSp 2 (ZMod 5))) = Set.univ := by
  haveI : Finite (StatedProj (StatedSp 2 (ZMod 5))) := Nat.finite_of_card_ne_zero (by
    rw [CFSG.ClassicalInvolution.card_statedProj_statedSp_eq_ordBC (p := 5) (f := 1)
      (by norm_num) (by norm_num) (by simp) (by norm_num)]
    decide)
  exact ore_of_tables (ρ (ZMod 5)) (D := 512) (w := 9) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) lt lt_inv
    letM par lab letM_ok 8100 par_ok lab_ok v0 idc_ok v0_ok tab_all bounds_ok.1 bounds_ok.2.1
    bounds_ok.2.2 4680000 card_le _ chunks_ok chunks_sum

end CFSG.LeanEval.Ore.PSp4.Q5
