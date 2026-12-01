module

public import LeanEval.Ore.Lie.PSp.Four.Rep
public import LeanEval.Ore.Lie.PSp.Four.Q3Build
public import CFSG.ClassicalInvolution.Orders.Symplectic
public import LeanEval.Ore.Lie.PSp.Four.Q3Chunks.C0
public import LeanEval.Ore.Lie.PSp.Four.Q3Chunks.C1
public import LeanEval.Ore.Lie.PSp.Four.Q3Chunks.C2
public import LeanEval.Ore.Lie.PSp.Four.Q3Chunks.C3

set_option maxRecDepth 100000

/-!
# Ore for `PSp_4(3)` by a counting certificate

`g ↦ g ⊗ g` (`Rep.lean`) and the tables of `Q3Tab` exhibit `25920 = |PSp_4(3)|` commutators of
words in two generators with pairwise distinct images of a base vector (`ore_of_matcert`).
-/

public section

namespace CFSG.LeanEval.Ore.PSp4.Q3

open Matrix CFSG.Open CFSG.ClassicalInvolution.Models.SymplecticPairs CFSG.LeanEval.Ore.Sporadic
open CFSG.LieType.Universal.Symplectic.SpExtras (mat)

instance : Fact (Nat.Prime 3) := ⟨by norm_num⟩

/-- The generators `a, a⁻¹, b, b⁻¹` as `4 × 4` matrices (basis `inl 0, inl 1, inr 0, inr 1`). -/
@[expose] def gen4 : ℕ → Matrix (Fin 4) (Fin 4) (ZMod 3)
  | 0 => !![0, 0, 2, 0; 0, 1, 2, 0; 1, 0, 1, 2; 0, 0, 0, 1]
  | 1 => !![1, 0, 1, 1; 2, 1, 0, 0; 2, 0, 0, 0; 0, 0, 0, 1]
  | 2 => !![0, 0, 1, 1; 0, 0, 0, 2; 2, 0, 2, 1; 2, 1, 1, 2]
  | _ => !![2, 1, 2, 0; 1, 2, 2, 1; 1, 1, 0, 0; 0, 2, 0, 0]

@[expose] def genM (k : ℕ) : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) (ZMod 3) :=
  reindex finSumFinEquiv.symm finSumFinEquiv.symm (gen4 k)

theorem genM_symp (k : ℕ) : (genM k)ᵀ * gram (ZMod 3) 2 * genM k = gram (ZMod 3) 2 := by
  rcases Nat.lt_or_ge k 3 with h | h
  · interval_cases k <;> decide +kernel
  · have : genM k = genM 3 := by simp only [genM, gen4]; split <;> first | omega | rfl
    rw [this]; decide +kernel

@[expose] noncomputable def lt (k : ℕ) : StatedProj (StatedSp 2 (ZMod 3)) :=
  QuotientGroup.mk (ofSymplecticMat (genM k) (genM_symp k))

theorem lt_inv : ∀ k < 4, lt (k ^^^ 1) = (lt k)⁻¹ := by
  intro k hk
  refine eq_inv_of_mul_eq_one_left ?_
  rw [lt, lt, ← QuotientGroup.mk_mul]
  convert (QuotientGroup.mk_one _ : (QuotientGroup.mk (1 : StatedSp 2 (ZMod 3)) :
    StatedProj (StatedSp 2 (ZMod 3))) = 1) using 2
  refine Subtype.ext (Units.ext ?_)
  show genM (k ^^^ 1) * genM k = 1
  interval_cases k <;> decide +kernel

theorem ρ_lt (k : ℕ) : ρ (ZMod 3) (lt k) = kron16 (gen4 k) := by
  rw [lt, ρ_mk, mat_ofSymplecticMat]
  simp [genM, m4]

-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0 in
theorem letM_ok : ∀ k < 4, Q3Tab.letM.getD k 0 = cM 256 (ρ (ZMod 3) (lt k)) := by
  intro k hk
  rw [ρ_lt]
  interval_cases k <;> decide +kernel

@[expose] def v0 : Fin 16 → ZMod 3 := fun i => (([0, 1, 2, 2, 0, 1, 1, 0, 0, 0, 2, 0, 1, 0, 1, 0] : List ℕ).getD i 0 : ℕ)

-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0 in
theorem idc_ok : Q3Tab.idc = cM 256 (1 : Matrix (Fin 16) (Fin 16) (ZMod 3)) := by
  decide +kernel

-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0 in
theorem v0_ok : Q3Tab.v0c = cV 256 v0 := by
  decide +kernel

-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0 in
theorem par_ok : ∀ k < Q3Tab.s, 0 < k → Q3Tab.par.getD k 0 < k := by
  decide +kernel

-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0 in
theorem lab_ok : ∀ k < Q3Tab.s, Q3Tab.lab.getD k 0 < 4 := by
  decide +kernel

theorem card_le : Nat.card (StatedProj (StatedSp 2 (ZMod 3))) ≤ 25920 := by
  rw [CFSG.ClassicalInvolution.card_statedProj_statedSp_eq_ordBC (p := 3) (f := 1)
    (by norm_num) (by norm_num) (by simp) (by norm_num)]
  decide

open Q3Tab in
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0 in
theorem ore : commutatorSet (StatedProj (StatedSp 2 (ZMod 3))) = Set.univ := by
  haveI : Finite (StatedProj (StatedSp 2 (ZMod 3))) := Nat.finite_of_card_ne_zero (by
    rw [CFSG.ClassicalInvolution.card_statedProj_statedSp_eq_ordBC (p := 3) (f := 1)
      (by norm_num) (by norm_num) (by simp) (by norm_num)]
    decide)
  refine ore_of_matcert (ρ (ZMod 3)) (D := 256) (by decide) (by decide) lt lt_inv
    letM par lab letM_ok s par_ok lab_ok v0 (S := S) (T := T) (W := W) ?_
    25920 card_le [(6500, X0, lo1), (6500, X1, lo2), (6500, X2, lo3), (6420, X3, lo4)] ?_ (by decide +kernel)
  · rw [← idc_ok, ← v0_ok]
    exact build_ok
  · exact ⟨chunk0, by decide +kernel, chunk1, by decide +kernel, chunk2, by decide +kernel, chunk3, by decide +kernel, trivial⟩

end CFSG.LeanEval.Ore.PSp4.Q3
