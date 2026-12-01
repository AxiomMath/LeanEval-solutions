module

public import LeanEval.Ore.Lie.ExcResidue.MatCover.Cover6GF4.Final
public import LeanEval.Ore.Lie.ExcResidue.MatCover.CoverC4
public import LeanEval.Ore.Lie.ExcResidue.MatCover.IrrOK6

/-!
# Same-class cover of `SL_6(4)` by the source element `S` (E6(4))

`S` is the companion matrix of `X^6 + ω² X^3 + 1` (column convention), as base-4 row numerals.
-/

public section
noncomputable section

namespace CFSG.LeanEval.Ore.ExcResidue

open Cover6GF4

lemma S6_eq : bitMat4 6 Cover6GF4.S = Matrix.of (fun (i j : Fin 6) =>
    (if (i : ℕ) = j + 1 then (1 : GF4) else 0) + (if (j : ℕ) + 1 = 6 then
      (fun k : ℕ => if k = 0 then (1 : GF4) else if k = 3 then GF4.v else 0) i else 0)) := by
  unfold Cover6GF4.S
  decide +kernel

lemma S6_det : (bitMat4 6 Cover6GF4.S).det = 1 := by
  rw [S6_eq]
  exact (det_comp_gen 6 (by norm_num) (fun k : ℕ => if k = 0 then (1 : GF4) else if k = 3 then GF4.v else 0)).trans (by simp)

/-- Centralizing elements of `S` of determinant `ω` and `ω²`. -/
@[expose] def cW : List ℕ := [2635, 2350, 1211, 1833, 3236, 658]
@[expose] def cWi : List ℕ := [1288, 1057, 132, 3348, 1104, 322]
@[expose] def cV : List ℕ := [1640, 2464, 1667, 2009, 3942, 3482]
@[expose] def cVi : List ℕ := [952, 3810, 2954, 3150, 315, 1262]

set_option maxRecDepth 1000000 in
lemma cW_mul : bitMat4 6 cW * bitMat4 6 cWi = 1 := by decide +kernel
set_option maxRecDepth 1000000 in
lemma cW_mul' : bitMat4 6 cWi * bitMat4 6 cW = 1 := by decide +kernel
set_option maxRecDepth 1000000 in
lemma cW_comm : bitMat4 6 cW * bitMat4 6 Cover6GF4.S = bitMat4 6 Cover6GF4.S * bitMat4 6 cW := by
  decide +kernel
set_option maxRecDepth 1000000 in
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0 in
lemma cW_det : (bitMat4 6 cW).det = GF4.w := by decide +kernel
set_option maxRecDepth 1000000 in
lemma cV_mul : bitMat4 6 cV * bitMat4 6 cVi = 1 := by decide +kernel
set_option maxRecDepth 1000000 in
lemma cV_mul' : bitMat4 6 cVi * bitMat4 6 cV = 1 := by decide +kernel
set_option maxRecDepth 1000000 in
lemma cV_comm : bitMat4 6 cV * bitMat4 6 Cover6GF4.S = bitMat4 6 Cover6GF4.S * bitMat4 6 cV := by
  decide +kernel
set_option maxRecDepth 1000000 in
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0 in
lemma cV_det : (bitMat4 6 cV).det = GF4.v := by decide +kernel

lemma S6_cent (d : GF4) (hd : d ≠ 0) : ∃ c Ci : Matrix (Fin 6) (Fin 6) GF4, c * Ci = 1 ∧ Ci * c = 1 ∧
    c * bitMat4 6 Cover6GF4.S = bitMat4 6 Cover6GF4.S * c ∧ c.det = d := by
  cases d with
  | z => exact absurd rfl hd
  | o => exact ⟨1, 1, by simp, by simp, by simp, by simp⟩
  | w => exact ⟨_, _, cW_mul, cW_mul', cW_comm, cW_det⟩
  | v => exact ⟨_, _, cV_mul, cV_mul', cV_comm, cV_det⟩

/-- The cover of `SL_6(4)` by the class of `S`, `ε = +1`. -/
theorem e6_cover_core (A : Matrix.SpecialLinearGroup (Fin 6) GF4) :
    ∃ P Q : Matrix.SpecialLinearGroup (Fin 6) GF4,
      A = P * ⟨bitMat4 6 Cover6GF4.S, S6_det⟩ * P⁻¹ *
        (Q * ⟨bitMat4 6 Cover6GF4.S, S6_det⟩ * Q⁻¹) :=
  cover_generic4 (by norm_num) irrOK6 Cover6GF4.S S6_det S6_cent Cover6GF4.sound A

end CFSG.LeanEval.Ore.ExcResidue
