module

public import LeanEval.Ore.Sporadic.B.SlpB3S9.S9Chk

public section

namespace CFSG.LeanEval.Ore.SlpB3

open CFSG.KC.BM CFSG.Monster.B CFSG.Monster.B.Pinned CFSG.LeanEval.Ore.B3B

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

/-- the order-9 element acting as `⟨0,A9⟩` (as a word in the certificate generators) -/
@[expose] noncomputable def s9B : CFSG.Blueprint.NativeSporadic.B :=
  x0B ^ 2 * x4B ^ 2 * x5B * x7B ^ 2 * tB * m1B⁻¹ * m1B⁻¹ * m0B⁻¹ * m1B * m0B⁻¹ * m1B * m0B⁻¹ * m1B * m0B * m1B * m0B * m0B * m0B * m1B * m0B * m1B * m1B * m1B * m0B⁻¹ * m1B⁻¹ * m0B * m0B * m1B⁻¹ * m0B⁻¹ * m1B * m0B * m1B⁻¹ * m0B⁻¹ * m0B⁻¹ * m1B * m0B⁻¹ * m1B⁻¹ * m0B⁻¹ * m0B⁻¹ * m1B * m1B

theorem bMat_invS (s : CFSG.Blueprint.NativeSporadic.B) : bMat s⁻¹ = (bMat s)⁻¹ :=
  (Matrix.inv_eq_right_inv (by rw [← map_mul, mul_inv_cancel, map_one])).symm

theorem inv_m0 : (stripMat CFSG.KC.BM.SB3.M0)⁻¹ = stripMat CFSG.KC.BM.SB3.M0i := by
  exact Matrix.inv_eq_right_inv e_c_M0i
theorem inv_m1 : (stripMat CFSG.KC.BM.SB3.M1)⁻¹ = stripMat CFSG.KC.BM.SB3.M1i := by
  exact Matrix.inv_eq_right_inv e_c_M1i

theorem bMat_s9B : bMat s9B = stripMat CFSG.KC.BM.SB3.S9b35 := by
  simp only [s9B, map_mul, map_pow, bMat_invS, inv_m0, inv_m1, vX0, vX4, vX5, vX7, vT, vM0, vM1, sqX0, sqX4, sqX7,
    e_c_S9a0, e_c_S9a1, e_c_S9a2, e_c_S9a3, e_c_S9b0, e_c_S9b1, e_c_S9b2, e_c_S9b3, e_c_S9b4, e_c_S9b5, e_c_S9b6, e_c_S9b7, e_c_S9b8, e_c_S9b9, e_c_S9b10, e_c_S9b11, e_c_S9b12, e_c_S9b13, e_c_S9b14, e_c_S9b15, e_c_S9b16, e_c_S9b17, e_c_S9b18, e_c_S9b19, e_c_S9b20, e_c_S9b21, e_c_S9b22, e_c_S9b23, e_c_S9b24, e_c_S9b25, e_c_S9b26, e_c_S9b27, e_c_S9b28, e_c_S9b29, e_c_S9b30, e_c_S9b31, e_c_S9b32, e_c_S9b33, e_c_S9b34, e_c_S9b35]

theorem s9B_pow9 : s9B ^ 9 = 1 := by
  apply bMat_injective
  have h2 : stripMat CFSG.KC.BM.SB3.S9b35 ^ 2 = stripMat CFSG.KC.BM.SB3.S9p2 := by rw [sq]; exact e_c_S9p2
  have h4 : stripMat CFSG.KC.BM.SB3.S9p2 ^ 2 = stripMat CFSG.KC.BM.SB3.S9p4 := by rw [sq]; exact e_c_S9p4
  have h8 : stripMat CFSG.KC.BM.SB3.S9p4 ^ 2 = stripMat CFSG.KC.BM.SB3.S9p8 := by rw [sq]; exact e_c_S9p8
  rw [map_pow, map_one, bMat_s9B]
  calc stripMat CFSG.KC.BM.SB3.S9b35 ^ 9 = ((stripMat CFSG.KC.BM.SB3.S9b35 ^ 2) ^ 2) ^ 2 * stripMat CFSG.KC.BM.SB3.S9b35 := by
        rw [← pow_mul, ← pow_mul, ← pow_succ]
    _ = 1 := by rw [h2, h4, h8]; exact e_c_S9p9

end CFSG.LeanEval.Ore.SlpB3
