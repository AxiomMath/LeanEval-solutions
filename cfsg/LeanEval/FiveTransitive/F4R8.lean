module

public import LeanEval.FiveTransitive.F4R7

public section

namespace CFSG.Applications.LeanEval.FiveTransitive.F4Ree

open CFSG.Blueprint CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley CFSG.LieType.Chevalley.RootOps
open CFSG.LieType.Ree CFSG.LieType.Ree.ReeTag CFSG.LieType.Ree.LargeReeCover

variable {K : Type} [Field K] [CharP K 2] {a : ℕ}

theorem Ab_eq (s : K) : Ab (a := a) s = twoCoordG (a := a) 0 s := by
  rw [twoCoordG_eq, id_twoRoot_0_0, id_twoRoot_0_1]; rfl

theorem Bb_eq (s : K) : Bb (a := a) s = twoCoordG (a := a) 1 s := by
  rw [twoCoordG_eq, id_twoRoot_1_0, id_twoRoot_1_1]; rfl

theorem Cb_eq (s : K) : Cb (a := a) s = twoCoordG (a := a) 2 s := by
  rw [twoCoordG_eq, id_twoRoot_2_0, id_twoRoot_2_1]; rfl

theorem Db_eq (s : K) : Db (a := a) s = twoCoordG (a := a) 3 s := by
  rw [twoCoordG_eq, id_twoRoot_3_0, id_twoRoot_3_1]; rfl

theorem E1d_eq (s : K) : E1d (a := a) s = fourCoordG (a := a) 1 0 s := by
  rw [fourCoordG_eq, id_fourRoot_1_0, id_fourRoot_1_1, id_fourRoot_1_2, id_fourRoot_1_3]
  have h0 : (0 : K) ^ (2 * 2 ^ a) = 0 := zero_pow (by positivity)
  change _ = Xr 26 (0 : K) * Xr 34 ((0 : K) ^ (2 * 2 ^ a)) * Xr 36 s *
    Xr 39 (s ^ (2 * 2 ^ a) + (0 : K) ^ 2 * (0 : K) ^ (2 * 2 ^ a))
  rw [h0, Xr_zero, Xr_zero, one_mul, one_mul]
  simp [E1d, sg]

theorem E2d_eq (s : K) : E2d (a := a) s = fourCoordG (a := a) 2 0 s := by
  rw [fourCoordG_eq, id_fourRoot_2_0, id_fourRoot_2_1, id_fourRoot_2_2, id_fourRoot_2_3]
  have h0 : (0 : K) ^ (2 * 2 ^ a) = 0 := zero_pow (by positivity)
  change _ = Xr 29 (0 : K) * Xr 37 ((0 : K) ^ (2 * 2 ^ a)) * Xr 43 s *
    Xr 46 (s ^ (2 * 2 ^ a) + (0 : K) ^ 2 * (0 : K) ^ (2 * 2 ^ a))
  rw [h0, Xr_zero, Xr_zero, one_mul, one_mul]
  simp [E2d, sg]

theorem Zr_eq (s : K) : Zr (a := a) s = fourCoordG (a := a) 3 0 s := by
  rw [fourCoordG_eq, id_fourRoot_3_0, id_fourRoot_3_1, id_fourRoot_3_2, id_fourRoot_3_3]
  have h0 : (0 : K) ^ (2 * 2 ^ a) = 0 := zero_pow (by positivity)
  change _ = Xr 35 (0 : K) * Xr 32 ((0 : K) ^ (2 * 2 ^ a)) * Xr 44 s *
    Xr 47 (s ^ (2 * 2 ^ a) + (0 : K) ^ 2 * (0 : K) ^ (2 * 2 ^ a))
  rw [h0, Xr_zero, Xr_zero, one_mul, one_mul]
  simp [Zr, sg]

theorem E1c_eq (s : K) : E1c (a := a) s = fourCoordG (a := a) 1 s 0 := by
  rw [fourCoordG_eq, id_fourRoot_1_0, id_fourRoot_1_1, id_fourRoot_1_2, id_fourRoot_1_3]
  have h0 : (0 : K) ^ (2 * 2 ^ a) = 0 := zero_pow (by positivity)
  change _ = Xr 26 s * Xr 34 (s ^ (2 * 2 ^ a)) * Xr 36 (0 : K) *
    Xr 39 ((0 : K) ^ (2 * 2 ^ a) + s ^ 2 * s ^ (2 * 2 ^ a))
  rw [h0, Xr_zero, mul_one]
  simp [E1c, sg]

theorem E2c_eq (s : K) : E2c (a := a) s = fourCoordG (a := a) 2 s 0 := by
  rw [fourCoordG_eq, id_fourRoot_2_0, id_fourRoot_2_1, id_fourRoot_2_2, id_fourRoot_2_3]
  have h0 : (0 : K) ^ (2 * 2 ^ a) = 0 := zero_pow (by positivity)
  change _ = Xr 29 s * Xr 37 (s ^ (2 * 2 ^ a)) * Xr 43 (0 : K) *
    Xr 46 ((0 : K) ^ (2 * 2 ^ a) + s ^ 2 * s ^ (2 * 2 ^ a))
  rw [h0, Xr_zero, mul_one]
  simp [E2c, sg]

end CFSG.Applications.LeanEval.FiveTransitive.F4Ree
