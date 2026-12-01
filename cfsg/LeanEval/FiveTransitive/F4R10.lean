module

public import LeanEval.FiveTransitive.F4R9

public section

namespace CFSG.Applications.LeanEval.FiveTransitive.F4Ree

open CFSG.Blueprint CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley CFSG.LieType.Chevalley.RootOps
open CFSG.LieType.Ree CFSG.LieType.Ree.ReeTag CFSG.LieType.Ree.LargeReeCover MulAction

variable {K : Type} [Field K] [CharP K 2] {a : ℕ} [Finite K]

theorem Gel_zero : Gel (a := a) (0 : K × K × K × K) 0 = 1 := by
  unfold Gel
  simp [E1d_zero, E2d_zero, Cb_zero, Db_zero, Zr_zero]

section Mem

variable (hK : Nat.card K = 2 ^ (2 * a + 1))
include hK

theorem Gel_mem (d : K × K × K × K) (u : K) : Gel (a := a) d u ∈ F4.reeGamma K a := by
  haveI : CharP K F4.prime := ‹CharP K 2›
  have h1 : E1d (a := a) d.1 ∈ F4.reeGamma K a := by
    rw [E1d_eq]; exact fourCoordG_mem_reeGamma hK 1 0 _
  have h2 : E2d (a := a) d.2.1 ∈ F4.reeGamma K a := by
    rw [E2d_eq]; exact fourCoordG_mem_reeGamma hK 2 0 _
  have h3 : Cb (a := a) d.2.2.1 ∈ F4.reeGamma K a := by
    rw [Cb_eq]; exact twoCoordG_mem_reeGamma hK 2 _
  have h4 : Db (a := a) d.2.2.2 ∈ F4.reeGamma K a := by
    rw [Db_eq]; exact twoCoordG_mem_reeGamma hK 3 _
  have h5 : Zr (a := a) u ∈ F4.reeGamma K a := by
    rw [Zr_eq]; exact fourCoordG_mem_reeGamma hK 3 0 _
  unfold Gel
  exact mul_mem h1 (mul_mem h2 (mul_mem h3 (mul_mem h4 h5)))

theorem Nel_mem (c : K × K × K × K) : Nel (a := a) c ∈ F4.reeGamma K a := by
  haveI : CharP K F4.prime := ‹CharP K 2›
  have h1 : Ab (a := a) c.1 ∈ F4.reeGamma K a := by
    rw [Ab_eq]; exact twoCoordG_mem_reeGamma hK 0 _
  have h2 : Bb (a := a) c.2.1 ∈ F4.reeGamma K a := by
    rw [Bb_eq]; exact twoCoordG_mem_reeGamma hK 1 _
  have h3 : E1c (a := a) c.2.2.1 ∈ F4.reeGamma K a := by
    rw [E1c_eq]; exact fourCoordG_mem_reeGamma hK 1 _ 0
  have h4 : E2c (a := a) c.2.2.2 ∈ F4.reeGamma K a := by
    rw [E2c_eq]; exact fourCoordG_mem_reeGamma hK 2 _ 0
  unfold Nel
  exact mul_mem h1 (mul_mem h2 (mul_mem h3 h4))

end Mem

end CFSG.Applications.LeanEval.FiveTransitive.F4Ree
