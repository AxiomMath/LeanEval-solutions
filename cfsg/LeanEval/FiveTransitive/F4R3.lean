module

public import LeanEval.FiveTransitive.F4R2

public section

namespace CFSG.Applications.LeanEval.FiveTransitive.F4Ree

open CFSG.Blueprint CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley CFSG.LieType.Chevalley.RootOps
open CFSG.LieType.Ree CFSG.LieType.Ree.LargeReeCover

theorem id_twoRoot_0_0 : twoRoot 0 0 = orbitCertRoot .F4 24 := List.ofFn_injective (by decide +kernel)
theorem id_twoRoot_0_1 : twoRoot 0 1 = orbitCertRoot .F4 33 := List.ofFn_injective (by decide +kernel)
theorem id_twoRoot_1_0 : twoRoot 1 0 = orbitCertRoot .F4 31 := List.ofFn_injective (by decide +kernel)
theorem id_twoRoot_1_1 : twoRoot 1 1 = orbitCertRoot .F4 40 := List.ofFn_injective (by decide +kernel)
theorem id_twoRoot_2_0 : twoRoot 2 0 = orbitCertRoot .F4 38 := List.ofFn_injective (by decide +kernel)
theorem id_twoRoot_2_1 : twoRoot 2 1 = orbitCertRoot .F4 42 := List.ofFn_injective (by decide +kernel)
theorem id_twoRoot_3_0 : twoRoot 3 0 = orbitCertRoot .F4 41 := List.ofFn_injective (by decide +kernel)
theorem id_twoRoot_3_1 : twoRoot 3 1 = orbitCertRoot .F4 45 := List.ofFn_injective (by decide +kernel)
theorem id_fourRoot_1_0 : fourRoot 1 0 = orbitCertRoot .F4 26 := List.ofFn_injective (by decide +kernel)
theorem id_fourRoot_1_1 : fourRoot 1 1 = orbitCertRoot .F4 34 := List.ofFn_injective (by decide +kernel)
theorem id_fourRoot_1_2 : fourRoot 1 2 = orbitCertRoot .F4 36 := List.ofFn_injective (by decide +kernel)
theorem id_fourRoot_1_3 : fourRoot 1 3 = orbitCertRoot .F4 39 := List.ofFn_injective (by decide +kernel)
theorem id_fourRoot_2_0 : fourRoot 2 0 = orbitCertRoot .F4 29 := List.ofFn_injective (by decide +kernel)
theorem id_fourRoot_2_1 : fourRoot 2 1 = orbitCertRoot .F4 37 := List.ofFn_injective (by decide +kernel)
theorem id_fourRoot_2_2 : fourRoot 2 2 = orbitCertRoot .F4 43 := List.ofFn_injective (by decide +kernel)
theorem id_fourRoot_2_3 : fourRoot 2 3 = orbitCertRoot .F4 46 := List.ofFn_injective (by decide +kernel)
theorem id_fourRoot_3_0 : fourRoot 3 0 = orbitCertRoot .F4 35 := List.ofFn_injective (by decide +kernel)
theorem id_fourRoot_3_1 : fourRoot 3 1 = orbitCertRoot .F4 32 := List.ofFn_injective (by decide +kernel)
theorem id_fourRoot_3_2 : fourRoot 3 2 = orbitCertRoot .F4 44 := List.ofFn_injective (by decide +kernel)
theorem id_fourRoot_3_3 : fourRoot 3 3 = orbitCertRoot .F4 47 := List.ofFn_injective (by decide +kernel)

variable {K : Type} [Field K] [CharP K 2] (a : ℕ)

/-- The Frobenius-type map `s ↦ s^(2·2^a)`. -/
@[expose] def sg (s : K) : K := s ^ (2 * 2 ^ a)

variable {a}

theorem sg_add (s t : K) : sg a (s + t) = sg a s + sg a t := by
  unfold sg
  haveI : ExpChar K 2 := ExpChar.prime Nat.prime_two
  have h : 2 * 2 ^ a = 2 ^ (a + 1) := by ring
  rw [h]
  exact add_pow_expChar_pow _ _ 2 (a + 1)

theorem sg_mul (s t : K) : sg a (s * t) = sg a s * sg a t := mul_pow _ _ _

theorem sg_zero : sg a (0 : K) = 0 := by
  unfold sg; exact zero_pow (by positivity)

/-- Block `A` (`24|33`). -/
@[expose] noncomputable def Ab (s : K) : ModGL Tag.F4 K := Xr 24 s * Xr 33 (sg a s)
/-- Block `B` (`31|40`). -/
@[expose] noncomputable def Bb (s : K) : ModGL Tag.F4 K := Xr 31 s * Xr 40 (sg a s)
/-- Block `C` (`38|42`). -/
@[expose] noncomputable def Cb (s : K) : ModGL Tag.F4 K := Xr 38 s * Xr 42 (sg a s)
/-- Block `D` (`41|45`). -/
@[expose] noncomputable def Db (s : K) : ModGL Tag.F4 K := Xr 41 s * Xr 45 (sg a s)
/-- Block `E1` with `d = 0`. -/
@[expose] noncomputable def E1c (s : K) : ModGL Tag.F4 K :=
  Xr 26 s * Xr 34 (sg a s) * Xr 39 (s ^ 2 * sg a s)
/-- Block `E1`, `c = 0`. -/
@[expose] noncomputable def E1d (s : K) : ModGL Tag.F4 K := Xr 36 s * Xr 39 (sg a s)
/-- Block `E2` with `d = 0`. -/
@[expose] noncomputable def E2c (s : K) : ModGL Tag.F4 K :=
  Xr 29 s * Xr 37 (sg a s) * Xr 46 (s ^ 2 * sg a s)
/-- Block `E2`, `c = 0`. -/
@[expose] noncomputable def E2d (s : K) : ModGL Tag.F4 K := Xr 43 s * Xr 46 (sg a s)
/-- The central block `Z`. -/
@[expose] noncomputable def Zr (s : K) : ModGL Tag.F4 K := Xr 44 s * Xr 47 (sg a s)

end CFSG.Applications.LeanEval.FiveTransitive.F4Ree
