module

public import CFSG.Monster.Existence.BabyW2Classes
public import CFSG.Monster.B.Final.Basic
public import CFSG.Certificates.Kernel.BabyMonster.WfProd
public import CFSG.Certificates.Kernel.BabyMonster.Chain4
public import Certificates.Kernel.BabyMonster.ChainN
public import Certificates.Kernel.BabyMonster.FiveA.RankLin
public import CFSG.HardMathSupport.Timmesfeld.SporadicBalance.BSevenLocalElems
public import LeanEval.Ore.Sporadic.B.P7K.Mats
public import LeanEval.Ore.Sporadic.B.P7K.GGen

/-!
# P7K: words in the generators of `K` whose involution power is `2B`

`gl` / `gword`: the letters `0..4` are `gGen`, the letters `5..9` their inverses.
`babyInv_of_pow_rank`: if `bMat F ^ 2^n = Z`, `Z * Z = 1` and `rank (Z - 1) = 2048`, then
`F ^ (orderOf F / 2)` is a `2B`-involution of the Baby Monster.
-/

set_option maxRecDepth 100000

public section

attribute [-instance] instCommGroupOfIsSimpleGroupOfIsNilpotent
  instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

namespace CFSG.LeanEval.Ore.P7K

open CFSG.Monster.B CFSG.Blueprint CFSG.Monster.GMS CFSG.Monster.Existence
open CFSG.HardMathSupport.Timmesfeld.SporadicBalance.BSeven
open CFSG.HardMathSupport.Timmesfeld.SporadicBalance.BSevenLocal

theorem bMat_eq_val (X : NativeSporadic.B) : bMat X = X.val.val := rfl

/-- `2B` from a rank-`2048` matrix `Z = bMat F ^ 2^n` with `Z^2 = 1`. -/
theorem babyInv_of_pow_rank (F : NativeSporadic.B) (n : ℕ)
    (Z : Matrix (Fin 4370) (Fin 4370) (ZMod 2)) (hZ : bMat F ^ (2 ^ n) = Z) (hZ2 : Z * Z = 1)
    (hr : (Z - 1).rank = 2048) : BabyInv 1 (F ^ (orderOf F / 2)) := by
  have hX : bMat (F ^ 2 ^ n) = Z := by rw [map_pow]; exact hZ
  have h1 : F ^ 2 ^ n ≠ 1 := by
    intro h
    rw [h, map_one] at hX
    subst hX
    rw [sub_self, Matrix.rank_zero] at hr
    exact absurd hr (by norm_num)
  have h2 : F ^ 2 ^ (n + 1) = 1 := by
    apply bMat_injective
    rw [pow_succ, pow_mul, map_pow, map_one, hX, sq, hZ2]
  have hord : orderOf F = 2 ^ (n + 1) := orderOf_eq_prime_pow h1 h2
  have hdiv : orderOf F / 2 = 2 ^ n := by
    rw [hord, pow_succ]; exact Nat.mul_div_cancel _ (by norm_num)
  rw [hdiv]
  have hsq : (F ^ 2 ^ n) ^ 2 = 1 := by rw [← pow_mul, ← pow_succ]; exact h2
  have hX2 : orderOf (F ^ 2 ^ n) = 2 :=
    orderOf_eq_prime hsq h1
  refine babyInv_one_of_rank_2048 hX2 ?_
  rw [← bMat_eq_val, hX]; exact hr

/-- letter `l`: `gGen l` for `l < 5`, `(gGen (l - 5))⁻¹` for `5 ≤ l < 10` -/
@[expose] noncomputable def gl (l : ℕ) : NativeSporadic.B :=
  if h : l < 5 then gGen ⟨l, h⟩ else (gGen ⟨(l - 5) % 5, Nat.mod_lt _ (by norm_num)⟩)⁻¹

/-- the product of the letters of a word -/
@[expose] noncomputable def gword (w : List ℕ) : NativeSporadic.B := (w.map gl).prod

theorem bMat_inv_of {g : NativeSporadic.B} {A M : Matrix (Fin 4370) (Fin 4370) (ZMod 2)}
    (h : bMat g = A) (hM : A * M = 1) : bMat g⁻¹ = M := by
  calc bMat g⁻¹ = bMat g⁻¹ * (A * M) := by rw [hM, mul_one]
    _ = M := by rw [← h, ← mul_assoc, ← map_mul, inv_mul_cancel, map_one, one_mul]

theorem gl_lt (i : Fin 5) : gl i.1 = gGen i := by
  simp [gl]

theorem gl_inv (i : Fin 5) : gl (i.1 + 5) = (gGen i)⁻¹ := by
  have h : ¬ (i.1 + 5 < 5) := by omega
  simp only [gl, h, dif_neg, not_false_eq_true]
  congr 2
  ext
  simp only [Nat.add_sub_cancel]
  exact Nat.mod_eq_of_lt i.2

theorem bMat_gGen0 : bMat (gGen 0) = CFSG.KC.BM.stripMat CFSG.KC.BM.SevenLocal.s3 := by
  rw [show gGen 0 = sThree from by simp [gGen]]
  exact (bMat_locals).1
theorem bMat_gGen1 : bMat (gGen 1) = CFSG.KC.BM.stripMat CFSG.KC.BM.SevenLocal.s4 := by
  rw [show gGen 1 = sFour from by simp [gGen]]
  exact (bMat_locals).2.1
theorem bMat_gGen2 : bMat (gGen 2) = CFSG.KC.BM.stripMat CFSG.KC.BM.SevenLocal.f := by
  rw [show gGen 2 = fSeven from by simp [gGen]]
  exact (bMat_locals).2.2.1
theorem bMat_gGen3 : bMat (gGen 3) = CFSG.KC.BM.stripMat CFSG.KC.BM.SevenLocal.u1 := by
  rw [show gGen 3 = uOne from by simp [gGen]]
  exact (bMat_locals).2.2.2.1
theorem bMat_gGen4 : bMat (gGen 4) = CFSG.KC.BM.stripMat CFSG.KC.BM.SevenLocal.u2 := by
  rw [show gGen 4 = uTwo from by simp [gGen]]
  exact (bMat_locals).2.2.2.2

end CFSG.LeanEval.Ore.P7K
