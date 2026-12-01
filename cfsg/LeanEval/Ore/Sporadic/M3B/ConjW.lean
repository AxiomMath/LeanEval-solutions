module

public import LeanEval.Ore.Sporadic.M3B.Conj
public import LeanEval.Ore.Sporadic.M3B.IdW.Main
public import LeanEval.Ore.Sporadic.M3B.IdZW.Main
public import LeanEval.Ore.Sporadic.M3B.FixData

/-!
# M3B P12: the involution `wH0 ∈ H0` (`ρ wH0` of fixdim 4), conjugate to `xmat`, and `uH0 = wH0 * zH0`

`wH0 = tbw² (tbb₂ tbb₁⁴)^10` (corpus order), as a table-perm native word `wN`.
-/

public section

attribute [-instance] instCommGroupOfIsSimpleGroupOfIsNilpotent
  instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

namespace CFSG.LeanEval.Ore.M3B

open CFSG.AGLEmbedding.Norton.MON5_7 CFSG.YGroups.Y443 CFSG.Monster.AxisCount CFSG.Monster.Generated
  CFSG.Monster.B.Pinned CFSG.Monster.Existence
  CFSG.HardMathSupport.Timmesfeld.SporadicBalance.ThreeBNF
  CFSG.Applications.LeanEval.Ore.Sporadic.M3B

@[expose] noncomputable def wH0 : Gmat := gw wN

theorem wN_eq_long : wordLin wN = wordLin wLong := (IdW.conjw_eq).1

theorem wH0_eq (hB : Bridge) : wH0 = tbw ^ 2 * (tbb₂ * tbb₁ * tbb₁ * tbb₁ * tbb₁) ^ 10 := by
  have h : gw wN = gw wLong := Subtype.ext wN_eq_long
  have hX : gw wX = tbb₂ * tbb₁ * tbb₁ * tbb₁ * tbb₁ := by
    simp only [wX, gw_append, ← hB.b1, ← hB.b2, tbb₁, tbb₂, mul_assoc]
  rw [wH0, h, wLong, gw_append, tb_gw_powL, tb_gw_powL, hX, ← hB.t]; rfl

theorem wH0_memL (hB : Bridge) : wH0 ∈ tbL := by
  rw [wH0_eq hB]
  exact tbL.mul_mem (tbL.pow_mem (QQ_le_tbL tbw_mem) 2) (tbL.pow_mem
    (tbL.mul_mem (tbL.mul_mem (tbL.mul_mem (tbL.mul_mem tbb₂_mem tbb₁_mem) tbb₁_mem) tbb₁_mem)
      tbb₁_mem) 10)

theorem wH0_comm (hB : Bridge) : wH0 * tbw = tbw * wH0 := by
  have h : wordLin (tN ++ wN) = wordLin (wN ++ tN) := (IdW.conjw_eq).2.1
  have h' : gw (tN ++ wN) = gw (wN ++ tN) := Subtype.ext h
  rw [gw_append, gw_append] at h'
  rw [tbw_eq hB]; exact h'

theorem wH0_mem (hB : Bridge) : wH0 ∈ tbL ⊓ Subgroup.centralizer ({tbw} : Set Gmat) :=
  by
  refine Subgroup.mem_inf.2 ⟨wH0_memL hB, ?_⟩
  rw [Subgroup.mem_centralizer_iff]
  intro h hh
  rw [Set.mem_singleton_iff] at hh
  subst hh
  exact (wH0_comm hB).symm

theorem actMat_wH0 (hB : Bridge) : CommData.actMat 3 tbq tbw tbM wH0 = wMat := by
  have hq := tbCommData.actMat_of_mem (QQ.pow_mem tbw_mem 2)
  have hb : tbb₂ * tbb₁ * tbb₁ * tbb₁ * tbb₁ ∈ tbL := 
    tbL.mul_mem (tbL.mul_mem (tbL.mul_mem (tbL.mul_mem tbb₂_mem tbb₁_mem) tbb₁_mem) tbb₁_mem) tbb₁_mem
  have e : CommData.actMat 3 tbq tbw tbM (tbb₂ * tbb₁ * tbb₁ * tbb₁ * tbb₁) = tbYMat * tbXMat ^ 4 := by
    rw [actMat_mul' (tbL.mul_mem (tbL.mul_mem (tbL.mul_mem tbb₂_mem tbb₁_mem) tbb₁_mem) tbb₁_mem) tbb₁_mem,
      actMat_mul' (tbL.mul_mem (tbL.mul_mem tbb₂_mem tbb₁_mem) tbb₁_mem) tbb₁_mem,
      actMat_mul' (tbL.mul_mem tbb₂_mem tbb₁_mem) tbb₁_mem, actMat_mul' tbb₂_mem tbb₁_mem,
      actMat_b₁, actMat_b₂]
    simp only [pow_succ, pow_zero, one_mul, mul_assoc]
  rw [wH0_eq hB, actMat_mul' (tbL.pow_mem (QQ_le_tbL tbw_mem) 2) (tbL.pow_mem hb 10), hq,
    actMat_pow' hb, e]
  simp [wMat]

/-- `hwH0 * wH0 = xGmat * hwH0` -/
theorem wH0_conj : gw hwN * wH0 = xGmat * gw hwN := by
  have h : wordLin (wN ++ hwN) = wordLin (hwN ++ [Native.Gen.rho (true, 0, 0)]) :=
    (IdW.conjw_eq).2.2.1
  have h' : gw (wN ++ hwN) = gw (hwN ++ [Native.Gen.rho (true, 0, 0)]) := Subtype.ext h
  rw [gw_append, gw_append, gw_xN] at h'
  exact h'

theorem wH0_tp (hB : Bridge) : gw hwN * tbw = gw tpwN * gw hwN := by
  have h : wordLin (tN ++ hwN) = wordLin (hwN ++ tpwN) := (IdW.conjw_eq).2.2.2.1
  have h' : gw (tN ++ hwN) = gw (hwN ++ tpwN) := Subtype.ext h
  rw [gw_append, gw_append] at h'
  rw [tbw_eq hB]; exact h'

theorem tpwH0_comm : gw tpwN * xGmat = xGmat * gw tpwN := by
  have h : wordLin (tpwN ++ [Native.Gen.rho (true, 0, 0)]) = wordLin ([Native.Gen.rho (true, 0, 0)] ++ tpwN) :=
    (IdW.conjw_eq).2.2.2.2
  have h' : gw (tpwN ++ [Native.Gen.rho (true, 0, 0)]) = gw ([Native.Gen.rho (true, 0, 0)] ++ tpwN) :=
    Subtype.ext h
  rw [gw_append, gw_append, gw_xN] at h'
  exact h'.symm

theorem zH0_sq : zH0 * zH0 = 1 := by
  have h : wordLin (zN ++ zN) = wordLin [] := (IdZW.conjzw_eq).2.1
  have h' : gw (zN ++ zN) = gw [] := Subtype.ext h
  rwa [gw_append, gw_nil] at h'

theorem wH0_sq : wH0 * wH0 = 1 := by
  have h : wordLin (wN ++ wN) = wordLin [] := (IdZW.conjzw_eq).2.2
  have h' : gw (wN ++ wN) = gw [] := Subtype.ext h
  rwa [gw_append, gw_nil] at h'

/-- `zH0` and `wH0` commute -/
theorem zH0_wH0_comm : zH0 * wH0 = wH0 * zH0 := by
  have h : wordLin (zN ++ wN) = wordLin (wN ++ zN) := (IdZW.conjzw_eq).1
  have h' : gw (zN ++ wN) = gw (wN ++ zN) := Subtype.ext h
  rw [gw_append, gw_append] at h'
  exact h'.symm

/-- the `2A` lift `uH0 = wH0 * zH0` -/
@[expose] noncomputable def uH0 : Gmat := wH0 * zH0

theorem uH0_sq : uH0 ^ 2 = 1 := by
  have e : wH0 * zH0 * (wH0 * zH0) = wH0 * wH0 * (zH0 * zH0) := by
    calc wH0 * zH0 * (wH0 * zH0) = wH0 * (zH0 * wH0) * zH0 := by simp only [mul_assoc]
      _ = wH0 * (wH0 * zH0) * zH0 := by rw [zH0_wH0_comm]
      _ = _ := by simp only [mul_assoc]
  rw [pow_two, uH0, e, wH0_sq, zH0_sq, one_mul]

theorem uH0_mem (hB : Bridge) : uH0 ∈ tbL ⊓ Subgroup.centralizer ({tbw} : Set Gmat) := by
  have h1 := wH0_mem hB
  have h2 := zH0_mem hB
  exact (tbL ⊓ Subgroup.centralizer ({tbw} : Set Gmat)).mul_mem h1 h2

theorem actMat_uH0 (hB : Bridge) : CommData.actMat 3 tbq tbw tbM uH0 = -wMat := by
  rw [uH0, actMat_mul' (wH0_memL hB) (zH0_memL hB), actMat_wH0 hB, actMat_zH0 hB]
  simp

theorem uH0_ne_one (hB : Bridge) : uH0 ≠ 1 := by
  intro h
  have := actMat_uH0 hB
  rw [h, tbCommData.actMat_one] at this
  have h2 : (-wMat : Matrix (Fin 12) (Fin 12) (ZMod 3)) ≠ 1 := by decide +kernel
  exact h2 this.symm

end CFSG.LeanEval.Ore.M3B
