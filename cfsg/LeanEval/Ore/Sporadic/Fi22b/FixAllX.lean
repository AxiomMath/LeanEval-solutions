module

public import LeanEval.Ore.Sporadic.Fi22b.ClassDataX
public import LeanEval.Ore.Sporadic.Fi22b.OrdX
public import LeanEval.Ore.Sporadic.Fi22b.Cls.X0
public import LeanEval.Ore.Sporadic.Fi22b.Cls.X1
public import LeanEval.Ore.Sporadic.Fi22b.Cls.X2
public import LeanEval.Ore.Sporadic.Fi22b.Cls.X3
public import LeanEval.Ore.Sporadic.Fi22b.Cls.X4
public import LeanEval.Ore.Sporadic.Fi22b.Cls.X5
public import LeanEval.Ore.Sporadic.Fi22b.Cls.X6
public import LeanEval.Ore.Sporadic.Fi22b.Cls.X7
public import LeanEval.Ore.Sporadic.Fi22b.Cls.X8
public import LeanEval.Ore.Sporadic.Fi22b.Cls.X9
public import LeanEval.Ore.Sporadic.Fi22b.Cls.X10
public import LeanEval.Ore.Sporadic.Fi22b.Cls.X11
public import LeanEval.Ore.Sporadic.Fi22b.Cls.X12
public import LeanEval.Ore.Sporadic.Fi22b.Cls.X13
public import LeanEval.Ore.Sporadic.Fi22b.Cls.X14
public import LeanEval.Ore.Sporadic.Fi22b.Cls.X15
public import LeanEval.Ore.Sporadic.Fi22b.Cls.X16
public import LeanEval.Ore.Sporadic.Fi22b.Cls.X17
public import LeanEval.Ore.Sporadic.Fi22b.Cls.X18
public import LeanEval.Ore.Sporadic.Fi22b.Cls.X19
public import LeanEval.Ore.Sporadic.Fi22b.Cls.X20
public import LeanEval.Ore.Sporadic.Fi22b.Cls.X21
public import LeanEval.Ore.Sporadic.Fi22b.Cls.X22
public import LeanEval.Ore.Sporadic.Fi22b.Cls.X23
public import LeanEval.Ore.Sporadic.Fi22b.Cls.X24
public import LeanEval.Ore.Sporadic.Fi22b.Cls.X25
public import LeanEval.Ore.Sporadic.Fi22b.Cls.X26
public import LeanEval.Ore.Sporadic.Fi22b.Cls.X27
public import LeanEval.Ore.Sporadic.Fi22b.Cls.X28
public import LeanEval.Ore.Sporadic.Fi22b.Cls.X29
public import LeanEval.Ore.Sporadic.Fi22b.Cls.X30
public import LeanEval.Ore.Sporadic.Fi22b.Cls.X31
public import LeanEval.Ore.Sporadic.Fi22b.Cls.X32
public import LeanEval.Ore.Sporadic.Fi22b.Cls.X33
public import LeanEval.Ore.Sporadic.Fi22b.Cls.X34
public import LeanEval.Ore.Sporadic.Fi22b.Cls.X35
public import LeanEval.Ore.Sporadic.Fi22b.Cls.X36
public import LeanEval.Ore.Sporadic.Fi22b.Cls.X37
public import LeanEval.Ore.Sporadic.Fi22b.Cls.X38
public import LeanEval.Ore.Sporadic.Fi22b.Cls.X39
public import LeanEval.Ore.Sporadic.Fi22b.Cls.X40
public import LeanEval.Ore.Sporadic.Fi22b.Cls.X41
public import LeanEval.Ore.Sporadic.Fi22b.Cls.X42
public import LeanEval.Ore.Sporadic.Fi22b.Cls.X43
public import LeanEval.Ore.Sporadic.Fi22b.Cls.X44
public import LeanEval.Ore.Sporadic.Fi22b.Cls.X45
public import LeanEval.Ore.Sporadic.Fi22b.Cls.X46
public import LeanEval.Ore.Sporadic.Fi22b.Cls.X47
public import LeanEval.Ore.Sporadic.Fi22b.Cls.X48
public import LeanEval.Ore.Sporadic.Fi22b.Cls.X49
public import LeanEval.Ore.Sporadic.Fi22b.Cls.X50
public import LeanEval.Ore.Sporadic.Fi22b.Cls.X51
public import LeanEval.Ore.Sporadic.Fi22b.Cls.X52

/-!
# Fi22:2: the 53 outer representatives: centraliser bounds (in `fi22P`) and element orders
-/

public section

namespace CFSG.LeanEval.Ore.Fi22S

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

open CFSG.Monster.B.Fischer

theorem cent_allX : ∀ k < 53, Nat.card {h : fi22P // h.1 * repXP (xW.getD k []) = repXP (xW.getD k []) * h.1} ≤ xB.getD k 0 := by
  intro k hk
  interval_cases k
  · exact centX_0
  · exact centX_1
  · exact centX_2
  · exact centX_3
  · exact centX_4
  · exact centX_5
  · exact centX_6
  · exact centX_7
  · exact centX_8
  · exact centX_9
  · exact centX_10
  · exact centX_11
  · exact centX_12
  · exact centX_13
  · exact centX_14
  · exact centX_15
  · exact centX_16
  · exact centX_17
  · exact centX_18
  · exact centX_19
  · exact centX_20
  · exact centX_21
  · exact centX_22
  · exact centX_23
  · exact centX_24
  · exact centX_25
  · exact centX_26
  · exact centX_27
  · exact centX_28
  · exact centX_29
  · exact centX_30
  · exact centX_31
  · exact centX_32
  · exact centX_33
  · exact centX_34
  · exact centX_35
  · exact centX_36
  · exact centX_37
  · exact centX_38
  · exact centX_39
  · exact centX_40
  · exact centX_41
  · exact centX_42
  · exact centX_43
  · exact centX_44
  · exact centX_45
  · exact centX_46
  · exact centX_47
  · exact centX_48
  · exact centX_49
  · exact centX_50
  · exact centX_51
  · exact centX_52

theorem ordX_0 : orderOf (repXP (xW.getD 0 [])) = xOrd.getD 0 0 := by
  have h : orderOf (repXP (xW.getD 0 [])) = 8 := by
    have hc : PR (cgX0) (repXP (xW.getD 0 [])) := repXC_0 ▸ repXC_pr _
    exact orderOf_of_codes (by norm_num) hc (by decide +kernel) [2] (by decide +kernel) (by decide +kernel)
  rw [h]; rfl

theorem ordX_1 : orderOf (repXP (xW.getD 1 [])) = xOrd.getD 1 0 := by
  have h : orderOf (repXP (xW.getD 1 [])) = 24 := by
    have hc : PR (cgX1) (repXP (xW.getD 1 [])) := repXC_1 ▸ repXC_pr _
    exact orderOf_of_codes (by norm_num) hc (by decide +kernel) [2, 3] (by decide +kernel) (by decide +kernel)
  rw [h]; rfl

theorem ordX_2 : orderOf (repXP (xW.getD 2 [])) = xOrd.getD 2 0 := by
  have h : orderOf (repXP (xW.getD 2 [])) = 24 := by
    have hc : PR (cgX2) (repXP (xW.getD 2 [])) := repXC_2 ▸ repXC_pr _
    exact orderOf_of_codes (by norm_num) hc (by decide +kernel) [2, 3] (by decide +kernel) (by decide +kernel)
  rw [h]; rfl

theorem ordX_3 : orderOf (repXP (xW.getD 3 [])) = xOrd.getD 3 0 := by
  have h : orderOf (repXP (xW.getD 3 [])) = 2 := by
    have hc : PR (cgX3) (repXP (xW.getD 3 [])) := repXC_3 ▸ repXC_pr _
    exact orderOf_of_codes (by norm_num) hc (by decide +kernel) [2] (by decide +kernel) (by decide +kernel)
  rw [h]; rfl

theorem ordX_4 : orderOf (repXP (xW.getD 4 [])) = xOrd.getD 4 0 := by
  have h : orderOf (repXP (xW.getD 4 [])) = 6 := by
    have hc : PR (cgX4) (repXP (xW.getD 4 [])) := repXC_4 ▸ repXC_pr _
    exact orderOf_of_codes (by norm_num) hc (by decide +kernel) [2, 3] (by decide +kernel) (by decide +kernel)
  rw [h]; rfl

theorem ordX_5 : orderOf (repXP (xW.getD 5 [])) = xOrd.getD 5 0 := by
  have h : orderOf (repXP (xW.getD 5 [])) = 4 := by
    have hc : PR (cgX5) (repXP (xW.getD 5 [])) := repXC_5 ▸ repXC_pr _
    exact orderOf_of_codes (by norm_num) hc (by decide +kernel) [2] (by decide +kernel) (by decide +kernel)
  rw [h]; rfl

theorem ordX_6 : orderOf (repXP (xW.getD 6 [])) = xOrd.getD 6 0 := by
  have h : orderOf (repXP (xW.getD 6 [])) = 12 := by
    have hc : PR (cgX6) (repXP (xW.getD 6 [])) := repXC_6 ▸ repXC_pr _
    exact orderOf_of_codes (by norm_num) hc (by decide +kernel) [2, 3] (by decide +kernel) (by decide +kernel)
  rw [h]; rfl

theorem ordX_7 : orderOf (repXP (xW.getD 7 [])) = xOrd.getD 7 0 := by
  have h : orderOf (repXP (xW.getD 7 [])) = 4 := by
    have hc : PR (cgX7) (repXP (xW.getD 7 [])) := repXC_7 ▸ repXC_pr _
    exact orderOf_of_codes (by norm_num) hc (by decide +kernel) [2] (by decide +kernel) (by decide +kernel)
  rw [h]; rfl

theorem ordX_8 : orderOf (repXP (xW.getD 8 [])) = xOrd.getD 8 0 := by
  have h : orderOf (repXP (xW.getD 8 [])) = 2 := by
    have hc : PR (cgX8) (repXP (xW.getD 8 [])) := repXC_8 ▸ repXC_pr _
    exact orderOf_of_codes (by norm_num) hc (by decide +kernel) [2] (by decide +kernel) (by decide +kernel)
  rw [h]; rfl

theorem ordX_9 : orderOf (repXP (xW.getD 9 [])) = xOrd.getD 9 0 := by
  have h : orderOf (repXP (xW.getD 9 [])) = 6 := by
    have hc : PR (cgX9) (repXP (xW.getD 9 [])) := repXC_9 ▸ repXC_pr _
    exact orderOf_of_codes (by norm_num) hc (by decide +kernel) [2, 3] (by decide +kernel) (by decide +kernel)
  rw [h]; rfl

theorem ordX_10 : orderOf (repXP (xW.getD 10 [])) = xOrd.getD 10 0 := by
  have h : orderOf (repXP (xW.getD 10 [])) = 8 := by
    have hc : PR (cgX10) (repXP (xW.getD 10 [])) := repXC_10 ▸ repXC_pr _
    exact orderOf_of_codes (by norm_num) hc (by decide +kernel) [2] (by decide +kernel) (by decide +kernel)
  rw [h]; rfl

theorem ordX_11 : orderOf (repXP (xW.getD 11 [])) = xOrd.getD 11 0 := by
  have h : orderOf (repXP (xW.getD 11 [])) = 4 := by
    have hc : PR (cgX11) (repXP (xW.getD 11 [])) := repXC_11 ▸ repXC_pr _
    exact orderOf_of_codes (by norm_num) hc (by decide +kernel) [2] (by decide +kernel) (by decide +kernel)
  rw [h]; rfl

theorem ordX_12 : orderOf (repXP (xW.getD 12 [])) = xOrd.getD 12 0 := by
  have h : orderOf (repXP (xW.getD 12 [])) = 24 := by
    have hc : PR (cgX12) (repXP (xW.getD 12 [])) := repXC_12 ▸ repXC_pr _
    exact orderOf_of_codes (by norm_num) hc (by decide +kernel) [2, 3] (by decide +kernel) (by decide +kernel)
  rw [h]; rfl

theorem ordX_13 : orderOf (repXP (xW.getD 13 [])) = xOrd.getD 13 0 := by
  have h : orderOf (repXP (xW.getD 13 [])) = 8 := by
    have hc : PR (cgX13) (repXP (xW.getD 13 [])) := repXC_13 ▸ repXC_pr _
    exact orderOf_of_codes (by norm_num) hc (by decide +kernel) [2] (by decide +kernel) (by decide +kernel)
  rw [h]; rfl

theorem ordX_14 : orderOf (repXP (xW.getD 14 [])) = xOrd.getD 14 0 := by
  have h : orderOf (repXP (xW.getD 14 [])) = 24 := by
    have hc : PR (cgX14) (repXP (xW.getD 14 [])) := repXC_14 ▸ repXC_pr _
    exact orderOf_of_codes (by norm_num) hc (by decide +kernel) [2, 3] (by decide +kernel) (by decide +kernel)
  rw [h]; rfl

theorem ordX_15 : orderOf (repXP (xW.getD 15 [])) = xOrd.getD 15 0 := by
  have h : orderOf (repXP (xW.getD 15 [])) = 6 := by
    have hc : PR (cgX15) (repXP (xW.getD 15 [])) := repXC_15 ▸ repXC_pr _
    exact orderOf_of_codes (by norm_num) hc (by decide +kernel) [2, 3] (by decide +kernel) (by decide +kernel)
  rw [h]; rfl

theorem ordX_16 : orderOf (repXP (xW.getD 16 [])) = xOrd.getD 16 0 := by
  have h : orderOf (repXP (xW.getD 16 [])) = 10 := by
    have hc : PR (cgX16) (repXP (xW.getD 16 [])) := repXC_16 ▸ repXC_pr _
    exact orderOf_of_codes (by norm_num) hc (by decide +kernel) [2, 5] (by decide +kernel) (by decide +kernel)
  rw [h]; rfl

theorem ordX_17 : orderOf (repXP (xW.getD 17 [])) = xOrd.getD 17 0 := by
  have h : orderOf (repXP (xW.getD 17 [])) = 30 := by
    have hc : PR (cgX17) (repXP (xW.getD 17 [])) := repXC_17 ▸ repXC_pr _
    exact orderOf_of_codes (by norm_num) hc (by decide +kernel) [2, 3, 5] (by decide +kernel) (by decide +kernel)
  rw [h]; rfl

theorem ordX_18 : orderOf (repXP (xW.getD 18 [])) = xOrd.getD 18 0 := by
  have h : orderOf (repXP (xW.getD 18 [])) = 10 := by
    have hc : PR (cgX18) (repXP (xW.getD 18 [])) := repXC_18 ▸ repXC_pr _
    exact orderOf_of_codes (by norm_num) hc (by decide +kernel) [2, 5] (by decide +kernel) (by decide +kernel)
  rw [h]; rfl

theorem ordX_19 : orderOf (repXP (xW.getD 19 [])) = xOrd.getD 19 0 := by
  have h : orderOf (repXP (xW.getD 19 [])) = 30 := by
    have hc : PR (cgX19) (repXP (xW.getD 19 [])) := repXC_19 ▸ repXC_pr _
    exact orderOf_of_codes (by norm_num) hc (by decide +kernel) [2, 3, 5] (by decide +kernel) (by decide +kernel)
  rw [h]; rfl

theorem ordX_20 : orderOf (repXP (xW.getD 20 [])) = xOrd.getD 20 0 := by
  have h : orderOf (repXP (xW.getD 20 [])) = 12 := by
    have hc : PR (cgX20) (repXP (xW.getD 20 [])) := repXC_20 ▸ repXC_pr _
    exact orderOf_of_codes (by norm_num) hc (by decide +kernel) [2, 3] (by decide +kernel) (by decide +kernel)
  rw [h]; rfl

theorem ordX_21 : orderOf (repXP (xW.getD 21 [])) = xOrd.getD 21 0 := by
  have h : orderOf (repXP (xW.getD 21 [])) = 36 := by
    have hc : PR (cgX21) (repXP (xW.getD 21 [])) := repXC_21 ▸ repXC_pr _
    exact orderOf_of_codes (by norm_num) hc (by decide +kernel) [2, 3] (by decide +kernel) (by decide +kernel)
  rw [h]; rfl

theorem ordX_22 : orderOf (repXP (xW.getD 22 [])) = xOrd.getD 22 0 := by
  have h : orderOf (repXP (xW.getD 22 [])) = 6 := by
    have hc : PR (cgX22) (repXP (xW.getD 22 [])) := repXC_22 ▸ repXC_pr _
    exact orderOf_of_codes (by norm_num) hc (by decide +kernel) [2, 3] (by decide +kernel) (by decide +kernel)
  rw [h]; rfl

theorem ordX_23 : orderOf (repXP (xW.getD 23 [])) = xOrd.getD 23 0 := by
  have h : orderOf (repXP (xW.getD 23 [])) = 14 := by
    have hc : PR (cgX23) (repXP (xW.getD 23 [])) := repXC_23 ▸ repXC_pr _
    exact orderOf_of_codes (by norm_num) hc (by decide +kernel) [2, 7] (by decide +kernel) (by decide +kernel)
  rw [h]; rfl

theorem ordX_24 : orderOf (repXP (xW.getD 24 [])) = xOrd.getD 24 0 := by
  have h : orderOf (repXP (xW.getD 24 [])) = 42 := by
    have hc : PR (cgX24) (repXP (xW.getD 24 [])) := repXC_24 ▸ repXC_pr _
    exact orderOf_of_codes (by norm_num) hc (by decide +kernel) [2, 3, 7] (by decide +kernel) (by decide +kernel)
  rw [h]; rfl

theorem ordX_25 : orderOf (repXP (xW.getD 25 [])) = xOrd.getD 25 0 := by
  have h : orderOf (repXP (xW.getD 25 [])) = 6 := by
    have hc : PR (cgX25) (repXP (xW.getD 25 [])) := repXC_25 ▸ repXC_pr _
    exact orderOf_of_codes (by norm_num) hc (by decide +kernel) [2, 3] (by decide +kernel) (by decide +kernel)
  rw [h]; rfl

theorem ordX_26 : orderOf (repXP (xW.getD 26 [])) = xOrd.getD 26 0 := by
  have h : orderOf (repXP (xW.getD 26 [])) = 2 := by
    have hc : PR (cgX26) (repXP (xW.getD 26 [])) := repXC_26 ▸ repXC_pr _
    exact orderOf_of_codes (by norm_num) hc (by decide +kernel) [2] (by decide +kernel) (by decide +kernel)
  rw [h]; rfl

theorem ordX_27 : orderOf (repXP (xW.getD 27 [])) = xOrd.getD 27 0 := by
  have h : orderOf (repXP (xW.getD 27 [])) = 6 := by
    have hc : PR (cgX27) (repXP (xW.getD 27 [])) := repXC_27 ▸ repXC_pr _
    exact orderOf_of_codes (by norm_num) hc (by decide +kernel) [2, 3] (by decide +kernel) (by decide +kernel)
  rw [h]; rfl

theorem ordX_28 : orderOf (repXP (xW.getD 28 [])) = xOrd.getD 28 0 := by
  have h : orderOf (repXP (xW.getD 28 [])) = 14 := by
    have hc : PR (cgX28) (repXP (xW.getD 28 [])) := repXC_28 ▸ repXC_pr _
    exact orderOf_of_codes (by norm_num) hc (by decide +kernel) [2, 7] (by decide +kernel) (by decide +kernel)
  rw [h]; rfl

theorem ordX_29 : orderOf (repXP (xW.getD 29 [])) = xOrd.getD 29 0 := by
  have h : orderOf (repXP (xW.getD 29 [])) = 20 := by
    have hc : PR (cgX29) (repXP (xW.getD 29 [])) := repXC_29 ▸ repXC_pr _
    exact orderOf_of_codes (by norm_num) hc (by decide +kernel) [2, 5] (by decide +kernel) (by decide +kernel)
  rw [h]; rfl

theorem ordX_30 : orderOf (repXP (xW.getD 30 [])) = xOrd.getD 30 0 := by
  have h : orderOf (repXP (xW.getD 30 [])) = 10 := by
    have hc : PR (cgX30) (repXP (xW.getD 30 [])) := repXC_30 ▸ repXC_pr _
    exact orderOf_of_codes (by norm_num) hc (by decide +kernel) [2, 5] (by decide +kernel) (by decide +kernel)
  rw [h]; rfl

theorem ordX_31 : orderOf (repXP (xW.getD 31 [])) = xOrd.getD 31 0 := by
  have h : orderOf (repXP (xW.getD 31 [])) = 6 := by
    have hc : PR (cgX31) (repXP (xW.getD 31 [])) := repXC_31 ▸ repXC_pr _
    exact orderOf_of_codes (by norm_num) hc (by decide +kernel) [2, 3] (by decide +kernel) (by decide +kernel)
  rw [h]; rfl

theorem ordX_32 : orderOf (repXP (xW.getD 32 [])) = xOrd.getD 32 0 := by
  have h : orderOf (repXP (xW.getD 32 [])) = 4 := by
    have hc : PR (cgX32) (repXP (xW.getD 32 [])) := repXC_32 ▸ repXC_pr _
    exact orderOf_of_codes (by norm_num) hc (by decide +kernel) [2] (by decide +kernel) (by decide +kernel)
  rw [h]; rfl

theorem ordX_33 : orderOf (repXP (xW.getD 33 [])) = xOrd.getD 33 0 := by
  have h : orderOf (repXP (xW.getD 33 [])) = 18 := by
    have hc : PR (cgX33) (repXP (xW.getD 33 [])) := repXC_33 ▸ repXC_pr _
    exact orderOf_of_codes (by norm_num) hc (by decide +kernel) [2, 3] (by decide +kernel) (by decide +kernel)
  rw [h]; rfl

theorem ordX_34 : orderOf (repXP (xW.getD 34 [])) = xOrd.getD 34 0 := by
  have h : orderOf (repXP (xW.getD 34 [])) = 12 := by
    have hc : PR (cgX34) (repXP (xW.getD 34 [])) := repXC_34 ▸ repXC_pr _
    exact orderOf_of_codes (by norm_num) hc (by decide +kernel) [2, 3] (by decide +kernel) (by decide +kernel)
  rw [h]; rfl

theorem ordX_35 : orderOf (repXP (xW.getD 35 [])) = xOrd.getD 35 0 := by
  have h : orderOf (repXP (xW.getD 35 [])) = 8 := by
    have hc : PR (cgX35) (repXP (xW.getD 35 [])) := repXC_35 ▸ repXC_pr _
    exact orderOf_of_codes (by norm_num) hc (by decide +kernel) [2] (by decide +kernel) (by decide +kernel)
  rw [h]; rfl

theorem ordX_36 : orderOf (repXP (xW.getD 36 [])) = xOrd.getD 36 0 := by
  have h : orderOf (repXP (xW.getD 36 [])) = 12 := by
    have hc : PR (cgX36) (repXP (xW.getD 36 [])) := repXC_36 ▸ repXC_pr _
    exact orderOf_of_codes (by norm_num) hc (by decide +kernel) [2, 3] (by decide +kernel) (by decide +kernel)
  rw [h]; rfl

theorem ordX_37 : orderOf (repXP (xW.getD 37 [])) = xOrd.getD 37 0 := by
  have h : orderOf (repXP (xW.getD 37 [])) = 6 := by
    have hc : PR (cgX37) (repXP (xW.getD 37 [])) := repXC_37 ▸ repXC_pr _
    exact orderOf_of_codes (by norm_num) hc (by decide +kernel) [2, 3] (by decide +kernel) (by decide +kernel)
  rw [h]; rfl

theorem ordX_38 : orderOf (repXP (xW.getD 38 [])) = xOrd.getD 38 0 := by
  have h : orderOf (repXP (xW.getD 38 [])) = 18 := by
    have hc : PR (cgX38) (repXP (xW.getD 38 [])) := repXC_38 ▸ repXC_pr _
    exact orderOf_of_codes (by norm_num) hc (by decide +kernel) [2, 3] (by decide +kernel) (by decide +kernel)
  rw [h]; rfl

theorem ordX_39 : orderOf (repXP (xW.getD 39 [])) = xOrd.getD 39 0 := by
  have h : orderOf (repXP (xW.getD 39 [])) = 24 := by
    have hc : PR (cgX39) (repXP (xW.getD 39 [])) := repXC_39 ▸ repXC_pr _
    exact orderOf_of_codes (by norm_num) hc (by decide +kernel) [2, 3] (by decide +kernel) (by decide +kernel)
  rw [h]; rfl

theorem ordX_40 : orderOf (repXP (xW.getD 40 [])) = xOrd.getD 40 0 := by
  have h : orderOf (repXP (xW.getD 40 [])) = 4 := by
    have hc : PR (cgX40) (repXP (xW.getD 40 [])) := repXC_40 ▸ repXC_pr _
    exact orderOf_of_codes (by norm_num) hc (by decide +kernel) [2] (by decide +kernel) (by decide +kernel)
  rw [h]; rfl

theorem ordX_41 : orderOf (repXP (xW.getD 41 [])) = xOrd.getD 41 0 := by
  have h : orderOf (repXP (xW.getD 41 [])) = 12 := by
    have hc : PR (cgX41) (repXP (xW.getD 41 [])) := repXC_41 ▸ repXC_pr _
    exact orderOf_of_codes (by norm_num) hc (by decide +kernel) [2, 3] (by decide +kernel) (by decide +kernel)
  rw [h]; rfl

theorem ordX_42 : orderOf (repXP (xW.getD 42 [])) = xOrd.getD 42 0 := by
  have h : orderOf (repXP (xW.getD 42 [])) = 12 := by
    have hc : PR (cgX42) (repXP (xW.getD 42 [])) := repXC_42 ▸ repXC_pr _
    exact orderOf_of_codes (by norm_num) hc (by decide +kernel) [2, 3] (by decide +kernel) (by decide +kernel)
  rw [h]; rfl

theorem ordX_43 : orderOf (repXP (xW.getD 43 [])) = xOrd.getD 43 0 := by
  have h : orderOf (repXP (xW.getD 43 [])) = 6 := by
    have hc : PR (cgX43) (repXP (xW.getD 43 [])) := repXC_43 ▸ repXC_pr _
    exact orderOf_of_codes (by norm_num) hc (by decide +kernel) [2, 3] (by decide +kernel) (by decide +kernel)
  rw [h]; rfl

theorem ordX_44 : orderOf (repXP (xW.getD 44 [])) = xOrd.getD 44 0 := by
  have h : orderOf (repXP (xW.getD 44 [])) = 6 := by
    have hc : PR (cgX44) (repXP (xW.getD 44 [])) := repXC_44 ▸ repXC_pr _
    exact orderOf_of_codes (by norm_num) hc (by decide +kernel) [2, 3] (by decide +kernel) (by decide +kernel)
  rw [h]; rfl

theorem ordX_45 : orderOf (repXP (xW.getD 45 [])) = xOrd.getD 45 0 := by
  have h : orderOf (repXP (xW.getD 45 [])) = 12 := by
    have hc : PR (cgX45) (repXP (xW.getD 45 [])) := repXC_45 ▸ repXC_pr _
    exact orderOf_of_codes (by norm_num) hc (by decide +kernel) [2, 3] (by decide +kernel) (by decide +kernel)
  rw [h]; rfl

theorem ordX_46 : orderOf (repXP (xW.getD 46 [])) = xOrd.getD 46 0 := by
  have h : orderOf (repXP (xW.getD 46 [])) = 12 := by
    have hc : PR (cgX46) (repXP (xW.getD 46 [])) := repXC_46 ▸ repXC_pr _
    exact orderOf_of_codes (by norm_num) hc (by decide +kernel) [2, 3] (by decide +kernel) (by decide +kernel)
  rw [h]; rfl

theorem ordX_47 : orderOf (repXP (xW.getD 47 [])) = xOrd.getD 47 0 := by
  have h : orderOf (repXP (xW.getD 47 [])) = 6 := by
    have hc : PR (cgX47) (repXP (xW.getD 47 [])) := repXC_47 ▸ repXC_pr _
    exact orderOf_of_codes (by norm_num) hc (by decide +kernel) [2, 3] (by decide +kernel) (by decide +kernel)
  rw [h]; rfl

theorem ordX_48 : orderOf (repXP (xW.getD 48 [])) = xOrd.getD 48 0 := by
  have h : orderOf (repXP (xW.getD 48 [])) = 18 := by
    have hc : PR (cgX48) (repXP (xW.getD 48 [])) := repXC_48 ▸ repXC_pr _
    exact orderOf_of_codes (by norm_num) hc (by decide +kernel) [2, 3] (by decide +kernel) (by decide +kernel)
  rw [h]; rfl

theorem ordX_49 : orderOf (repXP (xW.getD 49 [])) = xOrd.getD 49 0 := by
  have h : orderOf (repXP (xW.getD 49 [])) = 18 := by
    have hc : PR (cgX49) (repXP (xW.getD 49 [])) := repXC_49 ▸ repXC_pr _
    exact orderOf_of_codes (by norm_num) hc (by decide +kernel) [2, 3] (by decide +kernel) (by decide +kernel)
  rw [h]; rfl

theorem ordX_50 : orderOf (repXP (xW.getD 50 [])) = xOrd.getD 50 0 := by
  have h : orderOf (repXP (xW.getD 50 [])) = 12 := by
    have hc : PR (cgX50) (repXP (xW.getD 50 [])) := repXC_50 ▸ repXC_pr _
    exact orderOf_of_codes (by norm_num) hc (by decide +kernel) [2, 3] (by decide +kernel) (by decide +kernel)
  rw [h]; rfl

theorem ordX_51 : orderOf (repXP (xW.getD 51 [])) = xOrd.getD 51 0 := by
  have h : orderOf (repXP (xW.getD 51 [])) = 12 := by
    have hc : PR (cgX51) (repXP (xW.getD 51 [])) := repXC_51 ▸ repXC_pr _
    exact orderOf_of_codes (by norm_num) hc (by decide +kernel) [2, 3] (by decide +kernel) (by decide +kernel)
  rw [h]; rfl

theorem ordX_52 : orderOf (repXP (xW.getD 52 [])) = xOrd.getD 52 0 := by
  have h : orderOf (repXP (xW.getD 52 [])) = 16 := by
    have hc : PR (cgX52) (repXP (xW.getD 52 [])) := repXC_52 ▸ repXC_pr _
    exact orderOf_of_codes (by norm_num) hc (by decide +kernel) [2] (by decide +kernel) (by decide +kernel)
  rw [h]; rfl

theorem ord_allX : ∀ k < 53, orderOf (repXP (xW.getD k [])) = xOrd.getD k 0 := by
  intro k hk
  interval_cases k
  · exact ordX_0
  · exact ordX_1
  · exact ordX_2
  · exact ordX_3
  · exact ordX_4
  · exact ordX_5
  · exact ordX_6
  · exact ordX_7
  · exact ordX_8
  · exact ordX_9
  · exact ordX_10
  · exact ordX_11
  · exact ordX_12
  · exact ordX_13
  · exact ordX_14
  · exact ordX_15
  · exact ordX_16
  · exact ordX_17
  · exact ordX_18
  · exact ordX_19
  · exact ordX_20
  · exact ordX_21
  · exact ordX_22
  · exact ordX_23
  · exact ordX_24
  · exact ordX_25
  · exact ordX_26
  · exact ordX_27
  · exact ordX_28
  · exact ordX_29
  · exact ordX_30
  · exact ordX_31
  · exact ordX_32
  · exact ordX_33
  · exact ordX_34
  · exact ordX_35
  · exact ordX_36
  · exact ordX_37
  · exact ordX_38
  · exact ordX_39
  · exact ordX_40
  · exact ordX_41
  · exact ordX_42
  · exact ordX_43
  · exact ordX_44
  · exact ordX_45
  · exact ordX_46
  · exact ordX_47
  · exact ordX_48
  · exact ordX_49
  · exact ordX_50
  · exact ordX_51
  · exact ordX_52

/-- the class sum: `Σ |fi22R| / (2 b_k) = |fi22P|` over the 53 outer classes (`≥` suffices) -/
theorem sumX : 64561751654400 ≤ ∑ i : Fin 53, 129123503308800 / (2 * xB.getD i.val 0) := by
  decide +kernel

end CFSG.LeanEval.Ore.Fi22S
