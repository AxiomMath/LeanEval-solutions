module

public import LeanEval.Ore.Sporadic.Fi24K.Fusion
public import LeanEval.Ore.Sporadic.Fi24D.FixFacts
public import LeanEval.Ore.Sporadic.Fi24D.Orders
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P45_46.Cent
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P64_65.Cent
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P70_71.Cent
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P77_78.Cent
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P80_81b.Cent
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P84_85.Cent
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P91_92.Cent
public import LeanEval.Ore.Sporadic.Fi24Big.Pair.P94_95.Final
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P100_101.Cent
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P103_104.Cent
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P105_106.Cent

/-!
# Fi24-D: the last eleven non-conjugate pairs

For the eleven pairs `(i, j)` with equal fixed-point count and element order not settled elsewhere,
`rep i = wordElt (word i)` is literally the first word of the Fi24Big pair certificate.
-/

public section

namespace CFSG.LeanEval.Ore.Fi24D

open CFSG.Sporadic.Fi24 CFSG.LeanEval.Ore.Fi24K CFSG.HardMathSupport.Timmesfeld.SporadicBalance.Fi24Three

attribute [-instance] instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

/-- The class representatives `rep 45` and `rep 46` are not conjugate in `J`. -/
theorem nonconj_45_46 : ¬ IsConj (rep 45) (rep 46) := by
  have h1 : word 45 = Fi24S.P45_46_rw1 := by decide +kernel
  have h2 : word 46 = Fi24S.P45_46_rw2 := by decide +kernel
  rw [show rep _ = wordElt (word _) from rfl, show rep 46 = wordElt (word _) from rfl, h1, h2]
  exact Fi24S.P45_46_nc

/-- The class representatives `rep 64` and `rep 65` are not conjugate in `J`. -/
theorem nonconj_64_65 : ¬ IsConj (rep 64) (rep 65) := by
  have h1 : word 64 = Fi24S.P64_65_rw1 := by decide +kernel
  have h2 : word 65 = Fi24S.P64_65_rw2 := by decide +kernel
  rw [show rep _ = wordElt (word _) from rfl, show rep 65 = wordElt (word _) from rfl, h1, h2]
  exact Fi24S.P64_65_nc

/-- The class representatives `rep 70` and `rep 71` are not conjugate in `J`. -/
theorem nonconj_70_71 : ¬ IsConj (rep 70) (rep 71) := by
  have h1 : word 70 = Fi24S.P70_71_rw1 := by decide +kernel
  have h2 : word 71 = Fi24S.P70_71_rw2 := by decide +kernel
  rw [show rep _ = wordElt (word _) from rfl, show rep 71 = wordElt (word _) from rfl, h1, h2]
  exact Fi24S.P70_71_nc

/-- The class representatives `rep 77` and `rep 78` are not conjugate in `J`. -/
theorem nonconj_77_78 : ¬ IsConj (rep 77) (rep 78) := by
  have h1 : word 77 = Fi24S.P77_78_rw1 := by decide +kernel
  have h2 : word 78 = Fi24S.P77_78_rw2 := by decide +kernel
  rw [show rep _ = wordElt (word _) from rfl, show rep 78 = wordElt (word _) from rfl, h1, h2]
  exact Fi24S.P77_78_nc

/-- `(80, 81)`: transporter search with candidate lists restricted to fixed-point sets of powers
(`Fi24Big/Cls/P80_81b`). -/
theorem nonconj_80_81 : ¬ IsConj (rep 80) (rep 81) := by
  have h1 : word 80 = Fi24S.P80_81b_rw1 := by decide +kernel
  have h2 : word 81 = Fi24S.P80_81b_rw2 := by decide +kernel
  rw [show rep _ = wordElt (word _) from rfl, show rep 81 = wordElt (word _) from rfl, h1, h2]
  exact Fi24S.P80_81b_nc

/-- The class representatives `rep 84` and `rep 85` are not conjugate in `J`. -/
theorem nonconj_84_85 : ¬ IsConj (rep 84) (rep 85) := by
  have h1 : word 84 = Fi24S.P84_85_rw1 := by decide +kernel
  have h2 : word 85 = Fi24S.P84_85_rw2 := by decide +kernel
  rw [show rep _ = wordElt (word _) from rfl, show rep 85 = wordElt (word _) from rfl, h1, h2]
  exact Fi24S.P84_85_nc

/-- The class representatives `rep 91` and `rep 92` are not conjugate in `J`. -/
theorem nonconj_91_92 : ¬ IsConj (rep 91) (rep 92) := by
  have h1 : word 91 = Fi24S.P91_92_rw1 := by decide +kernel
  have h2 : word 92 = Fi24S.P91_92_rw2 := by decide +kernel
  rw [show rep _ = wordElt (word _) from rfl, show rep 92 = wordElt (word _) from rfl, h1, h2]
  exact Fi24S.P91_92_nc

/-- The class representatives `rep 94` and `rep 95` are not conjugate in `J`. -/
theorem nonconj_94_95 : ¬ IsConj (rep 94) (rep 95) := by
  have h1 : word 94 = Fi24S.P94_95_rw1 := by decide +kernel
  have h2 : word 95 = Fi24S.P94_95_rw2 := by decide +kernel
  rw [show rep _ = wordElt (word _) from rfl, show rep 95 = wordElt (word _) from rfl, h1, h2]
  exact Fi24S.P94_95_nc

/-- The class representatives `rep 100` and `rep 101` are not conjugate in `J`. -/
theorem nonconj_100_101 : ¬ IsConj (rep 100) (rep 101) := by
  have h1 : word 100 = Fi24S.P100_101_rw1 := by decide +kernel
  have h2 : word 101 = Fi24S.P100_101_rw2 := by decide +kernel
  rw [show rep _ = wordElt (word _) from rfl, show rep 101 = wordElt (word _) from rfl, h1, h2]
  exact Fi24S.P100_101_nc

/-- The class representatives `rep 103` and `rep 104` are not conjugate in `J`. -/
theorem nonconj_103_104 : ¬ IsConj (rep 103) (rep 104) := by
  have h1 : word 103 = Fi24S.P103_104_rw1 := by decide +kernel
  have h2 : word 104 = Fi24S.P103_104_rw2 := by decide +kernel
  rw [show rep _ = wordElt (word _) from rfl, show rep 104 = wordElt (word _) from rfl, h1, h2]
  exact Fi24S.P103_104_nc

/-- The class representatives `rep 105` and `rep 106` are not conjugate in `J`. -/
theorem nonconj_105_106 : ¬ IsConj (rep 105) (rep 106) := by
  have h1 : word 105 = Fi24S.P105_106_rw1 := by decide +kernel
  have h2 : word 106 = Fi24S.P105_106_rw2 := by decide +kernel
  rw [show rep _ = wordElt (word _) from rfl, show rep 106 = wordElt (word _) from rfl, h1, h2]
  exact Fi24S.P105_106_nc

/-- The list of the open pairs. -/
@[expose] def openPairs : List (ℕ × ℕ) :=
  [(45, 46), (64, 65), (70, 71), (77, 78), (80, 81), (84, 85), (91, 92), (94, 95), (100, 101), (103, 104), (105, 106)]

/-- The representatives of every pair in the list `openPairs` of remaining pairs are not conjugate. -/
theorem nonconj_open_pair (i j : Fin 108) (h : (i.val, j.val) ∈ openPairs) :
    ¬ IsConj (rep i) (rep j) := by
  simp only [openPairs, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨h0, h0'⟩ | ⟨h1, h1'⟩ | ⟨h2, h2'⟩ | ⟨h3, h3'⟩ | ⟨h4, h4'⟩ | ⟨h5, h5'⟩ | ⟨h6, h6'⟩ | ⟨h7, h7'⟩ | ⟨h8, h8'⟩ | ⟨h9, h9'⟩ | ⟨h10, h10'⟩
  · obtain rfl : i = 45 := Fin.ext h0
    obtain rfl : j = 46 := Fin.ext h0'
    exact nonconj_45_46
  · obtain rfl : i = 64 := Fin.ext h1
    obtain rfl : j = 65 := Fin.ext h1'
    exact nonconj_64_65
  · obtain rfl : i = 70 := Fin.ext h2
    obtain rfl : j = 71 := Fin.ext h2'
    exact nonconj_70_71
  · obtain rfl : i = 77 := Fin.ext h3
    obtain rfl : j = 78 := Fin.ext h3'
    exact nonconj_77_78
  · obtain rfl : i = 80 := Fin.ext h4
    obtain rfl : j = 81 := Fin.ext h4'
    exact nonconj_80_81
  · obtain rfl : i = 84 := Fin.ext h5
    obtain rfl : j = 85 := Fin.ext h5'
    exact nonconj_84_85
  · obtain rfl : i = 91 := Fin.ext h6
    obtain rfl : j = 92 := Fin.ext h6'
    exact nonconj_91_92
  · obtain rfl : i = 94 := Fin.ext h7
    obtain rfl : j = 95 := Fin.ext h7'
    exact nonconj_94_95
  · obtain rfl : i = 100 := Fin.ext h8
    obtain rfl : j = 101 := Fin.ext h8'
    exact nonconj_100_101
  · obtain rfl : i = 103 := Fin.ext h9
    obtain rfl : j = 104 := Fin.ext h9'
    exact nonconj_103_104
  · obtain rfl : i = 105 := Fin.ext h10
    obtain rfl : j = 106 := Fin.ext h10'
    exact nonconj_105_106

end CFSG.LeanEval.Ore.Fi24D
