module

public import LeanEval.Ore.Sporadic.Fi24K.Fusion
public import LeanEval.Ore.Sporadic.Fi24D.Words
public import LeanEval.Ore.Sporadic.Fi24Big.RepConjCls
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C36bH.Cent
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.Cent
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C12i.Cent
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C14b.Cent
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C15b.Cent
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C18g.Cent
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C18h.Cent
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C20b.Cent
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C21b.Cent
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C21c.Cent
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C21d.Cent
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24c.Cent
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24f.Cent
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24g.Cent
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C27b.Cent
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C29a.Cent
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C29b.Cent
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C33a.Cent
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C33b.Cent
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C36aH.Cent
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C39c.Cent
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C39d.Cent
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C42b.Cent
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C42c.Cent
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C45a.Cent
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C45b.Cent
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C6k.Cent
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C3e.Cent
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.Cent
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C7bM.Cent
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C8c.Cent


/-!
# Fi24-D: centraliser bounds for the 33 classes missing Fi23

For every class `i` with `fusT i = []` whose representative word `word i` is literally the word `C<n>_rw` of
a proved Fi24Big bound `C<n>_cent` (checked by `decide +kernel`), `cent_<i>` is that bound.  The remaining
classes are the named residuals `cent_<i>` (SORRIED; classes `3e 7b 9d 12j 24d 27c 36b`, see below).
-/

public section

namespace CFSG.LeanEval.Ore.Fi24D

open CFSG.Sporadic.Fi24 CFSG.LeanEval.Ore.Fi24K CFSG.HardMathSupport.Timmesfeld.SporadicBalance.Fi24Three

/-- The centraliser of `rep 7` has order at most `cenT 7`. -/
theorem cent_7 : Nat.card (Subgroup.centralizer {rep 7}) ≤ cenT 7 := by
  have hw : word 7 = Fi24S.C3e_rw := by decide +kernel
  rw [show rep _ = wordElt (word _) from rfl, hw]
  exact Fi24S.C3e_cent.trans (by decide +kernel)

/-- The centraliser of `rep 22` has order at most `cenT 22`. -/
theorem cent_22 : Nat.card (Subgroup.centralizer {rep 22}) ≤ cenT 22 := by
  have hw : word 22 = Fi24S.C6k_rw := by decide +kernel
  rw [show rep _ = wordElt (word _) from rfl, hw]
  exact Fi24S.C6k_cent.trans (by decide +kernel)

/-- The centraliser of `rep 24` has order at most `cenT 24`. -/
theorem cent_24 : Nat.card (Subgroup.centralizer {rep 24}) ≤ cenT 24 := by
  have hw : word 24 = Fi24S.C7bM_rw := by decide +kernel
  rw [show rep _ = wordElt (word _) from rfl, hw]
  exact Fi24S.C7bM_cent.trans (by decide +kernel)

/-- The centraliser of `rep 27` has order at most `cenT 27`. -/
theorem cent_27 : Nat.card (Subgroup.centralizer {rep 27}) ≤ cenT 27 := by
  have hw : word 27 = Fi24S.C8c_rw := by decide +kernel
  rw [show rep _ = wordElt (word _) from rfl, hw]
  exact Fi24S.C8c_cent.trans (by decide +kernel)

/-- The centraliser of `rep 31` has order at most `cenT 31`. -/
theorem cent_31 : Nat.card (Subgroup.centralizer {rep 31}) ≤ cenT 31 := by
  have hw : word 31 = Fi24S.C9dR_rw := by decide +kernel
  rw [show rep _ = wordElt (word _) from rfl, hw]
  exact Fi24S.C9dR_cent.trans (by decide +kernel)

/-- The centraliser of `rep 45` has order at most `cenT 45`. -/
theorem cent_45 : Nat.card (Subgroup.centralizer {rep 45}) ≤ cenT 45 := by
  have hw : word 45 = Fi24S.C12i_rw := by decide +kernel
  rw [show rep _ = wordElt (word _) from rfl, hw]
  exact Fi24S.C12i_cent.trans (by decide +kernel)

/-- The centraliser of `rep 46` has order at most `cenT 46`. -/
theorem cent_46 : Nat.card (Subgroup.centralizer {rep 46}) ≤ cenT 46 :=
  Fi24S.C12j_cent_rep

/-- The centraliser of `rep 52` has order at most `cenT 52`. -/
theorem cent_52 : Nat.card (Subgroup.centralizer {rep 52}) ≤ cenT 52 := by
  have hw : word 52 = Fi24S.C14b_rw := by decide +kernel
  rw [show rep _ = wordElt (word _) from rfl, hw]
  exact Fi24S.C14b_cent.trans (by decide +kernel)

/-- The centraliser of `rep 54` has order at most `cenT 54`. -/
theorem cent_54 : Nat.card (Subgroup.centralizer {rep 54}) ≤ cenT 54 := by
  have hw : word 54 = Fi24S.C15b_rw := by decide +kernel
  rw [show rep _ = wordElt (word _) from rfl, hw]
  exact Fi24S.C15b_cent.trans (by decide +kernel)

/-- The centraliser of `rep 64` has order at most `cenT 64`. -/
theorem cent_64 : Nat.card (Subgroup.centralizer {rep 64}) ≤ cenT 64 := by
  have hw : word 64 = Fi24S.C18g_rw := by decide +kernel
  rw [show rep _ = wordElt (word _) from rfl, hw]
  exact Fi24S.C18g_cent.trans (by decide +kernel)

/-- The centraliser of `rep 65` has order at most `cenT 65`. -/
theorem cent_65 : Nat.card (Subgroup.centralizer {rep 65}) ≤ cenT 65 := by
  have hw : word 65 = Fi24S.C18h_rw := by decide +kernel
  rw [show rep _ = wordElt (word _) from rfl, hw]
  exact Fi24S.C18h_cent.trans (by decide +kernel)

/-- The centraliser of `rep 67` has order at most `cenT 67`. -/
theorem cent_67 : Nat.card (Subgroup.centralizer {rep 67}) ≤ cenT 67 := by
  have hw : word 67 = Fi24S.C20b_rw := by decide +kernel
  rw [show rep _ = wordElt (word _) from rfl, hw]
  exact Fi24S.C20b_cent.trans (by decide +kernel)

/-- The centraliser of `rep 69` has order at most `cenT 69`. -/
theorem cent_69 : Nat.card (Subgroup.centralizer {rep 69}) ≤ cenT 69 := by
  have hw : word 69 = Fi24S.C21b_rw := by decide +kernel
  rw [show rep _ = wordElt (word _) from rfl, hw]
  exact Fi24S.C21b_cent.trans (by decide +kernel)

/-- The centraliser of `rep 70` has order at most `cenT 70`. -/
theorem cent_70 : Nat.card (Subgroup.centralizer {rep 70}) ≤ cenT 70 := by
  have hw : word 70 = Fi24S.C21c_rw := by decide +kernel
  rw [show rep _ = wordElt (word _) from rfl, hw]
  exact Fi24S.C21c_cent.trans (by decide +kernel)

/-- The centraliser of `rep 71` has order at most `cenT 71`. -/
theorem cent_71 : Nat.card (Subgroup.centralizer {rep 71}) ≤ cenT 71 := by
  have hw : word 71 = Fi24S.C21d_rw := by decide +kernel
  rw [show rep _ = wordElt (word _) from rfl, hw]
  exact Fi24S.C21d_cent.trans (by decide +kernel)

/-- The centraliser of `rep 77` has order at most `cenT 77`. -/
theorem cent_77 : Nat.card (Subgroup.centralizer {rep 77}) ≤ cenT 77 := by
  have hw : word 77 = Fi24S.C24c_rw := by decide +kernel
  rw [show rep _ = wordElt (word _) from rfl, hw]
  exact Fi24S.C24c_cent.trans (by decide +kernel)

/-- The centraliser of `rep 78` has order at most `cenT 78`. -/
theorem cent_78 : Nat.card (Subgroup.centralizer {rep 78}) ≤ cenT 78 := by
  have hw : word 78 = Fi24S.C24d_rw := by decide +kernel
  rw [show rep _ = wordElt (word _) from rfl, hw]
  exact Fi24S.C24d_cent.trans (by decide +kernel)

/-- The centraliser of `rep 80` has order at most `cenT 80`. -/
theorem cent_80 : Nat.card (Subgroup.centralizer {rep 80}) ≤ cenT 80 := by
  have hw : word 80 = Fi24S.C24f_rw := by decide +kernel
  rw [show rep _ = wordElt (word _) from rfl, hw]
  exact Fi24S.C24f_cent.trans (by decide +kernel)

/-- The centraliser of `rep 81` has order at most `cenT 81`. -/
theorem cent_81 : Nat.card (Subgroup.centralizer {rep 81}) ≤ cenT 81 := by
  have hw : word 81 = Fi24S.C24g_rw := by decide +kernel
  rw [show rep _ = wordElt (word _) from rfl, hw]
  exact Fi24S.C24g_cent.trans (by decide +kernel)

/-- The centraliser of `rep 84` has order at most `cenT 84`. -/
theorem cent_84 : Nat.card (Subgroup.centralizer {rep 84}) ≤ cenT 84 := by
  have hw : word 84 = Fi24S.C27b_rw := by decide +kernel
  rw [show rep _ = wordElt (word _) from rfl, hw]
  exact Fi24S.C27b_cent.trans (by decide +kernel)

/-- The centraliser of `rep 85` has order at most `cenT 85`. -/
theorem cent_85 : Nat.card (Subgroup.centralizer {rep 85}) ≤ cenT 85 :=
  Fi24S.C27c_cent_rep

/-- The centraliser of `rep 87` has order at most `cenT 87`. -/
theorem cent_87 : Nat.card (Subgroup.centralizer {rep 87}) ≤ cenT 87 := by
  have hw : word 87 = Fi24S.C29a_rw := by decide +kernel
  rw [show rep _ = wordElt (word _) from rfl, hw]
  exact Fi24S.C29a_cent.trans (by decide +kernel)

/-- The centraliser of `rep 88` has order at most `cenT 88`. -/
theorem cent_88 : Nat.card (Subgroup.centralizer {rep 88}) ≤ cenT 88 := by
  have hw : word 88 = Fi24S.C29b_rw := by decide +kernel
  rw [show rep _ = wordElt (word _) from rfl, hw]
  exact Fi24S.C29b_cent.trans (by decide +kernel)

/-- The centraliser of `rep 91` has order at most `cenT 91`. -/
theorem cent_91 : Nat.card (Subgroup.centralizer {rep 91}) ≤ cenT 91 := by
  have hw : word 91 = Fi24S.C33a_rw := by decide +kernel
  rw [show rep _ = wordElt (word _) from rfl, hw]
  exact Fi24S.C33a_cent.trans (by decide +kernel)

/-- The centraliser of `rep 92` has order at most `cenT 92`. -/
theorem cent_92 : Nat.card (Subgroup.centralizer {rep 92}) ≤ cenT 92 := by
  have hw : word 92 = Fi24S.C33b_rw := by decide +kernel
  rw [show rep _ = wordElt (word _) from rfl, hw]
  exact Fi24S.C33b_cent.trans (by decide +kernel)

/-- The centraliser of `rep 94` has order at most `cenT 94`. -/
theorem cent_94 : Nat.card (Subgroup.centralizer {rep 94}) ≤ cenT 94 := by
  have hw : word 94 = Fi24S.C36aH_rw := by decide +kernel
  rw [show rep _ = wordElt (word _) from rfl, hw]
  exact Fi24S.C36aH_cent.trans (by decide +kernel)

/-- The centraliser of `rep 95` has order at most `cenT 95`. -/
theorem cent_95 : Nat.card (Subgroup.centralizer {rep 95}) ≤ cenT 95 := by
  have hw : word 95 = Fi24S.C36bH_rw := by decide +kernel
  rw [show rep _ = wordElt (word _) from rfl, hw]
  exact Fi24S.C36bH_cent.trans (by decide +kernel)

/-- The centraliser of `rep 100` has order at most `cenT 100`. -/
theorem cent_100 : Nat.card (Subgroup.centralizer {rep 100}) ≤ cenT 100 := by
  have hw : word 100 = Fi24S.C39c_rw := by decide +kernel
  rw [show rep _ = wordElt (word _) from rfl, hw]
  exact Fi24S.C39c_cent.trans (by decide +kernel)

/-- The centraliser of `rep 101` has order at most `cenT 101`. -/
theorem cent_101 : Nat.card (Subgroup.centralizer {rep 101}) ≤ cenT 101 := by
  have hw : word 101 = Fi24S.C39d_rw := by decide +kernel
  rw [show rep _ = wordElt (word _) from rfl, hw]
  exact Fi24S.C39d_cent.trans (by decide +kernel)

/-- The centraliser of `rep 103` has order at most `cenT 103`. -/
theorem cent_103 : Nat.card (Subgroup.centralizer {rep 103}) ≤ cenT 103 := by
  have hw : word 103 = Fi24S.C42b_rw := by decide +kernel
  rw [show rep _ = wordElt (word _) from rfl, hw]
  exact Fi24S.C42b_cent.trans (by decide +kernel)

/-- The centraliser of `rep 104` has order at most `cenT 104`. -/
theorem cent_104 : Nat.card (Subgroup.centralizer {rep 104}) ≤ cenT 104 := by
  have hw : word 104 = Fi24S.C42c_rw := by decide +kernel
  rw [show rep _ = wordElt (word _) from rfl, hw]
  exact Fi24S.C42c_cent.trans (by decide +kernel)

/-- The centraliser of `rep 105` has order at most `cenT 105`. -/
theorem cent_105 : Nat.card (Subgroup.centralizer {rep 105}) ≤ cenT 105 := by
  have hw : word 105 = Fi24S.C45a_rw := by decide +kernel
  rw [show rep _ = wordElt (word _) from rfl, hw]
  exact Fi24S.C45a_cent.trans (by decide +kernel)

/-- The centraliser of `rep 106` has order at most `cenT 106`. -/
theorem cent_106 : Nat.card (Subgroup.centralizer {rep 106}) ≤ cenT 106 := by
  have hw : word 106 = Fi24S.C45b_rw := by decide +kernel
  rw [show rep _ = wordElt (word _) from rfl, hw]
  exact Fi24S.C45b_cent.trans (by decide +kernel)

/-- the 33 classes missing Fi23 -/
@[expose] def nmL : List ℕ := [7, 22, 24, 27, 31, 45, 46, 52, 54, 64, 65, 67, 69, 70, 71, 77, 78, 80, 81, 84, 85, 87, 88, 91, 92, 94, 95, 100, 101, 103, 104, 105, 106]

/-- Every class that does not meet Fi23 (empty fusion list) is in the list `nmL` of classes treated individually. -/
theorem nm_mem : ∀ i : Fin 108, fusT i = [] → i.val ∈ nmL := by decide +kernel

/-- For the classes not meeting Fi23, the centraliser of `rep i` has order at most `cenT i`. -/
theorem cent_nomeet (i : Fin 108) (hi : fusT i = []) :
    Nat.card (Subgroup.centralizer {rep i}) ≤ cenT i := by
  have hm := nm_mem i hi
  simp only [nmL, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15 | h16 | h17 | h18 | h19 | h20 | h21 | h22 | h23 | h24 | h25 | h26 | h27 | h28 | h29 | h30 | h31 | h32
  · rw [show i = ⟨7, by omega⟩ from Fin.ext h0]
    exact cent_7
  · rw [show i = ⟨22, by omega⟩ from Fin.ext h1]
    exact cent_22
  · rw [show i = ⟨24, by omega⟩ from Fin.ext h2]
    exact cent_24
  · rw [show i = ⟨27, by omega⟩ from Fin.ext h3]
    exact cent_27
  · rw [show i = ⟨31, by omega⟩ from Fin.ext h4]
    exact cent_31
  · rw [show i = ⟨45, by omega⟩ from Fin.ext h5]
    exact cent_45
  · rw [show i = ⟨46, by omega⟩ from Fin.ext h6]
    exact cent_46
  · rw [show i = ⟨52, by omega⟩ from Fin.ext h7]
    exact cent_52
  · rw [show i = ⟨54, by omega⟩ from Fin.ext h8]
    exact cent_54
  · rw [show i = ⟨64, by omega⟩ from Fin.ext h9]
    exact cent_64
  · rw [show i = ⟨65, by omega⟩ from Fin.ext h10]
    exact cent_65
  · rw [show i = ⟨67, by omega⟩ from Fin.ext h11]
    exact cent_67
  · rw [show i = ⟨69, by omega⟩ from Fin.ext h12]
    exact cent_69
  · rw [show i = ⟨70, by omega⟩ from Fin.ext h13]
    exact cent_70
  · rw [show i = ⟨71, by omega⟩ from Fin.ext h14]
    exact cent_71
  · rw [show i = ⟨77, by omega⟩ from Fin.ext h15]
    exact cent_77
  · rw [show i = ⟨78, by omega⟩ from Fin.ext h16]
    exact cent_78
  · rw [show i = ⟨80, by omega⟩ from Fin.ext h17]
    exact cent_80
  · rw [show i = ⟨81, by omega⟩ from Fin.ext h18]
    exact cent_81
  · rw [show i = ⟨84, by omega⟩ from Fin.ext h19]
    exact cent_84
  · rw [show i = ⟨85, by omega⟩ from Fin.ext h20]
    exact cent_85
  · rw [show i = ⟨87, by omega⟩ from Fin.ext h21]
    exact cent_87
  · rw [show i = ⟨88, by omega⟩ from Fin.ext h22]
    exact cent_88
  · rw [show i = ⟨91, by omega⟩ from Fin.ext h23]
    exact cent_91
  · rw [show i = ⟨92, by omega⟩ from Fin.ext h24]
    exact cent_92
  · rw [show i = ⟨94, by omega⟩ from Fin.ext h25]
    exact cent_94
  · rw [show i = ⟨95, by omega⟩ from Fin.ext h26]
    exact cent_95
  · rw [show i = ⟨100, by omega⟩ from Fin.ext h27]
    exact cent_100
  · rw [show i = ⟨101, by omega⟩ from Fin.ext h28]
    exact cent_101
  · rw [show i = ⟨103, by omega⟩ from Fin.ext h29]
    exact cent_103
  · rw [show i = ⟨104, by omega⟩ from Fin.ext h30]
    exact cent_104
  · rw [show i = ⟨105, by omega⟩ from Fin.ext h31]
    exact cent_105
  · rw [show i = ⟨106, by omega⟩ from Fin.ext h32]
    exact cent_106

end CFSG.LeanEval.Ore.Fi24D
