module

public import LeanEval.Ore.Sporadic.HNC2A.Abs
public import LeanEval.Ore.Sporadic.HNC2A.EqDefs
public import LeanEval.Ore.Sporadic.HNC2A.Pts
public import LeanEval.Ore.Sporadic.ONan.K.Abs2

/-!
# HN, the block `C(2A)`: `Kp = ⟨k1, k2⟩ ≤ PH` and its map to the permutations of an embedded orbit
-/

public section

namespace CFSG.LeanEval.Ore.HNC2A

open CFSG.LeanEval.Ore.HNCls _root_.Ore.HNFix CFSG.Sporadic.HNSchreier Equiv
open CFSG.LeanEval.Ore.ONK (genHom genHom_range)

/-- the generators of `Kp` as elements of `PH` -/
@[expose] noncomputable def kk1 : PH := wordPH k1w
@[expose] noncomputable def kk2 : PH := wordPH k2w

/-- `Kp = 2.HS.2` -/
@[expose] noncomputable def Kp : Subgroup PH := Subgroup.closure {kk1, kk2}

theorem wordPH_append (u v : List ℕ) : wordPH (u ++ v) = wordPH u * wordPH v :=
  Subtype.ext (wordPerm_append u v)

theorem wordPH_wInv {w : List ℕ} (hw : ∀ l ∈ w, l < 4) : wordPH (wInv w) = (wordPH w)⁻¹ :=
  Subtype.ext (wordPerm_wInv hw)

theorem wordPH_kExp (W : List ℕ) : wordPH (kExp W) = evalG kk1 kk2 W := by
  induction W with
  | nil => rfl
  | cons l W ih =>
    have e : kExp (l :: W) = kLet l ++ kExp W := by simp [kExp]
    rw [e, wordPH_append, ih]
    have : evalG kk1 kk2 (l :: W) = (if l = 0 then kk1 else if l = 1 then kk2 else
        if l = 2 then kk1⁻¹ else kk2⁻¹) * evalG kk1 kk2 W := by simp [evalG]
    rw [this]
    refine congrArg (· * evalG kk1 kk2 W) ?_
    unfold kLet
    by_cases h0 : l = 0
    · simp [h0, kk1]
    by_cases h1 : l = 1
    · simp [h1, kk2]
    by_cases h2 : l = 2
    · simp [h2, kk1, wordPH_wInv k1w_lt]
    · simp [h0, h1, h2, kk2, wordPH_wInv k2w_lt]

theorem kExp_mem (W : List ℕ) : wordPH (kExp W) ∈ Kp := by
  rw [wordPH_kExp]; exact evalG_mem_closure kk1 kk2 W

end CFSG.LeanEval.Ore.HNC2A
