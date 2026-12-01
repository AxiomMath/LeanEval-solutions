module

public import LeanEval.Ore.Sporadic.J4C.Cls3

/-!
# J4-3A: the DFS certificates (centraliser orbit lists and pair non-conjugacy), as `Bool`s
-/

public section

set_option maxRecDepth 400000

namespace CFSG.LeanEval.Ore.J4C

open Equiv CFSG.LeanEval.Ore.CertKitBig

/-- search configuration for the centraliser of class `kk` -/
@[expose] def cfgC (kk : Nat) : Cfg 1980 3 (Nat → Nat) := cfgOf (clsO kk) (clsT kk) (clsT kk)

/-- search configuration for the pair `(j, k)` -/
@[expose] def cfgP (j k : Nat) : Cfg 1980 3 (Nat → Nat) := cfgOf (clsO j) (clsT j) (clsT k)

/-- the orbit list `A i` of class `kk` -/
@[expose] def clsA (kk i : Nat) : List Nat := (ALL.getD kk []).getD i []

/-- the condition for the level-`i` candidate `j` of class `kk` -/
@[expose] def centP (kk i j : Nat) : Bool :=
  decide (nodeF i j i ∈ clsA kk i) || !((cfgC kk).condK i (cfgC kk).E.idC (nodeF i j)) ||
    ((cfgC kk).sub (3 - 1 - i) (i + 1) (nodeF i j) == 0)

/-- centraliser certificate of class `kk`: level-`i` candidates `lo ≤ j < hi` -/
@[expose] def centChk (kk i lo hi : Nat) : Bool := (List.range' lo (hi - lo)).all (centP kk i)

theorem centChk_iff {kk i lo hi : Nat} :
    centChk kk i lo hi = true ↔ ∀ j, lo ≤ j → j < hi → centP kk i j = true := by
  unfold centChk
  rw [List.all_eq_true]
  constructor
  · intro h j h1 h2
    exact h j (List.mem_range'_1.2 ⟨h1, by omega⟩)
  · intro h j hj
    obtain ⟨h1, h2⟩ := List.mem_range'_1.1 hj
    exact h j h1 (by omega)

theorem centChk_append {kk i a b c : Nat} (h1 : centChk kk i a b = true)
    (h2 : centChk kk i b c = true) : centChk kk i a c = true := by
  rw [centChk_iff] at *
  intro j ha hc
  by_cases hj : j < b
  · exact h1 j ha hj
  · exact h2 j (by omega) hc

theorem centChk_empty (kk i a : Nat) : centChk kk i a a = true := by
  rw [centChk_iff]; intro j h1 h2; omega

/-- pair certificate: the whole DFS has no leaf -/
@[expose] def pairChk (j k : Nat) : Bool :=
  (cfgP j k).sub 3 0 (cfgP j k).E.idC == 0

end CFSG.LeanEval.Ore.J4C
