module

public import LeanEval.Ore.Sporadic.HNK.Tab2
public import LeanEval.Ore.Sporadic.HNFix.Link

/-!
# HN chain: kernel accessors for the materialised tables and the Boolean checks
-/

public section

namespace CFSG.LeanEval.Ore.HNK

open CFSG.KS.PEnum

@[expose] noncomputable def LJ (l x : ℕ) : ℕ := r32 Tab.T0 (l * 1140000 + x)
@[expose] noncomputable def PAR0 (k : ℕ) : ℕ := r32 Tab.T1 k
@[expose] noncomputable def LAB0 (k : ℕ) : ℕ := r32 Tab.T2 k
@[expose] noncomputable def PTS1 (k : ℕ) : ℕ := r32 Tab.T3 k
@[expose] noncomputable def PAR1 (k : ℕ) : ℕ := r32 Tab.T4 k
@[expose] noncomputable def LAB1 (k : ℕ) : ℕ := r32 Tab.T5 k
@[expose] noncomputable def POS1 (q : ℕ) : ℕ := r32 Tab.T6 q
@[expose] noncomputable def PTS2 (k : ℕ) : ℕ := r32 Tab.T7 k
@[expose] noncomputable def PAR2 (k : ℕ) : ℕ := r32 Tab.T8 k
@[expose] noncomputable def LAB2 (k : ℕ) : ℕ := r32 Tab.T9 k
@[expose] noncomputable def POS2 (q : ℕ) : ℕ := r32 Tab.T10 q

/-- words of the even deeper letters `4, 6, 8, 10` (letter `l+1` is the inverse of letter `l`);
letters `4, 6` are words over `0..3`, letters `8, 10` over `4..7` -/
@[expose] def wordsL : List (List ℕ) := [[3, 1, 2, 1, 3, 1, 2, 1, 2, 1, 3, 1, 3, 1, 3, 1, 3, 1, 3, 0, 2, 0, 2, 0, 2, 0, 2, 0, 2, 0, 3, 0, 3, 0, 2, 0, 3, 0, 2], [3, 1, 3, 1, 3, 1, 3, 1, 2, 1, 2, 1, 2, 1, 3, 1, 3, 1, 2, 1, 2, 1, 2, 1, 2, 1, 3, 1, 2, 0, 3, 0, 3, 0, 3, 0, 2, 0, 3, 0, 2, 0, 2, 0, 3, 0, 2, 0, 2, 0, 2, 0, 2, 0, 2, 0, 3], [5, 7, 5, 7, 7, 7, 5, 6, 5, 6, 6, 5, 7, 7, 5, 6, 6, 4, 7, 7, 4, 7, 4, 6, 6, 6, 4, 6], [5, 6, 5, 6, 5, 6, 5, 6, 6, 5, 7, 7, 5, 6, 6, 6, 4, 7, 7, 4, 6, 6, 6, 4, 6, 4, 7, 7, 4]]

@[expose] def wordOf (l : ℕ) : List ℕ := wordsL.getD ((l - 4) / 2) []

/-- apply the word of letter `l` through the tables -/
@[expose] noncomputable def wA (w : List ℕ) (x : ℕ) : ℕ := w.foldr (fun l y => LJ l y) x

@[expose] noncomputable def iterP (T : ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0, k => k
  | f + 1, k => iterP T f (T k)

/-- archive link: letters `0, 1` are column 0 and letter `2` is column 1 of the archive -/
@[expose] noncomputable def chkArch (lo len : ℕ) : Bool :=
  (List.range' lo len).all fun x =>
    LJ 0 x == (Ore.HNFix.gN >>> (8 * (12 + 8 * x))) % 4294967296 &&
    LJ 1 x == LJ 0 x &&
    LJ 2 x == (Ore.HNFix.gN >>> (8 * (12 + 8 * x + 4))) % 4294967296

/-- inverse pairs `(2j, 2j+1)` for `j < 6` -/
@[expose] noncomputable def chkInv (lo len : ℕ) : Bool :=
  (List.range' lo len).all fun x =>
    LJ 1 (LJ 0 x) == x && LJ 3 (LJ 2 x) == x && LJ 5 (LJ 4 x) == x && LJ 7 (LJ 6 x) == x &&
    LJ 9 (LJ 8 x) == x && LJ 11 (LJ 10 x) == x && LJ 0 (LJ 1 x) == x && LJ 2 (LJ 3 x) == x &&
    LJ 4 (LJ 5 x) == x && LJ 6 (LJ 7 x) == x && LJ 8 (LJ 9 x) == x && LJ 10 (LJ 11 x) == x

/-- the table of the even letter `l` is the word product -/
@[expose] noncomputable def chkWord (l lo len : ℕ) : Bool :=
  (List.range' lo len).all fun x => LJ l x == wA (wordOf l) x

@[expose] noncomputable def chkT0 (lo len : ℕ) : Bool :=
  (List.range' lo len).all fun k =>
    k == 0 || (LJ (LAB0 k) (PAR0 k) == k && (LAB0 k == 0 || LAB0 k == 2 || LAB0 k == 3) &&
      decide (PAR0 k < 1140000) && iterP PAR0 64 k == 0)

@[expose] noncomputable def chkT1 (lo len : ℕ) : Bool :=
  (List.range' lo len).all fun j =>
    decide (PTS1 j < 1140000) && POS1 (PTS1 j) == j &&
    (if j == 0 then PTS1 0 == 1 else
      decide (PAR1 j < j) && decide (4 ≤ LAB1 j) && decide (LAB1 j < 8) &&
      LJ (LAB1 j) (PTS1 (PAR1 j)) == PTS1 j)

@[expose] noncomputable def chkT2 (lo len : ℕ) : Bool :=
  (List.range' lo len).all fun j =>
    decide (PTS2 j < 1140000) && POS2 (PTS2 j) == j &&
    (if j == 0 then PTS2 0 == 3 else
      decide (PAR2 j < j) && decide (8 ≤ LAB2 j) && decide (LAB2 j < 12) &&
      LJ (LAB2 j) (PTS2 (PAR2 j)) == PTS2 j)

/-- the deeper letters fix the earlier base points `0` and `1` -/
@[expose] noncomputable def chkFix : Bool :=
  (List.range' 4 8).all (fun l => LJ l 0 == 0) && (List.range' 8 4).all (fun l => LJ l 1 == 1)

end CFSG.LeanEval.Ore.HNK
