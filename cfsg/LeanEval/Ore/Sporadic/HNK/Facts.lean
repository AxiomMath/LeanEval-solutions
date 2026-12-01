module

public import LeanEval.Ore.Sporadic.HNK.Defs2

/-!
# HN chain: the kernel-checked facts, as a proposition `Facts`
-/

public section

namespace CFSG.LeanEval.Ore.HNK

/-- everything the kernel checks (`Chk/*.lean`) assert about the tables -/
structure Facts : Prop where
  arch : ∀ x < 1140000, LJ 0 x = (Ore.HNFix.gN >>> (8 * (12 + 8 * x))) % 4294967296 ∧
    LJ 1 x = LJ 0 x ∧ LJ 2 x = (Ore.HNFix.gN >>> (8 * (12 + 8 * x + 4))) % 4294967296
  inv : ∀ x < 1140000, LJ 1 (LJ 0 x) = x ∧ LJ 3 (LJ 2 x) = x ∧ LJ 5 (LJ 4 x) = x ∧
    LJ 7 (LJ 6 x) = x ∧ LJ 9 (LJ 8 x) = x ∧ LJ 11 (LJ 10 x) = x ∧ LJ 0 (LJ 1 x) = x ∧
    LJ 2 (LJ 3 x) = x ∧ LJ 4 (LJ 5 x) = x ∧ LJ 6 (LJ 7 x) = x ∧ LJ 8 (LJ 9 x) = x ∧
    LJ 10 (LJ 11 x) = x
  word : ∀ l, (l = 4 ∨ l = 6 ∨ l = 8 ∨ l = 10) → ∀ x < 1140000, LJ l x = wA (wordOf l) x
  t0 : ∀ k < 1140000, k = 0 ∨ (LJ (LAB0 k) (PAR0 k) = k ∧
    (LAB0 k = 0 ∨ LAB0 k = 2 ∨ LAB0 k = 3) ∧ PAR0 k < 1140000 ∧ iterP PAR0 64 k = 0)
  t1 : ∀ j < 362880, PTS1 j < 1140000 ∧ POS1 (PTS1 j) = j ∧
    (j = 0 → PTS1 0 = 1) ∧ (j ≠ 0 → PAR1 j < j ∧ 4 ≤ LAB1 j ∧ LAB1 j < 8 ∧
      LJ (LAB1 j) (PTS1 (PAR1 j)) = PTS1 j)
  t2 : ∀ j < 660, PTS2 j < 1140000 ∧ POS2 (PTS2 j) = j ∧
    (j = 0 → PTS2 0 = 3) ∧ (j ≠ 0 → PAR2 j < j ∧ 8 ≤ LAB2 j ∧ LAB2 j < 12 ∧
      LJ (LAB2 j) (PTS2 (PAR2 j)) = PTS2 j)
  bnd : ∀ l < 12, ∀ x < 1140000, LJ l x < 1140000
  d1 : ∀ j < 362880, iterP PAR1 100 j = 0
  d2 : ∀ j < 660, iterP PAR2 100 j = 0
  fix0 : ∀ l, 4 ≤ l → l < 12 → LJ l 0 = 0
  fix1 : ∀ l, 8 ≤ l → l < 12 → LJ l 1 = 1

end CFSG.LeanEval.Ore.HNK
