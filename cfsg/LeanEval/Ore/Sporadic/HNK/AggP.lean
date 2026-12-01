module

public import LeanEval.Ore.Sporadic.HNK.ChkSpec

public section
namespace CFSG.LeanEval.Ore.HNK

abbrev PArch (x : ℕ) : Prop :=
    LJ 0 x = (Ore.HNFix.gN >>> (8 * (12 + 8 * x))) % 4294967296 ∧ LJ 1 x = LJ 0 x ∧
      LJ 2 x = (Ore.HNFix.gN >>> (8 * (12 + 8 * x + 4))) % 4294967296

abbrev PInv (x : ℕ) : Prop :=
    LJ 1 (LJ 0 x) = x ∧ LJ 3 (LJ 2 x) = x ∧ LJ 5 (LJ 4 x) = x ∧
    LJ 7 (LJ 6 x) = x ∧ LJ 9 (LJ 8 x) = x ∧ LJ 11 (LJ 10 x) = x ∧ LJ 0 (LJ 1 x) = x ∧
    LJ 2 (LJ 3 x) = x ∧ LJ 4 (LJ 5 x) = x ∧ LJ 6 (LJ 7 x) = x ∧ LJ 8 (LJ 9 x) = x ∧
    LJ 10 (LJ 11 x) = x

abbrev PT0 (x : ℕ) : Prop :=
    x = 0 ∨ (LJ (LAB0 x) (PAR0 x) = x ∧ (LAB0 x = 0 ∨ LAB0 x = 2 ∨ LAB0 x = 3) ∧
      PAR0 x < 1140000 ∧ iterP PAR0 64 x = 0)

abbrev PW4 (x : ℕ) : Prop :=
    LJ 4 x = wA (wordOf 4) x

abbrev PW6 (x : ℕ) : Prop :=
    LJ 6 x = wA (wordOf 6) x

abbrev PW8 (x : ℕ) : Prop :=
    LJ 8 x = wA (wordOf 8) x

abbrev PW10 (x : ℕ) : Prop :=
    LJ 10 x = wA (wordOf 10) x

abbrev PT1 (x : ℕ) : Prop :=
    PTS1 x < 1140000 ∧ POS1 (PTS1 x) = x ∧ (x = 0 → PTS1 0 = 1) ∧
      (x ≠ 0 → PAR1 x < x ∧ 4 ≤ LAB1 x ∧ LAB1 x < 8 ∧ LJ (LAB1 x) (PTS1 (PAR1 x)) = PTS1 x)

abbrev PT2 (x : ℕ) : Prop :=
    PTS2 x < 1140000 ∧ POS2 (PTS2 x) = x ∧ (x = 0 → PTS2 0 = 3) ∧
      (x ≠ 0 → PAR2 x < x ∧ 8 ≤ LAB2 x ∧ LAB2 x < 12 ∧ LJ (LAB2 x) (PTS2 (PAR2 x)) = PTS2 x)

abbrev PD1 (x : ℕ) : Prop :=
    iterP PAR1 100 x = 0

abbrev PD2 (x : ℕ) : Prop :=
    iterP PAR2 100 x = 0

abbrev PBnd (x : ℕ) : Prop :=
    ∀ l < 12, LJ l x < 1140000

end CFSG.LeanEval.Ore.HNK
