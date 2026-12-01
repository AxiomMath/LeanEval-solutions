module

public import LeanEval.Ore.Sporadic.FixKit.HNData
public import LeanEval.Ore.Sporadic.FixKit.Sound
public import LeanEval.Ore.Sporadic.FixKit.PopK21
public import LeanEval.Ore.Sporadic.HNFix.Link
public import LeanEval.Ore.Sporadic.HNFix.Word

/-! Example instance of FixKit: the 1140000-point action of HN. -/

public section

namespace FixKit.HN

open FixKit CFSG.Sporadic.HNSchreier CFSG.Sporadic.HNSchreier.Native Ore.HNFix
  CFSG.KC.YModel.Sch

@[expose] noncomputable def L (l : Nat) : Nat :=
  if l = 0 then M0 else if l = 1 then CFSG.KC.YModel.netRev 21 M0 else if l = 2 then M1
  else CFSG.KC.YModel.netRev 21 M1

theorem chk0 : netChkK 21 1140000 64 raw 0 M0 = true := by decide +kernel
theorem chk1 : netChkK 21 1140000 64 raw 1 M1 = true := by decide +kernel

theorem net_col {c N : Nat} (hc : c < 2) (σ : Equiv.Perm X) (hσ : ∀ i : X, (σ i : Nat) = le32 archBytes (12 + 8 * i + 4 * c))
    (h : netChkK 21 1140000 64 raw c N = true) :
    Good 21 1140000 N ∧ netPerm 21 1140000 N = σ := by
  refine net_sound (by decide) (by decide) σ (fun r => le32 archBytes (12 + 8 * r + 4 * c)) hσ ?_
    (fun r hr1 hr2 b hb => raw_zero hr1 hc (by omega)) h
  intro r hr
  refine ⟨?_, fun b hb => raw_bit hr hc (by omega)⟩
  obtain ⟨h0, h1⟩ := arch_parts.2.2.2 r hr
  have e : 12 + 8 * r + 4 * c = 12 + 8 * r + 4 * 0 ∨ 12 + 8 * r + 4 * c = 12 + 8 * r + 4 := by omega
  rcases e with e | e <;> rw [e] <;> simpa using ‹_›

theorem hL : ∀ l < 4, Good 21 1140000 (L l) ∧ netPerm 21 1140000 (L l) = letter l := by
  have g0 := net_col (c := 0) (by decide) a0 (fun i => by
    have := (arch_eq_parts i i.isLt).1
    simp only [Nat.mul_zero, Nat.add_zero]
    rw [this, ← f0_eq i.isLt, a0_apply]) chk0
  have g1 := net_col (c := 1) (by decide) a1 (fun i => by
    have := (arch_eq_parts i i.isLt).2
    simp only [Nat.mul_one]
    rw [this, ← f1_eq i.isLt, a1_apply]) chk1
  intro l hl
  interval_cases l
  · simpa [L, letter] using g0
  · have h := netRev_sound g0
    simp only [L, letter]
    simp
    exact h
  · simpa [L, letter] using g1
  · have h := netRev_sound g1
    simp only [L, letter]
    simp
    exact h

/-- the HN instance: fixed-point count of a word, all planes at once. -/
theorem fix_sound {w : List Nat} {F : Nat} (h : fixOKK 21 1140000 L 4 w F = true) :
    Nat.card {x : X // wordPerm w x = x} = F :=
  fixOKK_sound (by decide) popOK_K21 letter L hL h

/-- the HN instance, one plane at a time. -/
theorem fixP_sound {w : List Nat} {F : Nat} (h : fixOKP 21 1140000 L 4 w F = true) :
    Nat.card {x : X // wordPerm w x = x} = F :=
  fixOKP_sound (by decide) popOK_K21 letter L hL h

end FixKit.HN
