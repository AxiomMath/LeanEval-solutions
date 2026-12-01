module

public import LeanEval.Ore.Sporadic.HNE.E4Eng
public import LeanEval.Ore.Sporadic.HNE.E4A0
public import LeanEval.Ore.Sporadic.HNE.E4A1
public import LeanEval.Ore.Sporadic.HNE.Trace

set_option maxRecDepth 100000

/-!
# `C(2B)`: the engine family of the two generators and the central involution
-/

public section

namespace CFSG.LeanEval.Ore.HNE

open Matrix CFSG.Sporadic.HNSchreier CFSG.LeanEval.Ore.HNW CFSG.LeanEval.Ore.HNData CFSG.KC.Ord
  CFSG.KS.SporSch.LyM CFSG.Sporadic.He.Native CFSG.Sporadic.HNSchreier.Native CFSG.KD.OrdHN
  CFSG.Sporadic.LySchreier

/-- the two generators, extended by `1` -/
@[expose] noncomputable def hg4 (i : ℕ) : JH :=
  if i = 0 then hGen 4 0 else if i = 1 then hGen 4 1 else 1

@[expose] noncomputable def Gh (i : ℕ) : ℕ := if i = 0 then Eh0 else if i = 1 then Eh1 else ONE

@[expose] noncomputable def GhI (i : ℕ) : ℕ :=
  if i = 0 then Eh0 else if i = 1 then mul Eh1 (mul Eh1 Eh1) else ONE

theorem PR_Eh0 : PR Eh0 (hGen 4 0) := by
  have := PR_PW PR_Gab PR_GabI (hWord 4 0)
  rw [eng0_ok] at this
  exact this

theorem PR_Eh1 : PR Eh1 (hGen 4 1) := by
  have := PR_PW PR_Gab PR_GabI (hWord 4 1)
  rw [eng1_ok] at this
  exact this

-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0 in
theorem sq0_ok : mul Eh0 Eh0 = ONE := by unfold mul Eh0; decide +kernel

-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0 in
theorem inv1_ok : mul Eh1 (mul Eh1 (mul Eh1 Eh1)) = ONE := by unfold mul Eh1; decide +kernel

theorem PR_Gh (i : ℕ) : PR (Gh i) (hg4 i) := by
  by_cases h0 : i = 0
  · subst h0; simpa [Gh, hg4] using PR_Eh0
  by_cases h1 : i = 1
  · subst h1; simpa [Gh, hg4] using PR_Eh1
  simpa [Gh, hg4, h0, h1] using PR.one

theorem PR_GhI (i : ℕ) : PR (GhI i) (hg4 i)⁻¹ := by
  by_cases h0 : i = 0
  · subst h0
    simp only [GhI, hg4, if_true]
    exact PR_inv_of_check PR_Eh0 PR_Eh0.1 sq0_ok
  by_cases h1 : i = 1
  · subst h1
    simp only [GhI, hg4, if_true, one_ne_zero, if_false]
    have h3 : PR (mul Eh1 (mul Eh1 Eh1)) (hGen 4 1 * (hGen 4 1 * hGen 4 1)) :=
      PR_Eh1.mul (PR_Eh1.mul PR_Eh1)
    exact PR_inv_of_check PR_Eh1 h3.1 (by simpa using inv1_ok)
  simpa [GhI, hg4, h0, h1] using PR.one

/-- the central involution of `C(2B)` (ATLAS word in `h1, h2`) -/
@[expose] def zW : List ℤ := [-1, 2, -1, -2, -1, -2, -1, -2, -2, -1, -2, -1, -2, -1, 2, 1, 2, 2, 1, 2, 2, 1, 2, 1, 2, 2, 2, -1, 2, -1, 2, -1, 2, -1, 2, -1, -2, -1, -2, -2]

end CFSG.LeanEval.Ore.HNE
