module

public import LeanEval.Ore.Sporadic.HNW.Wit4

/-!
# HN: commutator witnesses for arbitrary representatives with a `2B` involution power

For a class representative `r` (short word in `a`, `b`, `B = b⁻¹`) whose involution power `u = r^(o/2)` lies in `2B`,
the element `E = s⁻¹ (u · s z s⁻¹)^m` conjugates `u` to the central involution `z` of `C(2B) = max4`
(dihedral trick: `u · s z s⁻¹` has odd order `2m+1`), so `E r E⁻¹ ∈ max4`, where it is a commutator
`[x, y]` with `x, y` words in `h1, h2`.  `class_comm` turns the packed identity into `r ∈ commutatorSet JH`.
-/

public section

set_option maxRecDepth 400000

namespace CFSG.LeanEval.Ore.HNW

open CFSG.Sporadic.HNSchreier CFSG.Sporadic.LySchreier CFSG.LeanEval.Ore CFSG.KD.OrdHN

-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0 in
/-- class `4c`: commutator witness via conjugation into `max4` -/
theorem hnwA_4c : evalWord CFSG.LeanEval.Ore.HNData.abg [-2, 1, 2, 1, 2, 1, -2, 1, 2, 1, 2, 1, -2, 1, 2, 1, 2, 1, -2, 1, 2, 1, 2, 1, -2, 1, 2, 1, 2, 1] ∈ commutatorSet JH :=
  class_comm 2 12
    (PR_PW PR_Gab PR_GabI [-2, 1, 2, 1, 2, 1, -2, 1, 2, 1, 2, 1, -2, 1, 2, 1, 2, 1, -2, 1, 2, 1, 2, 1, -2, 1, 2, 1, 2, 1])
    (PR_PW PR_GH4 PR_GIH4 [-1, 2, -1, -2, -1, -2, -1, -2, -2, -1, -2, -1, -2, -1, 2, 1, 2, 2, 1, 2, 2, 1, 2, 1, 2, 2, 2, -1, 2, -1, 2, -1, 2, -1, 2, -1, -2, -1, -2, -2])
    (PR_PW PR_Gab PR_GabI [1, -2, 1, -2, 1, 2, 1, 2, 1, -2, 1])
    (PR_PW PR_Gab PR_GabI [1, 2, 1, -2, 1, -2, 1, 2, 1, 2, 1])
    (PR_PW PR_GH4 PR_GIH4 [2, -1, -2, -2, -1, 2, -1, -2, -2, -1, -2, -1, -2, -2, -1, -2, -2, -1, -2, 1, 2, 1, 2, 1, 2, 1, -2, -1, 2, -1])
    (PR_PW PR_GH4 PR_GIH4 [-1, 2, -1, -2, -1, -2, -2, -1, -2, -2, -1, 2, -1, 2, -1, -2, -1, -2, -1, -2, -2, 1, -2, 1, 2, 2, 1, -2, 1, -2, -1, -2, -1, 2, -1, -2, -2, -1])
    (by decide +kernel) (by decide +kernel)

-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0 in
/-- class `10c`: commutator witness via conjugation into `max4` -/
theorem hnwA_10c : evalWord CFSG.LeanEval.Ore.HNData.abg [-2, 1, -2, 1, -2, 1, -2, 1, -2, 1, 2, 1, -2, 1, -2, 1, -2, 1, -2, 1, -2, 1, 2, 1] ∈ commutatorSet JH :=
  class_comm 5 7
    (PR_PW PR_Gab PR_GabI [-2, 1, -2, 1, -2, 1, -2, 1, -2, 1, 2, 1, -2, 1, -2, 1, -2, 1, -2, 1, -2, 1, 2, 1])
    (PR_PW PR_GH4 PR_GIH4 [-1, 2, -1, -2, -1, -2, -1, -2, -2, -1, -2, -1, -2, -1, 2, 1, 2, 2, 1, 2, 2, 1, 2, 1, 2, 2, 2, -1, 2, -1, 2, -1, 2, -1, 2, -1, -2, -1, -2, -2])
    (PR_PW PR_Gab PR_GabI [1, -2, 1, 2, 1, 2, 1, -2, 1])
    (PR_PW PR_Gab PR_GabI [1, 2, 1, -2, 1, -2, 1, 2, 1])
    (PR_PW PR_GH4 PR_GIH4 [1, 2, 2, 1, 2, 2, 1, 2, 2, 1, 2, 2, 1, 2, 1, -2, 1, 2, 1, 2, 1, 2, 1, 2, 2, 1, 2, 2, 1, -2, 1, -2, 1, 2])
    (PR_PW PR_GH4 PR_GIH4 [-1, 2, -1, -2, -1, 2, -1, -2, -2, 1, 2, 2, 1, 2, 1, -2, 1, -2, 1, 2, 1, 2, 1, 2, 1, 2, -1, -2, -1, 2, -1, -2, -1, -2, -1])
    (by decide +kernel) (by decide +kernel)

-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0 in
/-- class `10d`: commutator witness via conjugation into `max4` -/
theorem hnwA_10d : evalWord CFSG.LeanEval.Ore.HNData.abg [-2, 1, 2, 1, 2, 1, -2, 1, 2, 1, 2, 1] ∈ commutatorSet JH :=
  class_comm 5 5
    (PR_PW PR_Gab PR_GabI [-2, 1, 2, 1, 2, 1, -2, 1, 2, 1, 2, 1])
    (PR_PW PR_GH4 PR_GIH4 [-1, 2, -1, -2, -1, -2, -1, -2, -2, -1, -2, -1, -2, -1, 2, 1, 2, 2, 1, 2, 2, 1, 2, 1, 2, 2, 2, -1, 2, -1, 2, -1, 2, -1, 2, -1, -2, -1, -2, -2])
    (PR_PW PR_Gab PR_GabI [1, -2, 1, 2, 1, 2])
    (PR_PW PR_Gab PR_GabI [-2, 1, -2, 1, 2, 1])
    (PR_PW PR_GH4 PR_GIH4 [1, -2, 1, 2, 1, -2, 1, -2, 1, -2, 1, -2, 1, 2, 2, -1, -2, -1, -2, -1, -2, 1, 2, 1, 2, 2, 1, -2, 1, -2, 1, -2, 1, 2, 1, 2])
    (PR_PW PR_GH4 PR_GIH4 [-2, -2, -1, -2, -1, -2, -1, 2, -1, -2, -1, 2, -1, 2, -1, -2, -2, -1, -2, -1, 2, -1, -2, -2, -1, 2, -1, 2, -1, -2, -1, -2])
    (by decide +kernel) (by decide +kernel)

-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0 in
/-- class `10e`: commutator witness via conjugation into `max4` -/
theorem hnwA_10e : evalWord CFSG.LeanEval.Ore.HNData.abg [-2, 1, 2, 1, 2, 1, -2, 1, 2, 1, 2, 1, -2, 1, 2, 1, 2, 1, -2, 1, 2, 1, 2, 1, -2, 1, 2, 1, 2, 1, -2, 1, 2, 1, 2, 1] ∈ commutatorSet JH :=
  class_comm 5 5
    (PR_PW PR_Gab PR_GabI [-2, 1, 2, 1, 2, 1, -2, 1, 2, 1, 2, 1, -2, 1, 2, 1, 2, 1, -2, 1, 2, 1, 2, 1, -2, 1, 2, 1, 2, 1, -2, 1, 2, 1, 2, 1])
    (PR_PW PR_GH4 PR_GIH4 [-1, 2, -1, -2, -1, -2, -1, -2, -2, -1, -2, -1, -2, -1, 2, 1, 2, 2, 1, 2, 2, 1, 2, 1, 2, 2, 2, -1, 2, -1, 2, -1, 2, -1, 2, -1, -2, -1, -2, -2])
    (PR_PW PR_Gab PR_GabI [1, -2, 1, -2, 1, 2, 1, -2, 1, 2, 1, 2])
    (PR_PW PR_Gab PR_GabI [-2, 1, -2, 1, 2, 1, -2, 1, 2, 1, 2, 1])
    (PR_PW PR_GH4 PR_GIH4 [-1, -2, -1, -2, -1, 2, -1, 2, -1, 2, -1, -2, -2, -1, 2, -1, 2, -1, -2, -1, 2, -1, -2, -1, -2])
    (PR_PW PR_GH4 PR_GIH4 [2, 1, 2, 1, -2, -2, -1, -2, -2, -1, -2, -2, -1, -2, 1, 2, 1, 2, 1, 2, 2, 1, 2, 1, 2, 1, -2, 1])
    (by decide +kernel) (by decide +kernel)

-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0 in
/-- class `10g`: commutator witness via conjugation into `max4` -/
theorem hnwA_10g : evalWord CFSG.LeanEval.Ore.HNData.abg [-2, 1, -2, 1, -2, 1, -2, 1, -2, 1, -2, 1, -2, 1, 2, 1, -2, 1, -2, 1, -2, 1, 2, 1] ∈ commutatorSet JH :=
  class_comm 5 7
    (PR_PW PR_Gab PR_GabI [-2, 1, -2, 1, -2, 1, -2, 1, -2, 1, -2, 1, -2, 1, 2, 1, -2, 1, -2, 1, -2, 1, 2, 1])
    (PR_PW PR_GH4 PR_GIH4 [-1, 2, -1, -2, -1, -2, -1, -2, -2, -1, -2, -1, -2, -1, 2, 1, 2, 2, 1, 2, 2, 1, 2, 1, 2, 2, 2, -1, 2, -1, 2, -1, 2, -1, 2, -1, -2, -1, -2, -2])
    (PR_PW PR_Gab PR_GabI [-2, 1, -2, 1, 2, 1, -2, 1, 2, 1])
    (PR_PW PR_Gab PR_GabI [1, -2, 1, 2, 1, -2, 1, 2, 1, 2])
    (PR_PW PR_GH4 PR_GIH4 [1, 2, 2, 1, 2, 1, 2, 2, 2, 2, 1, 2, 1, 2, 1, 2, 2, 1, -2, 1, 2, 2, 1, 2])
    (PR_PW PR_GH4 PR_GIH4 [1, 2, 1, -2, 1, -2, 1, 2, 1, -2, 1, -2, 1, -2, 1, 1, -2, 1, 2, 1, 2, 2, 1, 2, 2, 1, -2, 1, 2, 1, 2, 2, 1, -2, 1])
    (by decide +kernel) (by decide +kernel)

-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0 in
/-- class `10h`: commutator witness via conjugation into `max4` -/
theorem hnwA_10h : evalWord CFSG.LeanEval.Ore.HNData.abg [-2, 1, -2, 1, -2, 1, -2, 1, -2, 1, -2, 1, -2, 1, 2, 1, -2, 1, -2, 1, -2, 1, 2, 1, -2, 1, -2, 1, -2, 1, -2, 1, -2, 1, -2, 1, -2, 1, 2, 1, -2, 1, -2, 1, -2, 1, 2, 1, -2, 1, -2, 1, -2, 1, -2, 1, -2, 1, -2, 1, -2, 1, 2, 1, -2, 1, -2, 1, -2, 1, 2, 1] ∈ commutatorSet JH :=
  class_comm 5 10
    (PR_PW PR_Gab PR_GabI [-2, 1, -2, 1, -2, 1, -2, 1, -2, 1, -2, 1, -2, 1, 2, 1, -2, 1, -2, 1, -2, 1, 2, 1, -2, 1, -2, 1, -2, 1, -2, 1, -2, 1, -2, 1, -2, 1, 2, 1, -2, 1, -2, 1, -2, 1, 2, 1, -2, 1, -2, 1, -2, 1, -2, 1, -2, 1, -2, 1, -2, 1, 2, 1, -2, 1, -2, 1, -2, 1, 2, 1])
    (PR_PW PR_GH4 PR_GIH4 [-1, 2, -1, -2, -1, -2, -1, -2, -2, -1, -2, -1, -2, -1, 2, 1, 2, 2, 1, 2, 2, 1, 2, 1, 2, 2, 2, -1, 2, -1, 2, -1, 2, -1, 2, -1, -2, -1, -2, -2])
    (PR_PW PR_Gab PR_GabI [1, 2, 1, -2, 1, 2, 1, -2])
    (PR_PW PR_Gab PR_GabI [2, 1, -2, 1, 2, 1, -2, 1])
    (PR_PW PR_GH4 PR_GIH4 [2, -1, -2, -1, 2, 2, 1, -2, 1, -2, 1, -2, 1, -2, 1, -2, 1, 2, 1, 2, 2, -1, -2, -2, -1, -2, -2])
    (PR_PW PR_GH4 PR_GIH4 [-1, -2, -1, -2, -1, 2, -1, 2, -1, -2, -1, -2, -1, 2, -1, 2, -1, 2, 2, 1, 2, 1, 2, 1, 2, 2, 1, 2, 2, 1, 2, 2])
    (by decide +kernel) (by decide +kernel)

-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0 in
/-- class `12c`: commutator witness via conjugation into `max4` -/
theorem hnwA_12c : evalWord CFSG.LeanEval.Ore.HNData.abg [-2, 1, -2, 1, 2, 1, 2, 1, 2, 1, 2, 1, 2, 1] ∈ commutatorSet JH :=
  class_comm 6 10
    (PR_PW PR_Gab PR_GabI [-2, 1, -2, 1, 2, 1, 2, 1, 2, 1, 2, 1, 2, 1])
    (PR_PW PR_GH4 PR_GIH4 [-1, 2, -1, -2, -1, -2, -1, -2, -2, -1, -2, -1, -2, -1, 2, 1, 2, 2, 1, 2, 2, 1, 2, 1, 2, 2, 2, -1, 2, -1, 2, -1, 2, -1, 2, -1, -2, -1, -2, -2])
    (PR_PW PR_Gab PR_GabI [1, -2, 1, -2, 1, -2, 1])
    (PR_PW PR_Gab PR_GabI [1, 2, 1, 2, 1, 2, 1])
    (PR_PW PR_GH4 PR_GIH4 [-1, 2, -1, 2, 1, -2, 1, -2, 1, 2, 1, -2, 1, 2, 1, 2, 1, 2, 1, -2, 1, -2, -1, -2, -1, -2, -1, -2, -2])
    (PR_PW PR_GH4 PR_GIH4 [2, -1, 2, 1, -2, 1, -2, 1, -2, 1, -2, 1, -2, 1, 2, 1, 2, 1, 2, 1, 2, 1, 2, 2, -1, -2, -2, -1, 2, -1, -2, -2, -1, -2, -1, -2, -2])
    (by decide +kernel) (by decide +kernel)

-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0 in
/-- class `20a`: commutator witness via conjugation into `max4` -/
theorem hnwA_20a : evalWord CFSG.LeanEval.Ore.HNData.abg [-2, 1, 2, 1, 2, 1, 2, 1, 2, 1, 2, 1] ∈ commutatorSet JH :=
  class_comm 10 12
    (PR_PW PR_Gab PR_GabI [-2, 1, 2, 1, 2, 1, 2, 1, 2, 1, 2, 1])
    (PR_PW PR_GH4 PR_GIH4 [-1, 2, -1, -2, -1, -2, -1, -2, -2, -1, -2, -1, -2, -1, 2, 1, 2, 2, 1, 2, 2, 1, 2, 1, 2, 2, 2, -1, 2, -1, 2, -1, 2, -1, 2, -1, -2, -1, -2, -2])
    (PR_PW PR_Gab PR_GabI [2, 1, -2, 1, -2, 1, 2, 1])
    (PR_PW PR_Gab PR_GabI [1, -2, 1, 2, 1, 2, 1, -2])
    (PR_PW PR_GH4 PR_GIH4 [1, 2, 1, 2, 1, 2, 1, -2, -2, -1, -2, -1, 2, -1, -2, -2, -1, -2, -1, -2, -1, 2, 2, 1, 2, 1, -2, 1, 2, 1])
    (PR_PW PR_GH4 PR_GIH4 [2, 1, 2, 1, 2, 2, 1, 2, 1, 2, 1, -2, 1, 2, -1, 2, -1, -2, -1, -2, -1, 2, -1, -2, 1, -2, 1, 2, 1, 2, 1, -2, 1, 2, 1, 2, 1, -2, 1, 2])
    (by decide +kernel) (by decide +kernel)

-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0 in
/-- class `20b`: commutator witness via conjugation into `max4` -/
theorem hnwA_20b : evalWord CFSG.LeanEval.Ore.HNData.abg [-2, 1, 2, 1, 2, 1, 2, 1, 2, 1, 2, 1, -2, 1, 2, 1, 2, 1, 2, 1, 2, 1, 2, 1, -2, 1, 2, 1, 2, 1, 2, 1, 2, 1, 2, 1] ∈ commutatorSet JH :=
  class_comm 10 7
    (PR_PW PR_Gab PR_GabI [-2, 1, 2, 1, 2, 1, 2, 1, 2, 1, 2, 1, -2, 1, 2, 1, 2, 1, 2, 1, 2, 1, 2, 1, -2, 1, 2, 1, 2, 1, 2, 1, 2, 1, 2, 1])
    (PR_PW PR_GH4 PR_GIH4 [-1, 2, -1, -2, -1, -2, -1, -2, -2, -1, -2, -1, -2, -1, 2, 1, 2, 2, 1, 2, 2, 1, 2, 1, 2, 2, 2, -1, 2, -1, 2, -1, 2, -1, 2, -1, -2, -1, -2, -2])
    (PR_PW PR_Gab PR_GabI [1, -2, 1, 2, 1, 2, 1, 2, 1, -2, 1, 2, 1])
    (PR_PW PR_Gab PR_GabI [1, -2, 1, 2, 1, -2, 1, -2, 1, -2, 1, 2, 1])
    (PR_PW PR_GH4 PR_GIH4 [-2, 1, 2, 1, -2, 1, 2, 1, 2, 2, 1, 2, 1, -2, 1, -2, 1, 2, 1, 2, 2, 1, 2, 2, 1, -2, 1, 2, 1, 2, 1, 2, 1, -2])
    (PR_PW PR_GH4 PR_GIH4 [-1, 2, -1, -2, -1, -2, -1, -2, -1, 2, -1, 2, -1, 2, 2, 1, 2, 1, 2, 1, -2, 1, 2, 2, 1, 2])
    (by decide +kernel) (by decide +kernel)

-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0 in
/-- class `20d`: commutator witness via conjugation into `max4` -/
theorem hnwA_20d : evalWord CFSG.LeanEval.Ore.HNData.abg [-2, 1, 2, 1, 2, 1] ∈ commutatorSet JH :=
  class_comm 10 12
    (PR_PW PR_Gab PR_GabI [-2, 1, 2, 1, 2, 1])
    (PR_PW PR_GH4 PR_GIH4 [-1, 2, -1, -2, -1, -2, -1, -2, -2, -1, -2, -1, -2, -1, 2, 1, 2, 2, 1, 2, 2, 1, 2, 1, 2, 2, 2, -1, 2, -1, 2, -1, 2, -1, 2, -1, -2, -1, -2, -2])
    (PR_PW PR_Gab PR_GabI [2, 1])
    (PR_PW PR_Gab PR_GabI [1, -2])
    (PR_PW PR_GH4 PR_GIH4 [2, 1, 2, 2, 1, 2, 2, 2, -1, 2, -1, -2, -2, -1, 2, -1, -2, -1, -2, -1, -2, -1, -2, -1, -2, 1, -2])
    (PR_PW PR_GH4 PR_GIH4 [2, -1, -2, -1, 2, 2, 1, 2, -1, -2, -2, -1, -2, -1, 2, -1, -2, -2, -1, -2, -1, -2, -1, -2, -1, -2, -1, -2, -2, -1])
    (by decide +kernel) (by decide +kernel)

-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0 in
/-- class `20e`: commutator witness via conjugation into `max4` -/
theorem hnwA_20e : evalWord CFSG.LeanEval.Ore.HNData.abg [-2, 1, 2, 1, 2, 1, -2, 1, 2, 1, 2, 1, -2, 1, 2, 1, 2, 1] ∈ commutatorSet JH :=
  class_comm 10 12
    (PR_PW PR_Gab PR_GabI [-2, 1, 2, 1, 2, 1, -2, 1, 2, 1, 2, 1, -2, 1, 2, 1, 2, 1])
    (PR_PW PR_GH4 PR_GIH4 [-1, 2, -1, -2, -1, -2, -1, -2, -2, -1, -2, -1, -2, -1, 2, 1, 2, 2, 1, 2, 2, 1, 2, 1, 2, 2, 2, -1, 2, -1, 2, -1, 2, -1, 2, -1, -2, -1, -2, -2])
    (PR_PW PR_Gab PR_GabI [2, 1, -2, 1, 2])
    (PR_PW PR_Gab PR_GabI [-2, 1, 2, 1, -2])
    (PR_PW PR_GH4 PR_GIH4 [2, -1, -2, -2, -2, -1, -2, -1, -2, -1, 2, -1, -2, -1, 2, -1, 2, -1, -2, -2, -1, 2, 2, 1, -2, 1, 2, 2, 1, 2, 2, 1, -2, 1, 2])
    (PR_PW PR_GH4 PR_GIH4 [-2, -1, -2, -1, -2, -1, -2, -2, -1, -2, -1, -2, -1, 2, -1, 2, -1, -2, -2, -1, -2, -1, -2, -1, -2, -1, 2, -1, 2, -1, -2, -1, -2, -2, -1, 2, 2, 1, -2, 1])
    (by decide +kernel) (by decide +kernel)

-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0 in
/-- class `30b`: commutator witness via conjugation into `max4` -/
theorem hnwA_30b : evalWord CFSG.LeanEval.Ore.HNData.abg [-2, 1, -2, 1, 2, 1, -2, 1, -2, 1, 2, 1, 2, 1, -2, 1, -2, 1, 2, 1, 2, 1, -2, 1, -2, 1, 2, 1, 2, 1] ∈ commutatorSet JH :=
  class_comm 15 10
    (PR_PW PR_Gab PR_GabI [-2, 1, -2, 1, 2, 1, -2, 1, -2, 1, 2, 1, 2, 1, -2, 1, -2, 1, 2, 1, 2, 1, -2, 1, -2, 1, 2, 1, 2, 1])
    (PR_PW PR_GH4 PR_GIH4 [-1, 2, -1, -2, -1, -2, -1, -2, -2, -1, -2, -1, -2, -1, 2, 1, 2, 2, 1, 2, 2, 1, 2, 1, 2, 2, 2, -1, 2, -1, 2, -1, 2, -1, 2, -1, -2, -1, -2, -2])
    (PR_PW PR_Gab PR_GabI [-2, 1, -2, 1, 2, 1, -2, 1, -2, 1, -2, 1])
    (PR_PW PR_Gab PR_GabI [1, 2, 1, 2, 1, 2, 1, -2, 1, 2, 1, 2])
    (PR_PW PR_GH4 PR_GIH4 [-2, -1, 2, -1, -2, -2, -1, 2, -1, 2, -1, -2, -1, -2, -2, 1, 2, 1, 2, 1, -2, 1, -2, 1, 2, 1, 2, 1, 2, 1, -2])
    (PR_PW PR_GH4 PR_GIH4 [2, -1, -2, -2, -2, -1, -2, -1, -2, -1, 2, -1, -2, -1, 2, -1, 2, -1, 2, -1, -2, -1, 2, -1, 2, -1, -2, -2, -1, 2, -1, -2, -2, -1, -2, -2, -1, -2])
    (by decide +kernel) (by decide +kernel)

-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0 in
/-- class `30c`: commutator witness via conjugation into `max4` -/
theorem hnwA_30c : evalWord CFSG.LeanEval.Ore.HNData.abg [-2, 1, -2, 1, 2, 1, -2, 1, -2, 1, 2, 1, 2, 1, -2, 1, -2, 1, 2, 1, 2, 1, -2, 1, -2, 1, 2, 1, 2, 1, -2, 1, -2, 1, 2, 1, -2, 1, -2, 1, 2, 1, 2, 1, -2, 1, -2, 1, 2, 1, 2, 1, -2, 1, -2, 1, 2, 1, 2, 1, -2, 1, -2, 1, 2, 1, -2, 1, -2, 1, 2, 1, 2, 1, -2, 1, -2, 1, 2, 1, 2, 1, -2, 1, -2, 1, 2, 1, 2, 1, -2, 1, -2, 1, 2, 1, -2, 1, -2, 1, 2, 1, 2, 1, -2, 1, -2, 1, 2, 1, 2, 1, -2, 1, -2, 1, 2, 1, 2, 1, -2, 1, -2, 1, 2, 1, -2, 1, -2, 1, 2, 1, 2, 1, -2, 1, -2, 1, 2, 1, 2, 1, -2, 1, -2, 1, 2, 1, 2, 1, -2, 1, -2, 1, 2, 1, -2, 1, -2, 1, 2, 1, 2, 1, -2, 1, -2, 1, 2, 1, 2, 1, -2, 1, -2, 1, 2, 1, 2, 1, -2, 1, -2, 1, 2, 1, -2, 1, -2, 1, 2, 1, 2, 1, -2, 1, -2, 1, 2, 1, 2, 1, -2, 1, -2, 1, 2, 1, 2, 1] ∈ commutatorSet JH :=
  class_comm 15 3
    (PR_PW PR_Gab PR_GabI [-2, 1, -2, 1, 2, 1, -2, 1, -2, 1, 2, 1, 2, 1, -2, 1, -2, 1, 2, 1, 2, 1, -2, 1, -2, 1, 2, 1, 2, 1, -2, 1, -2, 1, 2, 1, -2, 1, -2, 1, 2, 1, 2, 1, -2, 1, -2, 1, 2, 1, 2, 1, -2, 1, -2, 1, 2, 1, 2, 1, -2, 1, -2, 1, 2, 1, -2, 1, -2, 1, 2, 1, 2, 1, -2, 1, -2, 1, 2, 1, 2, 1, -2, 1, -2, 1, 2, 1, 2, 1, -2, 1, -2, 1, 2, 1, -2, 1, -2, 1, 2, 1, 2, 1, -2, 1, -2, 1, 2, 1, 2, 1, -2, 1, -2, 1, 2, 1, 2, 1, -2, 1, -2, 1, 2, 1, -2, 1, -2, 1, 2, 1, 2, 1, -2, 1, -2, 1, 2, 1, 2, 1, -2, 1, -2, 1, 2, 1, 2, 1, -2, 1, -2, 1, 2, 1, -2, 1, -2, 1, 2, 1, 2, 1, -2, 1, -2, 1, 2, 1, 2, 1, -2, 1, -2, 1, 2, 1, 2, 1, -2, 1, -2, 1, 2, 1, -2, 1, -2, 1, 2, 1, 2, 1, -2, 1, -2, 1, 2, 1, 2, 1, -2, 1, -2, 1, 2, 1, 2, 1])
    (PR_PW PR_GH4 PR_GIH4 [-1, 2, -1, -2, -1, -2, -1, -2, -2, -1, -2, -1, -2, -1, 2, 1, 2, 2, 1, 2, 2, 1, 2, 1, 2, 2, 2, -1, 2, -1, 2, -1, 2, -1, 2, -1, -2, -1, -2, -2])
    (PR_PW PR_Gab PR_GabI [1, -2, 1, -2, 1, 2, 1])
    (PR_PW PR_Gab PR_GabI [1, -2, 1, 2, 1, 2, 1])
    (PR_PW PR_GH4 PR_GIH4 [2, -1, -2, -1, -2, -1, -2, -1, 2, 1, 2, 2, 1, 2, 2, 1, -2, 1, 2, 1, 2, 2, 1, -2, -2, 1, 2, 1, 2, 2, 1, -2, 1, 2, 1, 2])
    (PR_PW PR_GH4 PR_GIH4 [-2, -2, -1, 2, -1, -2, -2, -1, -2, -2, -1, -2, -2, -1])
    (by decide +kernel) (by decide +kernel)

end CFSG.LeanEval.Ore.HNW
