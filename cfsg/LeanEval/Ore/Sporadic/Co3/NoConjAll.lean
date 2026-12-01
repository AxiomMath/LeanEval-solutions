module

public import LeanEval.Ore.Sporadic.Co3.NonConj
public import LeanEval.Ore.Sporadic.Co3.ClassData

/-!
# Co3: the 42 representatives have pairwise distinct fixed-point vectors, except five pairs
-/

public section

namespace CFSG.LeanEval.Ore.Co3S

/-- The five pairs of classes with equal fixed-point vectors (handled by `noconjOK`). -/
@[expose] def exPairs : List (ℕ × ℕ) := [(5, 6), (11, 12), (24, 25), (26, 27), (28, 29)]

@[expose] def excepted (i j : ℕ) : Bool := decide ((i, j) ∈ exPairs ∨ (j, i) ∈ exPairs)

@[expose] noncomputable def fvs : List (List ℕ) :=
  (List.range 42).map fun i => fixvec (repC (clsWA.getD i []) (clsWB.getD i []))

@[expose] noncomputable def pairsOK : Bool :=
  (List.range 42).all fun i => (List.range 42).all fun j =>
    i == j || excepted i j || fvs.getD i [] != fvs.getD j []

theorem pairsOK_true : pairsOK = true := by
  set_option maxRecDepth 100000 in
  -- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
  set_option maxHeartbeats 0 in
  decide +kernel

theorem fixvec_ne (i j : ℕ) (hi : i < 42) (hj : j < 42) (hij : i ≠ j)
    (hex : excepted i j = false) :
    fixvec (repC (clsWA.getD i []) (clsWB.getD i [])) ≠
      fixvec (repC (clsWA.getD j []) (clsWB.getD j [])) := by
  have h := pairsOK_true
  unfold pairsOK at h
  simp only [List.all_eq_true, List.mem_range, Bool.or_eq_true, beq_iff_eq, bne_iff_ne,
    ne_eq] at h
  rcases h i hi j hj with (h | h) | h
  · exact absurd h hij
  · rw [hex] at h; exact absurd h (by simp)
  · have e1 : fvs.getD i [] = fixvec (repC (clsWA.getD i []) (clsWB.getD i [])) := by
      simp [fvs, List.getD_eq_getElem?_getD, hi]
    have e2 : fvs.getD j [] = fixvec (repC (clsWA.getD j []) (clsWB.getD j [])) := by
      simp [fvs, List.getD_eq_getElem?_getD, hj]
    rw [e1, e2] at h
    exact h

end CFSG.LeanEval.Ore.Co3S
