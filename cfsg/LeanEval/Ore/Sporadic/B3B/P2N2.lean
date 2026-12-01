module

public import LeanEval.Ore.Sporadic.B3B.P2N
public import LeanEval.Ore.Sporadic.B3B.Cls2

/-!
# B3B model: `NM` classification check for the Sylow-2 elements (soundness lemma `ncls_of_check`)

`nclsCheck k`: element `k` of the table commutes with `JMN[pjt k]` (if `pjt k < 54`), else conjugates to the
representative `prid k` via the word `PUW[pup k]`.
-/

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

public section

namespace CFSG.LeanEval.Ore.B3B.H3a

open scoped Matrix

theorem jfactsN : ∀ t < 54, nmul (JMN.getD t []) (nword (JWS.getD t [])) =
    nmul (nword (JWS.getD t [])) (REPN.getD 0 []) := by decide +kernel

theorem REPN_eq : ∀ r < 3, toM (REPN.getD (r + 1) []) = repM r := by decide +kernel
theorem REPN0_eq : toM (REPN.getD 0 []) = j0M := by decide +kernel

@[expose] def nclsCheck (k : ℕ) : Bool :=
  if pjt k < 54 then
    decide (nmul (nOf (pcode k)) (JMN.getD (pjt k) []) = nmul (JMN.getD (pjt k) []) (nOf (pcode k)))
  else Nat.blt (prid k) 3 &&
    decide (nmul (nOf (pcode k)) (nword (PUW.getD (pup k) [])) =
      nmul (nword (PUW.getD (pup k) [])) (REPN.getD (prid k + 1) []))

theorem ncls_of_check {p : S} {k : ℕ} (hp : ((p : G8) : Mat8) = mOf (pcode k)) (h : nclsCheck k = true) :
    (pjt k < 54 → Covered ⟨0, p⟩) ∧ (¬ pjt k < 54 → ∃ r < 3, ∃ m : Mod, m * ⟨0, p⟩ * m⁻¹ = ⟨0, repS r⟩) := by
  unfold nclsCheck at h
  refine ⟨fun hj => ?_, fun hj => ?_⟩
  · rw [if_pos hj] at h
    have h' := of_decide_eq_true h
    refine covered_of_comm (B := JWS.getD (pjt k) []) (Jm := toM (JMN.getD (pjt k) [])) ?_ ?_
    · rw [← toM_nword, ← toM_nmul, jfactsN _ hj, toM_nmul, REPN0_eq, j0M_eq]
    · rw [hp, ← toM_nOf, ← toM_nmul, ← toM_nmul, h']
  · rw [if_neg hj] at h
    simp only [Bool.and_eq_true, Nat.blt_eq, decide_eq_true_eq] at h
    refine ⟨prid k, h.1, resid_of (B := PUW.getD (pup k) []) ?_⟩
    rw [hp, ← toM_nOf, ← toM_nword, ← toM_nmul, h.2, toM_nmul, REPN_eq _ h.1, repM_eq]

end CFSG.LeanEval.Ore.B3B.H3a
