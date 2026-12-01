module

public import LeanEval.Ore.Sporadic.M3B.OrderA.Blocks
public import Mathlib.Data.List.GetD

/-!
# M-3B P9: soundness of `goS` and `runChunks`
-/

public section

namespace CFSG.LeanEval.Ore.M3B

open CFSG.LeanEval.Ore.Sporadic

variable {D p d : ℕ} [NeZero p]

/-- the invariant relating a state to the list of vectors it stores -/
@[expose] def Inv (D p d : ℕ) (m : ℕ) (A : ℕ → Matrix (Fin d) (Fin d) (ZMod p)) (S : St)
    (ks : List (Fin d → ZMod p)) : Prop :=
  ks.length = S.2.2.2 ∧
  (∀ q, q < S.2.2.2 → vecAt (D ^ d) S.1 S.2.1 S.2.2.2 q = cV D (ks.getD q 0)) ∧
  S.2.1 < (D ^ d) ^ (S.2.2.2 % 256) ∧
  (∀ i, mtest S.2.2.1 i = true ↔ ∃ v ∈ ks, ixN D p d (cV D v) = i) ∧ ks.Nodup ∧
  (∀ k, k < S.2.2.2 → 0 < k → ∃ l < m, ∃ q < k, ks.getD k 0 = (A l).mulVec (ks.getD q 0))

theorem goS_spec (hp : p ≤ D) (hD : d * (p * p) < D) (m : ℕ) (letM : List ℕ)
    (A : ℕ → Matrix (Fin d) (Fin d) (ZMod p))
    (hlet : ∀ l < m, letM.getD l 0 = cM D (A l)) :
    ∀ (c X : ℕ) (S S' : St) (ks : List (Fin d → ZMod p)), Inv D p d m A S ks →
      goS D p d letM m c X S = some S' →
      ∃ ks' : List (Fin d → ZMod p), Inv D p d m A S' ks' ∧ ks'.length = ks.length + c ∧
        ks'.take ks.length = ks := by
  have hD0 : 0 < D := lt_of_le_of_lt (Nat.zero_le _) hD
  intro c
  induction c with
  | zero =>
    intro X S S' ks hinv hS
    simp only [goS, Option.some.injEq] at hS
    subst hS
    exact ⟨ks, hinv, by simp, by simp⟩
  | succ c ih =>
    intro X S S' ks hinv hS
    obtain ⟨Wf, cur, Mb, n⟩ := S
    obtain ⟨hl, hI, hcur, hM, hnd, htree⟩ := hinv
    simp only at hl hI hcur hM htree
    unfold goS at hS
    by_cases h1 : parOf X < n ∧ labOf X < m
    swap
    · rw [if_neg h1] at hS; exact absurd hS (by simp)
    by_cases h2 : mtest Mb (ixN D p d (newVec D p d letM Wf cur n X)) = true
    · rw [if_pos h1, if_pos h2] at hS; exact absurd hS (by simp)
    · rw [if_pos h1, if_neg h2] at hS
      obtain ⟨hq, hlab⟩ := h1
      set q := parOf X with hqdef
      set l := labOf X with hldef
      have hqk : q < ks.length := by omega
      have hnewv : newVec D p d letM Wf cur n X = cV D ((A l).mulVec (ks.getD q 0)) := by
        unfold newVec
        rw [← hqdef, ← hldef, hI q hq, hlet l hlab, mvr_spec D hp hD]
      set w := (A l).mulVec (ks.getD q 0) with hwdef
      rw [hnewv] at h2 hS
      have hnotin : w ∉ ks := by
        intro hw
        apply h2
        exact (hM _).2 ⟨w, hw, rfl⟩
      have hupd := upd_vecAt (P := D ^ d) (pow_pos hD0 d) Wf cur n (cV D w) hcur (cV_lt D hp hD0 w)
      have hinv' : Inv D p d m A ((upd (D ^ d) Wf cur n (cV D w)).1, (upd (D ^ d) Wf cur n (cV D w)).2,
          mset Mb (ixN D p d (cV D w)), n + 1) (ks ++ [w]) := by
        refine ⟨by simp [hl], ?_, hupd.2.2, ?_, ?_, ?_⟩
        · intro q' hq'
          simp only at hq'
          by_cases hqn : q' < n
          · simp only
            rw [hupd.1 q' hqn, hI q' hqn, List.getD_append _ _ _ _ (by omega)]
          · have : q' = n := by omega
            subst this
            simp only
            rw [hupd.2.1, List.getD_append_right _ _ _ _ (by omega)]
            simp [hl]
        · intro i
          simp only
          rw [mtest_mset Mb _ i]
          constructor
          · intro hi
            rcases Bool.or_eq_true_iff.1 hi with hi | hi
            · obtain ⟨v, hv, e⟩ := (hM i).1 hi
              exact ⟨v, List.mem_append_left _ hv, e⟩
            · have : ixN D p d (cV D w) = i := by simpa using hi
              exact ⟨w, by simp, this⟩
          · rintro ⟨v, hv, e⟩
            rcases List.mem_append.1 hv with hv | hv
            · exact Bool.or_eq_true_iff.2 (Or.inl ((hM i).2 ⟨v, hv, e⟩))
            · have : v = w := by simpa using hv
              subst this
              exact Bool.or_eq_true_iff.2 (Or.inr (by simpa using e))
        · exact List.nodup_append.2 ⟨hnd, List.nodup_singleton _, by
            intro a ha b hb; rw [List.mem_singleton] at hb; subst hb; intro e; subst e
            exact hnotin ha⟩
        · intro k hk hk0
          simp only at hk
          by_cases hkn : k < n
          · obtain ⟨l', hl', q', hq', e⟩ := htree k hkn hk0
            refine ⟨l', hl', q', hq', ?_⟩
            have e1 : (ks ++ [w]).getD k 0 = ks.getD k 0 := List.getD_append _ _ _ _ (by omega)
            have e2 : (ks ++ [w]).getD q' 0 = ks.getD q' 0 := List.getD_append _ _ _ _ (by omega)
            rw [e1, e2]
            exact e
          · have hkn' : k = n := by omega
            subst hkn'
            refine ⟨l, hlab, q, hq, ?_⟩
            have e1 : (ks ++ [w]).getD k 0 = w := by
              rw [List.getD_append_right _ _ _ _ (by omega)]; simp [hl]
            have e2 : (ks ++ [w]).getD q 0 = ks.getD q 0 := List.getD_append _ _ _ _ (by omega)
            rw [e1, e2]
      obtain ⟨ks', hinv2, hlen, htake⟩ := ih (X / 2 ^ 20) _ S' (ks ++ [w]) hinv' hS
      refine ⟨ks', hinv2, by simp at hlen ⊢; omega, ?_⟩
      have h3 : (ks'.take (ks.length + 1)).take ks.length = ks'.take ks.length := by
        rw [List.take_take]; congr 1; omega
      have : ks'.take (ks.length + 1) = ks ++ [w] := by simpa using htake
      rw [← h3, this, List.take_append_of_le_length (by omega)]
      simp

theorem runChunks_spec (hp : p ≤ D) (hD : d * (p * p) < D) (m : ℕ) (letM : List ℕ)
    (A : ℕ → Matrix (Fin d) (Fin d) (ZMod p))
    (hlet : ∀ l < m, letM.getD l 0 = cM D (A l)) :
    ∀ (chunks : List (ℕ × ℕ × Option St)) (S S' : St) (ks : List (Fin d → ZMod p)),
      Inv D p d m A S ks → runChunks D p d letM m chunks S = some S' →
      ∃ ks' : List (Fin d → ZMod p), Inv D p d m A S' ks' ∧
        ks'.length = ks.length + (chunks.map (·.1)).sum ∧ ks'.take ks.length = ks
  | [], S, S', ks, hinv, h => by
    simp only [runChunks, Option.some.injEq] at h
    subst h
    exact ⟨ks, hinv, by simp, by simp⟩
  | (c, X, o) :: rest, S, S', ks, hinv, h => by
    unfold runChunks at h
    cases hg : goS D p d letM m c X S with
    | none => rw [hg] at h; simp at h
    | some S1 =>
      rw [hg] at h
      obtain ⟨ks1, hinv1, hlen1, htake1⟩ := goS_spec hp hD m letM A hlet c X S S1 ks hinv hg
      have hrest : ∃ ks' : List (Fin d → ZMod p), Inv D p d m A S' ks' ∧
          ks'.length = ks1.length + (rest.map (·.1)).sum ∧ ks'.take ks1.length = ks1 := by
        cases o with
        | none => exact runChunks_spec hp hD m letM A hlet rest S1 S' ks1 hinv1 h
        | some Sout =>
          simp only at h
          split_ifs at h with h0
          exact runChunks_spec hp hD m letM A hlet rest S1 S' ks1 hinv1 h
      obtain ⟨ks', hinv', hlen', htake'⟩ := hrest
      refine ⟨ks', hinv', by simp; omega, ?_⟩
      have : ks'.take ks.length = (ks'.take ks1.length).take ks.length := by
        rw [List.take_take]; congr 1; omega
      rw [this, htake', htake1]

end CFSG.LeanEval.Ore.M3B
