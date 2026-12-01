module

public import LeanEval.Ore.Sporadic.M3B.L3B.DredAsm2

/-!
# `Dred` leaf: chunked kernel checks

The hypotheses `TreeChk …` and `htab` of `dred_of_cert` quantify over up to `7680` indices.  A
single `decide` over all of them exceeds the per-module limits, so they are split into the
pointwise predicates `TreeStep`, `PermStep`, `TabStep`, checked by `decide +kernel` on index
ranges `[C·j, C·j + C)` in separate modules (`DredC<k>*.lean`) and reassembled here with
`forall_of_chunks`.
-/

@[expose] public section

namespace CFSG.LeanEval.Ore.M

open CFSG.LeanEval.Ore.M3B.N3

/-- one step of a tree certificate at node `n` -/
def TreeStep (stepC : ℕ → ℕ → ℕ) (nl : ℕ) (E par lab : ℕ → ℕ) (n : ℕ) : Prop :=
  0 < n → par n < n ∧ lab n < nl ∧ E n = stepC (E (par n)) (lab n)

instance (stepC : ℕ → ℕ → ℕ) (nl : ℕ) (E par lab : ℕ → ℕ) (n : ℕ) :
    Decidable (TreeStep stepC nl E par lab n) := by
  unfold TreeStep; infer_instance

/-- one step of the sortedness certificate at position `i` -/
def PermStep (N : ℕ) (E perm : ℕ → ℕ) (i : ℕ) : Prop :=
  perm i < N ∧ (i + 1 < N → E (perm i) < E (perm (i + 1)))

instance (N : ℕ) (E perm : ℕ → ℕ) (i : ℕ) : Decidable (PermStep N E perm i) := by
  unfold PermStep; infer_instance

/-- the conjugator table of `dred_of_cert` at the element `n` -/
def TabStep (k N2 : ℕ) (E2 cj ri : ℕ → ℕ) (n : ℕ) : Prop :=
  E2 n ≠ cId → (∃ m < 12, sqIter (E2 n) m = Wc wY1) →
    ri n < 5 ∧ kOf (ri n) = k ∧ cj n < N2 ∧ mm (E2 (cj n)) (E2 n) = mm (cRep (ri n)) (E2 (cj n))

instance (k N2 : ℕ) (E2 cj ri : ℕ → ℕ) (n : ℕ) : Decidable (TabStep k N2 E2 cj ri n) := by
  unfold TabStep; infer_instance

/-- reassemble a statement over `n < N` from chunks `[C·j, C·j + C)`, `j < K` -/
theorem forall_of_chunks {P : ℕ → Prop} {N C K : ℕ} (hNK : N ≤ C * K)
    (h : ∀ j < K, ∀ i < C, C * j + i < N → P (C * j + i)) : ∀ n < N, P n := by
  intro n hn
  have hC : 0 < C := by
    rcases Nat.eq_zero_or_pos C with h0 | h0
    · rw [h0, Nat.zero_mul] at hNK; omega
    · exact h0
  have hj : n / C < K := by
    rw [Nat.div_lt_iff_lt_mul hC]
    calc n < N := hn
      _ ≤ C * K := hNK
      _ = K * C := Nat.mul_comm _ _
  have := h (n / C) hj (n % C) (Nat.mod_lt _ hC) (by rw [Nat.div_add_mod]; exact hn)
  rwa [Nat.div_add_mod] at this

theorem treeChk_of {r : ℕ} {stepC : ℕ → ℕ → ℕ} {nl N : ℕ} {E par lab perm : ℕ → ℕ}
    (h0 : E 0 = r) (hs : ∀ n < N, TreeStep stepC nl E par lab n ∧ PermStep N E perm n) :
    TreeChk r stepC nl N E par lab perm := by
  refine ⟨h0, fun n hn hn0 => (hs n hn).1 hn0, fun i hi => (hs i hi).2.1, fun i hi => ?_⟩
  exact (hs i (by omega)).2.2 (by omega)

/-- `TabStep` with the codes of `y1` and `D4` as parameters (the checks use the literals `cY1`, `cD4`
instead of re-evaluating the long words `wY1`, `wD4`) -/
def TabStepL (k N2 : ℕ) (E2 cj ri : ℕ → ℕ) (cy cd : ℕ) (n : ℕ) : Prop :=
  E2 n ≠ cId → (∃ m < 12, sqIter (E2 n) m = cy) →
    ri n < 5 ∧ kOf (ri n) = k ∧ cj n < N2 ∧
      mm (E2 (cj n)) (E2 n) = mm (if ri n = 2 then cd else cy) (E2 (cj n))

instance (k N2 : ℕ) (E2 cj ri : ℕ → ℕ) (cy cd : ℕ) (n : ℕ) :
    Decidable (TabStepL k N2 E2 cj ri cy cd n) := by
  unfold TabStepL; infer_instance

/-- packed code of `D4 = Wg wD4` (checked in `DredCD4.lean`) -/
def cD4 : ℕ := 21600211511699639192765380954876012198904427697906207293075388849053421562573827367208653199597193344682818309294123853437306257112396545504703261014898379228346154872161407376829972657998820986501137786905884137896542063458669042109246935085460659282065466029074660719794801279344997907364296014201088

theorem tabStep_of_L {k N2 : ℕ} {E2 cj ri : ℕ → ℕ} {n : ℕ}
    (h : TabStepL k N2 E2 cj ri (Wc wY1) (Wc wD4) n) : TabStep k N2 E2 cj ri n := h

end CFSG.LeanEval.Ore.M
