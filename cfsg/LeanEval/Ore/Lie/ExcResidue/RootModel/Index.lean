module

public import LeanEval.Ore.Lie.ExcResidue.RootModel.SV
public import CFSG.Blueprint.ChevalleyPinned

/-!
# Indexing the labels of `RootModule τ` (certified executable model, WP3)

Labels `Fin τ.rank ⊕ {roots}` are numbered `0..rank-1` (Cartan part) and `rank + k` (the `k`-th
root of the root certificate).  Everything here is computable except the final `labelAt`, which
only appears in statements.
-/

public section

namespace CFSG.LeanEval.Ore.ExcResidue.RM

open CFSG.Blueprint CFSG.Blueprint.Chevalley

variable (τ : Tag)

/-- The codes of the root certificate. -/
@[expose] def rcodes : List ℕ := τ.rootCertificate.roots

/-- The roots, in the order of the root certificate. -/
@[expose] def rts : List (Fin τ.rank → ℤ) := (rcodes τ).map fun c => decodeVec (τ := τ) c

theorem rts_eq : rts τ = (List.range τ.rootCertificate.roots.length).map τ.rootCertificate.root := by
  apply List.ext_getElem
  · simp [rts, rcodes]
  · intro n h1 h2
    have h3 : n < τ.rootCertificate.roots.length := by simpa [rts, rcodes] using h1
    simp [rts, rcodes, RootCertificate.root, List.getElem?_eq_getElem h3]

theorem mem_rts_iff {β : Fin τ.rank → ℤ} : β ∈ rts τ ↔ IsRoot τ β := by
  rw [← mem_rootFinset, rootFinset, List.mem_toFinset, rts_eq]

theorem nodup_rts : (rts τ).Nodup := by
  have h := τ.rootCertificate_checkNodup
  simp only [RootCertificate.checkNodup, decide_eq_true_eq] at h
  rw [rts_eq]
  exact List.Nodup.of_map (fun v => List.ofFn v) (by rw [List.map_map]; exact h)

/-- Integer key of a vector (the inverse of `decodeVec` on in-range vectors). -/
@[expose] def key (β : Fin τ.rank → ℤ) : ℕ :=
  (List.finRange τ.rank).foldr (fun j acc => (β j + 8).toNat + 16 * acc) 0

theorem key_decode : ∀ (τ : Tag), ∀ c ∈ rcodes τ, key τ (decodeVec (τ := τ) c) = c := by
  intro τ; cases τ <;> decide +kernel

/-- First position `≥ s` of `k` in a list of codes. -/
@[expose] def findC (k : ℕ) : List ℕ → ℕ → Option ℕ
  | [], _ => none
  | c :: l, n => if c = k then some n else findC k l (n + 1)

theorem findC_some {k : ℕ} {l : List ℕ} {s n : ℕ} (h : findC k l s = some n) :
    s ≤ n ∧ n - s < l.length ∧ l.getD (n - s) 0 = k := by
  induction l generalizing s with
  | nil => simp [findC] at h
  | cons c l ih =>
    simp only [findC] at h
    split_ifs at h with hc
    · cases h; simpa using hc
    · obtain ⟨h1, h2, h3⟩ := ih h
      refine ⟨by omega, by simp; omega, ?_⟩
      have : n - s = (n - (s + 1)) + 1 := by omega
      simpa [this] using h3

theorem findC_isSome {k : ℕ} {l : List ℕ} (s : ℕ) (h : k ∈ l) : (findC k l s).isSome := by
  induction l generalizing s with
  | nil => simp at h
  | cons c l ih =>
    simp only [findC]
    split_ifs with hc
    · rfl
    · exact ih _ ((List.mem_cons.1 h).resolve_left fun e => hc e.symm)

/-- Index of the root `β` among the labels, if it is a root. -/
@[expose] def rootIdx (β : Fin τ.rank → ℤ) : Option ℕ :=
  match findC (key τ β) (rcodes τ) 0 with
  | some n => if decodeVec (τ := τ) ((rcodes τ).getD n 0) = β then some (n + τ.rank) else none
  | none => none

/-- `0..rank-1`: Cartan part; then the roots. -/
@[expose] def kind (n : ℕ) : ℕ ⊕ (Fin τ.rank → ℤ) :=
  if n < τ.rank then .inl n else
    match (rcodes τ)[n - τ.rank]? with
    | some c => .inr (decodeVec (τ := τ) c)
    | none => .inl 0

open Classical in
/-- The label with index `n` (junk, `h_0`, outside the range); used only in statements. -/
@[expose] noncomputable def labelAt (n : ℕ) : Label τ :=
  match kind τ n with
  | .inl j => .inl (τ.idx j)
  | .inr β => if h : IsRoot τ β then .inr ⟨β, h⟩ else .inl (τ.idx 0)

theorem labelAt_root {β : Fin τ.rank → ℤ} {n : ℕ} (h : rootIdx τ β = some n) :
    ∃ hr : IsRoot τ β, labelAt τ n = .inr ⟨β, hr⟩ := by
  unfold rootIdx at h
  cases hf : findC (key τ β) (rcodes τ) 0 with
  | none => simp [hf] at h
  | some m =>
    simp only [hf] at h
    split_ifs at h with hd
    cases h
    obtain ⟨-, hlt, hg⟩ := findC_some hf
    simp only [Nat.sub_zero] at hlt hg
    have hmem : (rcodes τ).getD m 0 ∈ rcodes τ := by
      rw [List.getD_eq_getElem _ _ hlt]; exact List.getElem_mem hlt
    have hr : IsRoot τ β := (mem_rts_iff τ).1 (hd ▸ List.mem_map_of_mem hmem)
    refine ⟨hr, ?_⟩
    have hn : ¬ m + τ.rank < τ.rank := by omega
    have hget : (rcodes τ)[m + τ.rank - τ.rank]? = some ((rcodes τ).getD m 0) := by
      rw [Nat.add_sub_cancel, List.getElem?_eq_getElem hlt, List.getD_eq_getElem _ _ hlt]
    unfold labelAt kind
    rw [if_neg hn, hget]
    have hr' : IsRoot τ (decodeVec ((rcodes τ).getD m 0)) := hd ▸ hr
    dsimp only
    rw [dif_pos hr']
    exact congrArg _ (Subtype.ext hd)

theorem idx_val (j : Fin τ.rank) : τ.idx j = j := Fin.ext (Nat.mod_eq_of_lt j.2)

theorem labelAt_hlabel {n : ℕ} (hn : n < τ.rank) : labelAt τ n = .inl (τ.idx n) := by
  simp [labelAt, kind, hn]

theorem rootIdx_isSome_iff {β : Fin τ.rank → ℤ} : (rootIdx τ β).isSome ↔ IsRoot τ β := by
  constructor
  · intro h
    obtain ⟨n, hn⟩ := Option.isSome_iff_exists.1 h
    exact (labelAt_root τ hn).1
  · intro h
    obtain ⟨c, hc, rfl⟩ := List.mem_map.1 ((mem_rts_iff τ).2 h)
    obtain ⟨n, hn⟩ := Option.isSome_iff_exists.1
      (findC_isSome (k := key τ (decodeVec (τ := τ) c)) (l := rcodes τ) 0
        (by rw [key_decode τ c hc]; exact hc))
    obtain ⟨-, hlt, hg⟩ := findC_some hn
    simp only [Nat.sub_zero] at hlt hg
    have : (rcodes τ).getD n 0 = c := by rw [hg, key_decode τ c hc]
    simp only [rootIdx, hn, this, if_true, Option.isSome_some]

theorem exists_idx (a : Label τ) : ∃ n, labelAt τ n = a := by
  rcases a with j | ⟨β, hβ⟩
  · exact ⟨j, by rw [labelAt_hlabel τ j.2, idx_val]⟩
  · obtain ⟨n, hn⟩ := Option.isSome_iff_exists.1 ((rootIdx_isSome_iff τ).2 hβ)
    obtain ⟨hr, e⟩ := labelAt_root τ hn
    exact ⟨n, e⟩

end CFSG.LeanEval.Ore.ExcResidue.RM
