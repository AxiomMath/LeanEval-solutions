module

public import LeanEval.Ore.Lie.ExcResidue.RootModel.Index

/-!
# Executable `xOp`, `yOp`, `infE` on sparse vectors (certified executable model, WP3)

`xCol τ i c n` is the column of `xOp τ (ZMod p) i c` at label number `n`, as a sparse vector
(and likewise `yCol`, `eCol`); `toVec` reads a sparse vector as an element of `RootModule`.
-/

public section

namespace CFSG.LeanEval.Ore.ExcResidue.RM

open CFSG.Blueprint CFSG.Blueprint.Chevalley

variable (τ : Tag) {p : ℕ}

open Classical in
/-- Sparse vector as an element of `RootModule τ (ZMod p)`. -/
@[expose] noncomputable def toVec (v : SV p) : RootModule τ (ZMod p) :=
  eval (fun n => Finsupp.single (labelAt τ n) (1 : ZMod p)) v

/-- Sparse vector of the root `β` (zero if `β` is not a root). -/
@[expose] def rv (β : Fin τ.rank → ℤ) : SV p :=
  match rootIdx τ β with
  | some n => [(n, 1)]
  | none => []

/-- Computable `stringUp` (strings have length at most 3). -/
@[expose] def sUp (i : Fin τ.rank) (β : Fin τ.rank → ℤ) : ℕ :=
  ((List.range 3).filter fun k =>
    decide (β + ((k + 1 : ℕ) : ℤ) • (Pi.single i 1 : Fin τ.rank → ℤ) ∈ rts τ)).length

/-- Computable `stringDown`. -/
@[expose] def sDn (i : Fin τ.rank) (β : Fin τ.rank → ℤ) : ℕ :=
  ((List.range 3).filter fun k =>
    decide (β - ((k + 1 : ℕ) : ℤ) • (Pi.single i 1 : Fin τ.rank → ℤ) ∈ rts τ)).length

theorem kind_inl {n j : ℕ} (h : kind τ n = .inl j) : j < τ.rank ∧ labelAt τ n = .inl (τ.idx j) := by
  unfold kind at h
  split_ifs at h with hn
  · cases h; exact ⟨hn, by simp [labelAt, kind, hn]⟩
  · split at h
    · cases h
    · cases h
      exact ⟨τ.rank_pos, by simp [labelAt, kind, hn, *]⟩

theorem kind_inr {n : ℕ} {β : Fin τ.rank → ℤ} (h : kind τ n = .inr β) :
    ∃ hr : IsRoot τ β, labelAt τ n = .inr ⟨β, hr⟩ := by
  unfold kind at h
  by_cases hn : n < τ.rank
  · simp [hn] at h
  · rw [if_neg hn] at h
    cases hg : (rcodes τ)[n - τ.rank]? with
    | none => simp [hg] at h
    | some c =>
      simp only [hg, Sum.inr.injEq] at h
      subst h
      have hr := (mem_rts_iff τ).1 (List.mem_map_of_mem (List.mem_of_getElem? hg))
      exact ⟨hr, by simp [labelAt, kind, hn, hg, hr]⟩

theorem eval_rv (β : Fin τ.rank → ℤ) :
    toVec τ (rv τ β : SV p) = rootVec τ (ZMod p) β := by
  classical
  unfold rv
  split
  · rename_i n hn
    obtain ⟨hr, e⟩ := labelAt_root τ hn
    simp [toVec, eval, e, rootVec, hr]
  · rename_i hn
    have : ¬ IsRoot τ β := fun h => by
      have := (rootIdx_isSome_iff τ).2 h; simp [hn] at this
    simp [toVec, rootVec, this]

theorem hVec_eq (j : ℕ) (hj : j < τ.rank) :
    Finsupp.single (labelAt τ j) (1 : ZMod p) = hVec τ (ZMod p) (τ.idx j) := by
  rw [labelAt_hlabel τ hj]; rfl

theorem stringUp_eq_sUp {i : Fin τ.rank} {β : Fin τ.rank → ℤ} (hβ : IsRoot τ β)
    (h1 : β ≠ Pi.single i 1) (h2 : β ≠ -Pi.single i 1) : stringUp τ i β = sUp τ i β := by
  obtain ⟨hle, H⟩ := isRoot_add_smul_single_iff hβ i h1 h2
  unfold sUp
  have key : ∀ k : ℕ, decide (β + ((k + 1 : ℕ) : ℤ) • (Pi.single i 1 : Fin τ.rank → ℤ) ∈ rts τ)
      = decide (k + 1 ≤ stringUp τ i β) := by
    intro k
    apply decide_eq_decide.2
    rw [mem_rts_iff, H]
    have := Nat.zero_le (stringDown τ i β)
    omega
  simp only [key]
  generalize stringUp τ i β = u at hle ⊢
  have : u ≤ 3 := by omega
  interval_cases u <;> decide

theorem stringDown_eq_sDn {i : Fin τ.rank} {β : Fin τ.rank → ℤ} (hβ : IsRoot τ β)
    (h1 : β ≠ Pi.single i 1) (h2 : β ≠ -Pi.single i 1) : stringDown τ i β = sDn τ i β := by
  obtain ⟨hle, H⟩ := isRoot_add_smul_single_iff hβ i h1 h2
  unfold sDn
  have key : ∀ k : ℕ, decide (β - ((k + 1 : ℕ) : ℤ) • (Pi.single i 1 : Fin τ.rank → ℤ) ∈ rts τ)
      = decide (k + 1 ≤ stringDown τ i β) := by
    intro k
    apply decide_eq_decide.2
    rw [mem_rts_iff, sub_eq_add_neg, ← neg_smul, H]
    have := Nat.zero_le (stringUp τ i β)
    omega
  simp only [key]
  generalize stringDown τ i β = u at hle ⊢
  have : u ≤ 3 := by omega
  interval_cases u <;> decide

theorem toVec_addSV (u v : SV p) : toVec τ (addSV u v) = toVec τ u + toVec τ v :=
  eval_addSV _ u v

theorem toVec_smulSV (s : ZMod p) (u : SV p) : toVec τ (smulSV s u) = s • toVec τ u :=
  eval_smulSV _ s u

theorem toVec_sumR (f : ℕ → SV p) (m : ℕ) :
    toVec τ (sumR f m) = ∑ k ∈ Finset.range m, toVec τ (f k) := eval_sumR _ f m

theorem toVec_nil : toVec τ ([] : SV p) = 0 := rfl

theorem toVec_cons (e : ℕ × ZMod p) (l : SV p) :
    toVec τ (e :: l) = e.2 • Finsupp.single (labelAt τ e.1) (1 : ZMod p) + toVec τ l := by
  classical
  exact eval_cons _ e l

theorem toVec_append (u v : SV p) : toVec τ (u ++ v) = toVec τ u + toVec τ v := by
  induction u with
  | nil => simp [toVec_nil]
  | cons e u ih => rw [List.cons_append, toVec_cons, toVec_cons, ih, add_assoc]

end CFSG.LeanEval.Ore.ExcResidue.RM
