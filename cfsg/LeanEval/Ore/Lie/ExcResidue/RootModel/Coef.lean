module

public import LeanEval.Ore.Lie.ExcResidue.RootModel.Cert

/-!
# Reading coordinates of sparse vectors (certified executable model, WP3)
-/

public section

namespace CFSG.LeanEval.Ore.ExcResidue.RM

open CFSG.Blueprint CFSG.Blueprint.Chevalley

variable (τ : Tag) {p : ℕ}

/-- Number of labels. -/
@[expose] def NL : ℕ := τ.rank + (rcodes τ).length

theorem kind_lt {n : ℕ} (hn : n < τ.rank) : kind τ n = .inl n := by simp [kind, hn]

theorem kind_range {n : ℕ} (h1 : τ.rank ≤ n) (h2 : n < NL τ) :
    ∃ h : n - τ.rank < (rts τ).length, kind τ n = .inr (rts τ)[n - τ.rank] := by
  have hlt : n - τ.rank < (rcodes τ).length := by unfold NL at h2; omega
  refine ⟨by simpa [rts] using hlt, ?_⟩
  have : ¬ n < τ.rank := by omega
  simp [kind, this, List.getElem?_eq_getElem hlt, rts]

theorem labelAt_inj {n m : ℕ} (hn : n < NL τ) (hm : m < NL τ)
    (h : labelAt τ n = labelAt τ m) : n = m := by
  by_cases h1 : n < τ.rank <;> by_cases h2 : m < τ.rank
  · rw [labelAt_hlabel τ h1, labelAt_hlabel τ h2] at h
    have := congrArg (fun a => match a with | .inl j => (j : ℕ) | .inr _ => 0) h
    simpa [Tag.idx, Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] using this
  · obtain ⟨hl, hk⟩ := kind_range τ (by omega) hm
    obtain ⟨hr, hl2⟩ := kind_inr τ hk
    rw [labelAt_hlabel τ h1, hl2] at h
    cases h
  · obtain ⟨hl, hk⟩ := kind_range τ (by omega) hn
    obtain ⟨hr, hl2⟩ := kind_inr τ hk
    rw [labelAt_hlabel τ h2, hl2] at h
    cases h
  · obtain ⟨hl, hk⟩ := kind_range τ (by omega) hn
    obtain ⟨hr, hl2⟩ := kind_inr τ hk
    obtain ⟨hl', hk'⟩ := kind_range τ (by omega) hm
    obtain ⟨hr', hl2'⟩ := kind_inr τ hk'
    rw [hl2, hl2'] at h
    have h3 : (rts τ)[n - τ.rank] = (rts τ)[m - τ.rank] := by
      have := congrArg (fun a => match a with | .inr x => x.1 | .inl _ => 0) h
      simpa using this
    have := (List.Nodup.getElem_inj_iff (nodup_rts τ)).1 h3
    omega

/-- Coordinate `b` of a sparse vector. -/
@[expose] def coef (b : ℕ) (v : SV p) : ZMod p := (v.map fun e => if e.1 = b then e.2 else 0).sum

theorem toVec_apply (v : SV p) (hv : ∀ e ∈ v, e.1 < NL τ) {b : ℕ} (hb : b < NL τ) :
    toVec τ v (labelAt τ b) = coef b v := by
  classical
  induction v with
  | nil => simp [toVec_nil, coef]
  | cons e v ih =>
    have h1 := ih (fun x hx => hv x (List.mem_cons_of_mem _ hx))
    have h2 := hv e List.mem_cons_self
    rw [toVec_cons, Finsupp.add_apply, h1]
    simp only [coef, List.map_cons, List.sum_cons, Finsupp.smul_apply, Finsupp.single_apply,
      smul_eq_mul, mul_ite, mul_one, mul_zero]
    by_cases hb' : e.1 = b
    · simp [hb']
    · have : ¬ labelAt τ e.1 = labelAt τ b := fun h => hb' (labelAt_inj τ h2 hb h)
      simp [this, hb']

end CFSG.LeanEval.Ore.ExcResidue.RM
