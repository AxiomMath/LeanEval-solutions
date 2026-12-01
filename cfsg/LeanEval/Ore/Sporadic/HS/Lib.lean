module

public import LeanEval.Ore.Sporadic.HS.Count
public import LeanEval.Ore.Sporadic.HS.Chunks

/-!
# HS: assembling class-representative certificates from chunked search counts
-/

public section

namespace CFSG.LeanEval.Ore.HS

open CFSG.Sporadic.SmallF2 CFSG.Sporadic.SmallF2.Native Matrix CFSG.LeanEval.Ore.Class

@[expose] def prsSelf (F : ℕ) : List (ℕ × ℕ) := [(F, F), (compC F F, compC F F)]

@[expose] def prsPair (Fi Fj o : ℕ) : List (ℕ × ℕ) :=
  [(Fi, Fj), (compC Fi Fi, compC Fj Fj), (powC Fi o, powC Fj o)]

theorem prsPair_ok {gi gj : G0} {Fi Fj : ℕ} (o : ℕ) (hi : Act gi Fi) (hj : Act gj Fj) :
    ∀ p ∈ prsPair Fi Fj o, ∃ k : ℕ, Act (gi ^ k) p.1 ∧ Act (gj ^ k) p.2 := by
  intro p hp
  simp only [prsPair, List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · exact ⟨1, by simpa using hi, by simpa using hj⟩
  · refine ⟨2, ?_, ?_⟩
    · rw [pow_two]; exact hi.mul hi
    · rw [pow_two]; exact hj.mul hj
  · exact ⟨o, hi.pow o, hj.pow o⟩

theorem prsSelf_ok {g : G0} {F : ℕ} (hg : Act g F) :
    ∀ p ∈ prsSelf F, ∃ k : ℕ, Act (g ^ k) p.1 ∧ Act (g ^ k) p.2 := by
  intro p hp
  simp only [prsSelf, List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl
  · exact ⟨1, by simpa using hg, by simpa using hg⟩
  · refine ⟨2, ?_, ?_⟩ <;> (rw [pow_two]; exact hg.mul hg)

/-- Sum of chunk counts. -/
theorem cnt_of_chunks (prs : List (ℕ × ℕ)) (m n : ℕ) (hm : ELS0.length ≤ m * n) (vs : List ℕ)
    (hch : ∀ k < n, rootCnt prs (chunkL ELS0 m k) = vs.getD k 0) :
    cntC ELS (pruneC prs) 3 [] = ((List.range n).map fun k => vs.getD k 0).sum := by
  rw [cnt_root, rootCnt_chunks prs m n ELS0 hm]
  congr 1
  apply List.map_congr_left
  intro k hk
  exact hch k (List.mem_range.1 hk)

open Classical in
theorem cent_of_chunks (hC : ChainChecks) (hL : LabInv) {g : G0} {F : ℕ} (hg : Act g F)
    (m n c : ℕ) (hm : ELS0.length ≤ m * n) (vs : List ℕ)
    (hch : ∀ k < n, rootCnt (prsSelf F) (chunkL ELS0 m k) = vs.getD k 0)
    (hsum : ((List.range n).map fun k => vs.getD k 0).sum = c) :
    (Finset.univ.filter fun h : G0 => h * g * h⁻¹ = g).card ≤ c := by
  have := search_bound hC hL g g (prsSelf F) (prsSelf_ok hg)
  rw [cnt_of_chunks _ m n hm vs hch, hsum] at this
  exact this

theorem notconj_of_chunks (hC : ChainChecks) (hL : LabInv) {gi gj : G0} {Fi Fj : ℕ}
    (hi : Act gi Fi) (hj : Act gj Fj) (o m n : ℕ) (hm : ELS0.length ≤ m * n) (vs : List ℕ)
    (hch : ∀ k < n, rootCnt (prsPair Fi Fj o) (chunkL ELS0 m k) = vs.getD k 0)
    (hsum : ((List.range n).map fun k => vs.getD k 0).sum = 0) : ¬ IsConj gi gj := by
  classical
  intro hconj
  obtain ⟨c, hc⟩ := isConj_iff.1 hconj
  have := search_bound hC hL gi gj (prsPair Fi Fj o) (prsPair_ok o hi hj)
  rw [cnt_of_chunks _ m n hm vs hch, hsum] at this
  have h0 := Finset.card_eq_zero.1 (Nat.le_zero.1 this)
  have : c ∈ (Finset.univ.filter fun h : G0 => h * gi * h⁻¹ = gj) := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact hc
  rw [h0] at this
  exact absurd this (by simp)

end CFSG.LeanEval.Ore.HS
