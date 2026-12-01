module

public import LeanEval.Ore.Sporadic.HN.A12.Alt
public import LeanEval.Ore.Sporadic.HN.A12.Reps

/-!
# The 43 conjugacy classes of `A₁₂`: representatives, centraliser orders, non-conjugacy

`types` lists the 40 even partitions of 12.  `spec` adds the three split classes (`11+1`, `9+3`,
`7+5`; second flag `true`: the representative is `τ σ τ⁻¹`, `τ = (0 1)` odd).
-/

public section

namespace CFSG.LeanEval.Ore.HNA12

open Equiv Perm Nat

/-- The 40 partitions of 12 with an even number of even parts (cycle types of `A₁₂`, with 1-cycles). -/
@[expose] def types : List (List ℕ) :=
  [[11, 1], [10, 2], [9, 3], [9, 1, 1, 1], [8, 4], [8, 2, 1, 1], [7, 5], [7, 3, 1, 1],
   [7, 2, 2, 1], [7, 1, 1, 1, 1, 1], [6, 6], [6, 4, 1, 1], [6, 3, 2, 1], [6, 2, 2, 2],
   [6, 2, 1, 1, 1, 1], [5, 5, 1, 1], [5, 4, 2, 1], [5, 3, 3, 1], [5, 3, 2, 2],
   [5, 3, 1, 1, 1, 1], [5, 2, 2, 1, 1, 1], [5, 1, 1, 1, 1, 1, 1, 1], [4, 4, 3, 1], [4, 4, 2, 2],
   [4, 4, 1, 1, 1, 1], [4, 3, 3, 2], [4, 3, 2, 1, 1, 1], [4, 2, 2, 2, 1, 1],
   [4, 2, 1, 1, 1, 1, 1, 1], [3, 3, 3, 3], [3, 3, 3, 1, 1, 1], [3, 3, 2, 2, 1, 1],
   [3, 3, 1, 1, 1, 1, 1, 1], [3, 2, 2, 2, 2, 1], [3, 2, 2, 1, 1, 1, 1, 1],
   [3, 1, 1, 1, 1, 1, 1, 1, 1, 1], [2, 2, 2, 2, 2, 2], [2, 2, 2, 2, 1, 1, 1, 1],
   [2, 2, 1, 1, 1, 1, 1, 1, 1, 1], [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]]

/-- Parts of size `≥ 2`. -/
@[expose] def pf (p : List ℕ) : List ℕ := p.filter fun k => 2 ≤ k

/-- `|C_{S₁₂}|` of an element with (full) cycle type `p`. -/
@[expose] def csym (p : List ℕ) : ℕ :=
  (12 - (pf p).sum)! * (pf p).prod *
    ∏ n ∈ ((pf p : List ℕ) : Multiset ℕ).toFinset, (((pf p : List ℕ) : Multiset ℕ).count n)!

/-- `C_{S₁₂}(σ) ≤ A₁₂` (the class splits in `A₁₂`). -/
@[expose] def splitP (p : List ℕ) : Prop :=
  (∀ c ∈ pf p, Odd c) ∧ 12 ≤ (pf p).sum + 1 ∧ (pf p).Nodup

instance (p : List ℕ) : Decidable (splitP p) :=
  inferInstanceAs (Decidable ((∀ c ∈ pf p, Odd c) ∧ 12 ≤ (pf p).sum + 1 ∧ (pf p).Nodup))

/-- `|C_{A₁₂}(σ)|`. -/
@[expose] def cA (p : List ℕ) : ℕ := if splitP p then csym p else csym p / 2

variable {σ : Perm (Fin 12)}

theorem centralizer_le_alt_iff_splitP {p : List ℕ} (hct : σ.cycleType = ((pf p : List ℕ) : Multiset ℕ)) :
    Subgroup.centralizer ({σ} : Set (Perm (Fin 12))) ≤ alternatingGroup (Fin 12) ↔ splitP p := by
  rw [centralizer_le_alternating_iff, hct]
  unfold splitP
  simp only [Fintype.card_fin, Multiset.mem_coe, Multiset.sum_coe]
  refine and_congr Iff.rfl (and_congr Iff.rfl ?_)
  rw [← Multiset.coe_nodup, Multiset.nodup_iff_count_le_one]

theorem card_centralizer_alt_eq {p : List ℕ} (σ : alternatingGroup (Fin 12))
    (hct : (σ : Perm (Fin 12)).cycleType = ((pf p : List ℕ) : Multiset ℕ)) :
    Nat.card (Subgroup.centralizer ({σ} : Set (alternatingGroup (Fin 12)))) = cA p := by
  classical
  have h1 := card_centralizer_alt_mul σ
  rw [Equiv.Perm.nat_card_centralizer, hct, Fintype.card_fin] at h1
  have hs : csym p = (12 - ((pf p : List ℕ) : Multiset ℕ).sum)! * ((pf p : List ℕ) : Multiset ℕ).prod *
      ∏ n ∈ ((pf p : List ℕ) : Multiset ℕ).toFinset, (((pf p : List ℕ) : Multiset ℕ).count n)! := by
    simp [csym]
  have hiff := centralizer_le_alt_iff_splitP (σ := (σ : Perm (Fin 12))) hct
  unfold cA
  by_cases hsp : splitP p
  · rw [if_pos (hiff.2 hsp)] at h1
    rw [if_pos hsp, hs]; simpa using h1
  · rw [if_neg (fun h => hsp (hiff.1 h))] at h1
    rw [if_neg hsp, hs]
    omega

end CFSG.LeanEval.Ore.HNA12
