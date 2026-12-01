module

public import LeanEval.Ore.Sporadic.Fi24Big.PairRed

/-!
# Fi24' × CertKitBig: level-3 windows for a heavy representative of the reduced pair search
-/

public noncomputable section

namespace CFSG.LeanEval.Ore.Fi24S

open Equiv CFSG.LeanEval.Ore.CertKitBig

theorem sub_single {c : Cfg 306936 6 (List PA)} {r i : ℕ} {x t : List PA} (h : c.Ts i x = [t]) :
    c.sub (r + 1) i x = if c.condK i x t then c.sub r (i + 1) (c.E.mc x t) else 0 := by
  simp [Cfg.sub, h]

theorem sub_zero_of_all {c : Cfg 306936 6 (List PA)} {r i : ℕ} {x : List PA}
    (h : ∀ t ∈ c.Ts i x, c.condK i x t = false ∨ c.sub r (i + 1) (c.E.mc x t) = 0) :
    c.sub (r + 1) i x = 0 := by
  simp only [Cfg.sub]
  apply List.sum_eq_zero
  intro v hv
  obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hv
  rcases h t ht with h | h <;> simp [h]

/-- the per-candidate condition of a level-3 window -/
@[expose] def win3 (c : Cfg 306936 6 (List PA)) (x : List PA) (k : ℕ) : Bool :=
  !c.condK 3 x [(false, 3, k)] || Nat.beq (c.sub 2 4 (c.E.mc x [(false, 3, k)])) 0

theorem sub3_zero {c : Cfg 306936 6 (List PA)} {x : List PA}
    (hT : ∀ t ∈ c.Ts 3 x, ∃ k < 93312, t = [(false, 3, k)])
    (h : rangeOK (win3 c x) 0 93312 = true) : c.sub 3 3 x = 0 := by
  apply sub_zero_of_all (r := 2)
  intro t ht
  obtain ⟨k, hk, rfl⟩ := hT t ht
  have := rangeOK_all h k hk
  unfold win3 at this
  simp only [Bool.or_eq_true, Bool.not_eq_true', Nat.beq_eq] at this
  rcases this with h | h
  · exact Or.inl h
  · exact Or.inr h

theorem rangeOK_one (P : ℕ → Bool) (k : ℕ) (h : P k = true) : rangeOK P k (k + 1) = true := by
  simp [rangeOK, h]

theorem hT3_of {cs : List PA} {frc : ℕ → Option (ℕ × ℕ)} (hf3 : frc 3 = none) (x : List PA)
    (hc : (Fi24Tables.pathR fi24_checks).cnt 3 = 93312) :
    ∀ t ∈ forcedTs (Fi24Tables.pathR fi24_checks) cs frc fi24T.pos 3 x,
      ∃ k < 93312, t = [(false, 3, k)] := by
  intro t ht
  unfold forcedTs at ht
  rw [hf3] at ht
  simp only [Option.elim] at ht
  obtain ⟨k, hk, rfl⟩ := List.mem_map.1 ht
  exact ⟨k, hc ▸ List.mem_range.1 hk, rfl⟩

end CFSG.LeanEval.Ore.Fi24S
