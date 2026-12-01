module

public import LeanEval.Ore.Sporadic.Fi24Big.BulkBits

/-!
# Fi24' bulk evaluation: kernel-fast popcount of a bitset
-/

public section

namespace CFSG.LeanEval.Ore.Fi24S

theorem bitBlock_nodup (V j : ℕ) : (bitBlock V j).Nodup := by
  unfold bitBlock
  dsimp only
  split
  · exact List.nodup_nil
  · refine List.Nodup.map (fun a b h => by simpa using h) ?_
    exact (List.nodup_range).filter _

theorem bitListF_nodup (V : ℕ) : (bitListF V).Nodup := by
  unfold bitListF
  rw [List.nodup_flatMap]
  refine ⟨fun j _ => bitBlock_nodup V j, ?_⟩
  refine (List.pairwise_lt_range (n := 600)).imp ?_
  intro a b hab x hx hy
  rw [mem_bitBlock] at hx hy
  omega

/-- number of set bits (blockwise listing) -/
@[expose] def popBits (V : ℕ) : ℕ := (bitListF V).length

theorem popBits_eq {V : ℕ} (hV : V < 2 ^ 306936) :
    popBits V = ((List.range 306936).filter fun x => V.testBit x).length := by
  unfold popBits
  have h1 : (bitListF V).Nodup := bitListF_nodup V
  have h2 : ((List.range 306936).filter fun x => V.testBit x).Nodup := (List.nodup_range).filter _
  refine ((List.perm_ext_iff_of_nodup h1 h2).2 fun x => ?_).length_eq
  rw [mem_bitListF, List.mem_filter, List.mem_range]
  constructor
  · rintro ⟨h, hb⟩
    refine ⟨?_, hb⟩
    by_contra hx
    have : V.testBit x = false :=
      Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hV (Nat.pow_le_pow_right (by norm_num) (by omega)))
    rw [this] at hb; exact absurd hb (by simp)
  · rintro ⟨h, hb⟩
    exact ⟨by omega, hb⟩

end CFSG.LeanEval.Ore.Fi24S
