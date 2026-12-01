module

public import LeanEval.Ore.Lie.POmegaMinus.Frame.Conj
public import LeanEval.Ore.Lie.POmegaMinus.LeviEG.Emb

/-!
# Coordinates for the peel `Idx m ⊂ Idx (m+1)`
-/

public section

namespace CFSG.LeanEval.Ore.OmegaMinus

open Matrix CFSG.Open

variable {m : ℕ} {K : Type} [Field K]

theorem Bf_split (b c : K) (v w : Idx (m + 1) → K) :
    Bf b c v w = v (.inl 0) * w (.inr (.inl 0)) + v (.inr (.inl 0)) * w (.inl 0) +
      Bf b c (restr v) (restr w) := by
  simp only [Bf, restr, ι0, splitFun0, Fin.sum_univ_succ]
  ring

private theorem act_emb0_split (G : GL (Idx m) K) (v : Idx (m + 1) → K) (z : Idx m ⊕ Fin 2) :
    act (embGL0 m K G) v (splitEquiv0 m z) =
      (fromBlocks (G : Matrix (Idx m) (Idx m) K) 0 0 (1 : Matrix (Fin 2) (Fin 2) K) *ᵥ
        (fun z => v (splitEquiv0 m z))) z := by
  have key := blk0_mulVec_split m (G : Matrix (Idx m) (Idx m) K) v
  have := congrFun key z
  unfold act
  rw [embGL0_val]
  exact this

theorem act_emb0_e0 (G : GL (Idx m) K) (v : Idx (m + 1) → K) :
    act (embGL0 m K G) v (.inl 0) = v (.inl 0) := by
  have := act_emb0_split G v (.inr 0)
  simp only [splitEquiv0, Equiv.ofBijective_apply, splitFun0] at this
  rw [this]
  simp [fromBlocks_mulVec, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

theorem act_emb0_f0 (G : GL (Idx m) K) (v : Idx (m + 1) → K) :
    act (embGL0 m K G) v (.inr (.inl 0)) = v (.inr (.inl 0)) := by
  have := act_emb0_split G v (.inr 1)
  simp only [splitEquiv0, Equiv.ofBijective_apply, splitFun0] at this
  rw [this]
  simp [fromBlocks_mulVec, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

end CFSG.LeanEval.Ore.OmegaMinus
