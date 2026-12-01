module

public import LeanEval.Ore.Sporadic.HNC2A.Words

/-!
# HN, the block `C(2A)`: an orbit of `Kp` on the 1140000 points, as an embedded `Fin n`
-/

public section

namespace CFSG.LeanEval.Ore.HNC2A

open CFSG.LeanEval.Ore.HNCls _root_.Ore.HNFix CFSG.Sporadic.HNSchreier Equiv

/-- the pure-data hypotheses on a list of points and two tables -/
structure EmbData (n : ℕ) (pt T1 T2 : ℕ → ℕ) : Prop where
  lt : ∀ i < n, pt i < 1140000
  inj : ∀ i < n, ∀ j < n, pt i = pt j → i = j
  t1 : ∀ i < n, T1 i < n ∧ evalW k1w (pt i) = pt (T1 i)
  t2 : ∀ i < n, T2 i < n ∧ evalW k2w (pt i) = pt (T2 i)

variable {n : ℕ} {pt T1 T2 : ℕ → ℕ}

/-- the embedding -/
@[expose] def emb (hd : EmbData n pt T1 T2) (i : Fin n) : X := ⟨pt i, hd.lt i i.isLt⟩

theorem emb_inj (hd : EmbData n pt T1 T2) : Function.Injective (emb hd) := by
  intro i j h
  exact Fin.ext (hd.inj i i.isLt j j.isLt (congrArg Fin.val h))

theorem k1p_emb (hd : EmbData n pt T1 T2) (i : Fin n) :
    k1p (emb hd i) = emb hd ⟨T1 i, (hd.t1 i i.isLt).1⟩ := by
  apply Fin.ext
  show (wordPerm k1w (emb hd i) : ℕ) = pt (T1 i)
  rw [wordPerm_val k1w k1w_lt, ← (hd.t1 i i.isLt).2]
  rfl

theorem k2p_emb (hd : EmbData n pt T1 T2) (i : Fin n) :
    k2p (emb hd i) = emb hd ⟨T2 i, (hd.t2 i i.isLt).1⟩ := by
  apply Fin.ext
  show (wordPerm k2w (emb hd i) : ℕ) = pt (T2 i)
  rw [wordPerm_val k2w k2w_lt, ← (hd.t2 i i.isLt).2]
  rfl

theorem exists_perm (hd : EmbData n pt T1 T2) :
    (∃ A : Perm (Fin n), ∀ i, (A i).val = T1 i) ∧ (∃ B : Perm (Fin n), ∀ i, (B i).val = T2 i) := by
  have hA : Function.Injective (fun i : Fin n => (⟨T1 i, (hd.t1 i i.isLt).1⟩ : Fin n)) := by
    intro i j h
    have := congrArg (emb hd) h
    rw [← k1p_emb hd, ← k1p_emb hd] at this
    exact emb_inj hd (k1p.injective this)
  have hB : Function.Injective (fun i : Fin n => (⟨T2 i, (hd.t2 i i.isLt).1⟩ : Fin n)) := by
    intro i j h
    have := congrArg (emb hd) h
    rw [← k2p_emb hd, ← k2p_emb hd] at this
    exact emb_inj hd (k2p.injective this)
  exact ⟨⟨Equiv.ofBijective _ (Finite.injective_iff_bijective.1 hA), fun i => rfl⟩,
    ⟨Equiv.ofBijective _ (Finite.injective_iff_bijective.1 hB), fun i => rfl⟩⟩

end CFSG.LeanEval.Ore.HNC2A
