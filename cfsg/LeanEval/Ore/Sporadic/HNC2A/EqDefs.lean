module

public import LeanEval.Ore.Sporadic.HNC2A.Words
public import LeanEval.Ore.Sporadic.HNC2A.WData

/-!
# HN, the block `C(2A)`: the word identities (definitions)
-/

public section

namespace CFSG.LeanEval.Ore.HNC2A

open CFSG.LeanEval.Ore.HNCls _root_.Ore.HNFix CFSG.Sporadic.HNSchreier

/-- the base-point test of an identity between two words -/
@[expose] noncomputable def eqB (u v : List ℕ) : Bool :=
  CFSG.Sporadic.HNSchreier.Data.baseList.all fun b => evalW u b == evalW v b

/-- some base point moved by the word -/
@[expose] noncomputable def neB (u : List ℕ) : Bool :=
  CFSG.Sporadic.HNSchreier.Data.baseList.any fun b => evalW u b != b

theorem eqB_sound {u v : List ℕ} (hu : ∀ l ∈ u, l < 4) (hv : ∀ l ∈ v, l < 4) (h : eqB u v = true) :
    wordPerm u = wordPerm v := wordPerm_eq_of_all u v hu hv h

theorem neB_sound {u : List ℕ} (hu : ∀ l ∈ u, l < 4) (h : neB u = true) : wordPerm u ≠ 1 := by
  intro h1
  unfold neB at h
  obtain ⟨b, hb, hne⟩ := List.any_eq_true.1 h
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hb
  have hl : i < 22 := by rw [← CFSG.Sporadic.HNSchreier.base_facts.1]; exact hi
  have hg := baseList_get ⟨i, hl⟩
  have e : CFSG.Sporadic.HNSchreier.Data.baseList[i]! =
      CFSG.Sporadic.HNSchreier.Data.baseList[i]'hi := by
    simp [List.getElem!_eq_getElem?_getD, hi]
  have hv := wordPerm_val u hu (baseX ⟨i, hl⟩)
  rw [h1] at hv
  have : evalW u (baseX ⟨i, hl⟩).val = (baseX ⟨i, hl⟩).val := by
    rw [← hv]; rfl
  rw [e] at hg
  simp only [bne_iff_ne, ne_eq] at hne
  exact hne (by rw [hg]; exact this)

/-- repeat a word -/
@[expose] def rep (w : List ℕ) : ℕ → List ℕ
  | 0 => []
  | n + 1 => w ++ rep w n

/-- the central involution of `Kp`, as a word in `k1, k2` -/
@[expose] def zk : List ℕ := rep cand8a 4

/-- its expansion in `a0, a1` -/
@[expose] def zW : List ℕ := kExp zk

end CFSG.LeanEval.Ore.HNC2A
