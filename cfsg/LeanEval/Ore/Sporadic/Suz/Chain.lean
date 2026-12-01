module

public import CFSG.Sporadic.SuzOddCore.SmallModel
public import CFSG.Sporadic.SuzOddCore.SmallChain
public import LeanEval.Ore.Sporadic.Suz.Closure

/-!
# Suz on 1782 points: base and orbit facts for `suzM` from the corpus Schreier chain
-/

public section

namespace CFSG.LeanEval.Ore.SuzS

open Equiv CFSG.Sporadic.SuzOddCore CFSG.Certificates CFSG.Monster.B.Co2

attribute [-instance] instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

/-- A permutation of `Fin 1782` fixing the six base points `0,1,2,3,4,8` that lies in `suzM` is
trivial. -/
theorem suzM_base (g : Perm (Fin 1782)) (hg : g ∈ suzM)
    (h0 : g 0 = 0) (h1 : g 1 = 1) (h2 : g 2 = 2) (h3 : g 3 = 3) (h4 : g 4 = 4) (h8 : g 8 = 8) :
    g = 1 := by
  have hQ := smallChain_valid
  have hmem : g ∈ smallChain.levelSubgroup smallChain.baseCount := by
    rw [RawSchreierDatum.mem_levelSubgroup_iff smallChain hQ _ le_rfl]
    refine ⟨by rw [smallChain_originalSubgroup]; exact hg, ?_⟩
    have hb : smallChain.base.toList.take smallChain.baseCount = [0, 1, 2, 3, 4, 8] := by
      have hl : smallChain.base.toList.length ≤ smallChain.baseCount := by simp
      rw [List.take_of_length_le hl]
      exact smallChain_base_toList
    rw [hb]
    intro b hb
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with h | h | h | h | h | h <;> (subst h; first | exact h0 | exact h1 | exact h2 | exact h3 | exact h4 | exact h8)
  rw [RawSchreierDatum.levelSubgroup_terminal_eq_bot smallChain hQ] at hmem
  exact Subgroup.mem_bot.1 hmem

theorem suzM_orb_gen (Sf : ℕ → Finset (Fin 1782))
    (hinv : ∀ i, i < 6 → ∀ s ∈ smallChain.levelGenerators i, ∀ x ∈ Sf i, s x ∈ Sf i)
    (i : ℕ) (hi : i < 6) (hbi : smallChain.base.get ⟨i, by rw [smallChain_baseCount]; exact hi⟩ ∈ Sf i)
    (g : Perm (Fin 1782)) (hg : g ∈ suzM)
    (hfix : ∀ b ∈ smallChain.base.toList.take i, g b = b) :
    g (smallChain.base.get ⟨i, by rw [smallChain_baseCount]; exact hi⟩) ∈ Sf i := by
  have hQ := smallChain_valid
  have hmem : g ∈ smallChain.levelSubgroup i := by
    rw [RawSchreierDatum.mem_levelSubgroup_iff smallChain hQ _ (by rw [smallChain_baseCount]; omega)]
    exact ⟨by rw [smallChain_originalSubgroup]; exact hg, hfix⟩
  exact closure_maps {s | s ∈ smallChain.levelGenerators i} (Sf i) (hinv i hi) g hmem _ hbi

/-- Boolean check: for each level `i`, the list `S i` contains the base point and is invariant under
every strong generator fixing the earlier base points. -/
@[expose] def orbCheck (S : ℕ → List ℕ) : Bool :=
  (List.range 6).all fun i =>
    (S i).contains (smallBaseNat.getD i 0) &&
    (List.range 12).all fun j =>
      !((smallBaseNat.take i).all fun b => (smallArr (j + 2))[b]! == b) ||
      (S i).all fun x => (S i).contains (smallArr (j + 2))[x]!

theorem mem_take_base (i : ℕ) (hi : i < 6) (b : ℕ) (hb : b ∈ smallBaseNat.take i) :
    ∃ h : b < 1782, (⟨b, h⟩ : Fin 1782) ∈ smallChain.base.toList.take i := by
  rw [smallChain_base_toList]
  interval_cases i <;> simp [smallBaseNat] at hb <;>
  (refine ⟨by omega, ?_⟩; simp [Fin.ext_iff]; omega)

theorem fixes_arr (i : ℕ) (hi : i < 6) (s : Perm (Fin 1782)) (arr : Array ℕ) (hrep : Rep 1782 arr s)
    (hs : ∀ b ∈ smallChain.base.toList.take i, s b = b) :
    (smallBaseNat.take i).all (fun b => arr[b]! == b) = true := by
  rw [List.all_eq_true]
  intro b hb
  rw [beq_iff_eq]
  obtain ⟨h1, h2⟩ := mem_take_base i hi b hb
  have := hs _ h2
  rw [hrep ⟨b, h1⟩, this]

theorem base_get_val (i : ℕ) (hi : i < 6) :
    (smallChain.base.get ⟨i, by rw [smallChain_baseCount]; exact hi⟩ : ℕ) = smallBaseNat.getD i 0 := by
  have h : smallChain.base.get ⟨i, by rw [smallChain_baseCount]; exact hi⟩ =
      smallChain.base.toList[i]'(by simp [smallChain_baseCount]; exact hi) := by
    simp [Vector.get]
  rw [h]
  have h2 : smallChain.base.toList[i]'(by simp [smallChain_baseCount]; exact hi) =
      ([0, 1, 2, 3, 4, 8] : List (Fin 1782))[i]'(by rw [← smallChain_base_toList]; simp [smallChain_baseCount]; exact hi) := by
    congr 1 <;> first | exact smallChain_base_toList | skip
  interval_cases i <;> simp [smallBaseNat, smallChain_base_toList]

theorem orbCheck_base (S : ℕ → List ℕ) (h : orbCheck S = true) (i : ℕ) (hi : i < 6) :
    smallBaseNat.getD i 0 ∈ S i := by
  unfold orbCheck at h
  have := (List.all_eq_true.1 h) i (List.mem_range.2 hi)
  simp only [Bool.and_eq_true, List.contains_eq_any_beq, List.any_eq_true, beq_iff_eq] at this
  obtain ⟨⟨q, hq, hqe⟩, -⟩ := this
  rw [hqe]; exact hq

theorem orbCheck_inv (S : ℕ → List ℕ) (h : orbCheck S = true) (i : ℕ) (hi : i < 6)
    (s : Perm (Fin 1782)) (hs : s ∈ smallChain.levelGenerators i) (x : Fin 1782)
    (hx : (x : ℕ) ∈ S i) : (s x : ℕ) ∈ S i := by
  rw [RawSchreierDatum.mem_levelGenerators_iff] at hs
  obtain ⟨hstrong, hfix⟩ := hs
  rw [schreier_vector_mem_toList_iff_get] at hstrong
  obtain ⟨j, rfl⟩ := hstrong
  have hj : (j : ℕ) < 12 := lt_of_lt_of_eq j.2 smallChain_strongCount
  have hrep : Rep 1782 (smallArr (j + 2)) (smallChain.strong.get j) := by
    rw [smallChain_strong_get]; exact rep_smallArr (by omega)
  have hfix' : ∀ b ∈ smallChain.base.toList.take i, (smallChain.strong.get j) b = b := hfix
  have hall := fixes_arr i hi _ _ hrep hfix'
  unfold orbCheck at h
  have h1 := (List.all_eq_true.1 h) i (List.mem_range.2 hi)
  simp only [Bool.and_eq_true] at h1
  have h2 := (List.all_eq_true.1 h1.2) j (List.mem_range.2 hj)
  rw [hall] at h2
  simp only [Bool.not_true, Bool.false_or] at h2
  have h3 := (List.all_eq_true.1 h2) x hx
  rw [← hrep x]
  simpa [List.contains_eq_any_beq] using h3

theorem suzM_orb (S : ℕ → List ℕ) (h : orbCheck S = true) (i : ℕ) (hi : i < 6)
    (g : Perm (Fin 1782)) (hg : g ∈ suzM)
    (hfix : ∀ b ∈ smallChain.base.toList.take i, g b = b) :
    (g (smallChain.base.get ⟨i, by rw [smallChain_baseCount]; exact hi⟩) : ℕ) ∈ S i := by
  classical
  let Sf : ℕ → Finset (Fin 1782) := fun i => Finset.univ.filter fun x => (x : ℕ) ∈ S i
  have key := suzM_orb_gen Sf (fun i hi s hs x hx => by
    simp only [Sf, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    exact orbCheck_inv S h i hi s hs x hx) i hi (by
    simp only [Sf, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [base_get_val i hi]; exact orbCheck_base S h i hi) g hg hfix
  simpa [Sf] using key

end CFSG.LeanEval.Ore.SuzS
