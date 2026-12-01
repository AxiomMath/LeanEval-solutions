module

public import LeanEval.Ore.Sporadic.Fi24D.Fi23Data
public import LeanEval.Ore.Sporadic.Fi24D.FixFacts
public import LeanEval.Ore.Sporadic.Fi24D.CentNoMeet

/-!
# Fi24-D: centraliser bounds

For the 75 classes meeting Fi23, `cent_meets` is *derived* from Fi24-B's `card_centralizer_le_of_fi23`,
Fi24-A's exact fixed-point counts (`fixc`), and the sorried Fi23 inputs.
For the 33 classes missing Fi23, `cent_nomeet` is proved in `CentNoMeet.lean` by the Fi24Big certificates.
-/

public section

namespace CFSG.LeanEval.Ore.Fi24D

open CFSG.Sporadic.Fi24 CFSG.LeanEval.Ore.Fi24K

/-- The fusion index map `fusIdx i` is injective on the indices of the fusion list `fusT i`. -/
theorem fusIdx_injective (i : Fin 108) {a b : Fin (fusT i).length}
    (h : fusIdx i a = fusIdx i b) : a = b := by
  obtain ⟨hnd, hlt⟩ := fus_nodup i
  have ha : (fusT i).getD a 0 ∈ fusT i := by
    rw [List.getD_eq_getElem _ _ a.2]; exact List.getElem_mem _
  have hb : (fusT i).getD b 0 ∈ fusT i := by
    rw [List.getD_eq_getElem _ _ b.2]; exact List.getElem_mem _
  have h1 := hlt _ ha
  have h2 := hlt _ hb
  have h3 : (fusT i).getD a 0 = (fusT i).getD b 0 := by
    have := congrArg Fin.val h
    simp only [fusIdx, Fin.val_ofNat] at this
    rwa [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at this
  rw [List.getD_eq_getElem _ _ a.2, List.getD_eq_getElem _ _ b.2] at h3
  exact Fin.ext ((hnd.getElem_inj_iff).1 h3)

/-- **Derived**: centraliser bound for classes meeting Fi23. -/
theorem cent_meets (i : Fin 108) (hi : fusT i ≠ []) :
    Nat.card (Subgroup.centralizer {rep i}) ≤ cenT i := by
  refine card_centralizer_le_of_fi23 (rep i) (fun a : Fin (fusT i).length => fi23R (fusIdx i a))
    (fun a => fi23CentT (fusIdx i a)) ?_ (fun a => fi23R_cent _) (fun a => fusion_hk i a)
    (fixT i) (cenT i) (le_of_eq (fixc i)) (fus_ok i hi).1 (fus_ok i hi).2
  intro a b hab
  exact fi23R_nonconj _ _ (fun h => hab (fusIdx_injective i h))

/-- The centraliser of the representative `rep i` has order at most the tabulated bound `cenT i`. -/
theorem cent_le (i : Fin 108) : Nat.card (Subgroup.centralizer {rep i}) ≤ cenT i := by
  by_cases h : fusT i = []
  · exact cent_nomeet i h
  · exact cent_meets i h

end CFSG.LeanEval.Ore.Fi24D
