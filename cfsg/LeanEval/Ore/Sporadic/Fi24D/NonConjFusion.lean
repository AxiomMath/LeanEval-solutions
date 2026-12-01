module

public import LeanEval.Ore.Sporadic.Fi24D.Cent
public import LeanEval.Ore.Sporadic.Fusion.NonConj

/-!
# Fi24-D: non-conjugacy of residual twin pairs through the Fi23 fusion

For classes `i, j` of `Fi24'` that both meet `Fi23`:
* `nonconj_of_cent_lt`: some `Fi23`-class fusing to `i` has centraliser larger than the bound for `j`;
* `nonconj_of_fusion_sum`: the double count `|C(g)|·(Σᵢ + Σⱼ) ≤ Fix · |K|` against a lower
  bound `L` from an `Fi23`-class fusing to `i`.
Both use that the `Fi23` bounds `fi23CentT` are exact (`fi23_cent_ge`), which follows from the
partition `Σ |K| / c = |K|` of `Fi23` by the (sorried) class data.
-/

public section

namespace CFSG.LeanEval.Ore.Fi24D

open CFSG.Sporadic.Fi24 CFSG.LeanEval.Ore.Fi24K

attribute [-instance] instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

/-- The order of the Fi23 model group is `N23`. -/
theorem card_fi23 : Nat.card CFSG.Sporadic.Fi23.J = N23 := by
  rw [← Nat.card_congr fi23EquivM.toEquiv]; exact card_M'

/-- Each tabulated Fi23 centraliser order divides `N23`. -/
theorem fi23_cent_dvd : ∀ a : Fin 98, fi23CentT a ∣ N23 := by decide +kernel

/-- The class sizes `N23 / fi23CentT a` of the 98 Fi23 classes sum to `N23`. -/
theorem fi23_sum : ∑ a : Fin 98, N23 / fi23CentT a = N23 := by decide +kernel

/-- The `Fi23` centraliser bounds are exact. -/
theorem fi23_cent_ge (a : Fin 98) : fi23CentT a ≤ Nat.card (Subgroup.centralizer {fi23R a}) := by
  refine le_card_centralizer_of_exact fi23R fi23CentT fi23R_nonconj fi23R_cent ?_ ?_ a
  · intro j; rw [card_fi23]; exact fi23_cent_dvd j
  · rw [card_fi23]; exact fi23_sum

/-- The tabulated Fi23 centraliser order is at most the centraliser order of the corresponding class representative in the model `M`. -/
theorem fi23_cent_ge_M (a : Fin 98) :
    fi23CentT a ≤ Nat.card (Subgroup.centralizer {fi23EquivM.symm (fi23R a)}) := by
  rw [card_centralizer_M]; exact fi23_cent_ge a

/-- some `Fi23`-class fusing to `i` has larger centraliser than the bound for `j` -/
theorem nonconj_of_cent_lt (i j : Fin 108) (hi : fusT i ≠ []) (a : Fin (fusT i).length)
    (hlt : cenT j < fi23CentT (fusIdx i a)) : ¬ IsConj (rep i) (rep j) :=
  not_isConj_of_cent_lt (K := M) (fi23EquivM.symm (fi23R (fusIdx i a))) (fusion_hk i a)
    (fi23CentT (fusIdx i a)) (cenT j) (fi23_cent_ge_M _) (cent_le j) hlt

/-- If the fusion lists of classes `i` and `j` are disjoint, their fusion indices never coincide. -/
theorem fusIdx_ne_of_disjoint (i j : Fin 108) (hd : ∀ x ∈ fusT i, x ∉ fusT j)
    (a : Fin (fusT i).length) (b : Fin (fusT j).length) : fusIdx i a ≠ fusIdx j b := by
  intro h
  obtain ⟨-, hlti⟩ := fus_nodup i
  obtain ⟨-, hltj⟩ := fus_nodup j
  have ha : (fusT i).getD a 0 ∈ fusT i := by
    rw [List.getD_eq_getElem _ _ a.2]; exact List.getElem_mem _
  have hb : (fusT j).getD b 0 ∈ fusT j := by
    rw [List.getD_eq_getElem _ _ b.2]; exact List.getElem_mem _
  have h1 := hlti _ ha
  have h2 := hltj _ hb
  have h3 : (fusT i).getD a 0 = (fusT j).getD b 0 := by
    have := congrArg Fin.val h
    simp only [fusIdx, Fin.val_ofNat] at this
    rwa [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at this
  exact hd _ ha (h3 ▸ hb)

/-- the fusion double count for a pair of classes meeting `Fi23` with disjoint fusion lists -/
theorem nonconj_of_fusion_sum (i j : Fin 108) (hd : ∀ x ∈ fusT i, x ∉ fusT j)
    (a₀ : Fin (fusT i).length)
    (hlt : fixT i * N23 < fi23CentT (fusIdx i a₀) *
      (∑ a : Fin (fusT i).length, N23 / fi23CentT (fusIdx i a) +
       ∑ b : Fin (fusT j).length, N23 / fi23CentT (fusIdx j b))) :
    ¬ IsConj (rep i) (rep j) := by
  refine not_isConj_of_fusion_sum (K := M) (rep i) (rep j)
    (fun a : Fin (fusT i).length => fi23EquivM.symm (fi23R (fusIdx i a)))
    (fun b : Fin (fusT j).length => fi23EquivM.symm (fi23R (fusIdx j b)))
    (fun a => fi23CentT (fusIdx i a)) (fun b => fi23CentT (fusIdx j b))
    (fusion_hk i) (fusion_hk j) ?_ ?_ (root : Fin 306936) stabilizer_eq_M (fixT i)
    (le_of_eq (fixc i)) a₀ (fi23CentT (fusIdx i a₀)) (fi23_cent_ge_M _) ?_
  · rintro (a | a) (b | b) hab hconj
    · exact fi23R_nonconj _ _ (fun h => hab (congrArg Sum.inl (fusIdx_injective i h)))
        ((isConj_M_iff _ _).1 hconj)
    · exact fi23R_nonconj _ _ (fusIdx_ne_of_disjoint i j hd a b) ((isConj_M_iff _ _).1 hconj)
    · exact fi23R_nonconj _ _ (fun h => fusIdx_ne_of_disjoint i j hd b a h.symm)
        ((isConj_M_iff _ _).1 hconj)
    · exact fi23R_nonconj _ _ (fun h => hab (congrArg Sum.inr (fusIdx_injective j h)))
        ((isConj_M_iff _ _).1 hconj)
  · rintro (a | a)
    · simp only [Sum.elim_inl]; rw [card_centralizer_M]; exact fi23R_cent _
    · simp only [Sum.elim_inr]; rw [card_centralizer_M]; exact fi23R_cent _
  · rw [card_M']; exact hlt

/-! ### Instances: `12k ≁ 12m` (47, 49), `18c ≁ 18e` (60, 62), `23a ≁ 23b` (73, 74) -/

/-- The class representatives `rep 47` and `rep 49` are not conjugate in `J`. -/
theorem nonconj_47_49 : ¬ IsConj (rep 47) (rep 49) :=
  nonconj_of_cent_lt 47 49 (by decide +kernel) ⟨0, by decide +kernel⟩ (by decide +kernel)

/-- The class representatives `rep 60` and `rep 62` are not conjugate in `J`. -/
theorem nonconj_60_62 : ¬ IsConj (rep 60) (rep 62) :=
  nonconj_of_cent_lt 60 62 (by decide +kernel) ⟨0, by decide +kernel⟩ (by decide +kernel)

/-- The class representatives `rep 73` and `rep 74` are not conjugate in `J`. -/
theorem nonconj_73_74 : ¬ IsConj (rep 73) (rep 74) :=
  nonconj_of_fusion_sum 73 74 (by decide +kernel) ⟨0, by decide +kernel⟩ (by decide +kernel)

end CFSG.LeanEval.Ore.Fi24D
