module

public import LeanEval.Ore.Sporadic.Co1.Final
public import LeanEval.Ore.Sporadic.Co1.Flat
public import CFSG.Sporadic.Co1Block.Co1Equiv
public import CFSG.Blueprint.NativeSporadic

/-!
# Export: the 101 conjugacy classes of `Co1` (representatives as expressions in the seed generators)

* `co1RepEx i : Ex` — the representative as an expression (words, products, powers) in the two
  seed generators of `Carrier .Co1`;
* `co1Rep i : Carrier .Co1` — the representative element;
* `co1_conj_cover` — every element is conjugate to one of them (classes are pairwise distinct);
* `co1RepOrder`, `co1Rep_orderOf` — orders;
* `co1_two_cover` — every element of `2`-power order is conjugate to a representative whose index
  lies in `co1TwoIdx`.
-/

public section

namespace CFSG.LeanEval.Ore.Co1S

open CFSG.Blueprint.NativeSporadic CFSG.Sporadic.Co1Block CFSG.Sporadic.Co1Schreier CFSG.KC.Co1B CFSG.KC.Co1F2

/-- Representative `i` as an expression in the seed generators. -/
@[expose] def co1RepEx (i : Fin 101) : Ex := (ds.getD i.1 dflt).r

/-- Order of representative `i`. -/
@[expose] def co1RepOrder (i : Fin 101) : ℕ := (ds.getD i.1 dflt).n

/-- Representative `i` as an element of the native carrier. -/
@[expose] noncomputable def co1Rep (i : Fin 101) : Carrier .Co1 :=
  co1MatEquiv.symm (co1RepEx i).g

theorem getD_ds (i : Fin 101) : ds.getD i.1 dflt = ds[i.1]'(by rw [ds_length]; exact i.2) :=
  List.getD_eq_getElem _ _ _

theorem conj_cover_Co1 (g : Co1) : ∃ i : Fin 101, IsConj (co1MatEquiv.symm (co1RepEx i).g) g := by
  obtain ⟨i, hi⟩ := conj_cover_GA_of_certs ds extra hcert hextra hsep hsum (co1MatEquiv g)
  refine ⟨⟨i.1, by rw [← ds_length]; exact i.2⟩, ?_⟩
  obtain ⟨c, hc⟩ := isConj_iff.1 hi
  refine isConj_iff.2 ⟨co1MatEquiv.symm c, ?_⟩
  apply co1MatEquiv.injective
  simp only [map_mul, map_inv, MulEquiv.apply_symm_apply]
  rw [co1RepEx, getD_ds]
  exact hc

theorem co1_conj_cover (g : Carrier .Co1) : ∃ i : Fin 101, IsConj (co1Rep i) g :=
  conj_cover_Co1 g

theorem orderOf_Co1 (i : Fin 101) : orderOf (co1MatEquiv.symm (co1RepEx i).g) = co1RepOrder i := by
  rw [MulEquiv.orderOf_eq, co1RepEx, co1RepOrder, getD_ds]
  exact (hcert i.1 (by rw [ds_length]; exact i.2)).2.2.1

theorem co1Rep_orderOf (i : Fin 101) : orderOf (co1Rep i) = co1RepOrder i := orderOf_Co1 i


/-- Generator `0 = a`, `1 = b` of `GA`. -/
@[expose] noncomputable def genG (c : ℕ) : ↥GA :=
  ⟨gen c, by unfold gen; split_ifs <;> simp only [lelt_zero, lelt_two, A₁_mem, A₂_mem]⟩

/-- Generator `0 = a`, `1 = b` of the native carrier (images of the seed matrices). -/
@[expose] noncomputable def co1Gen (c : ℕ) : Carrier .Co1 := co1MatEquiv.symm (genG c)

/-- Representative `i` as a flat word in the generators: letter `0` = `a`, `1` = `b`
(no inverse letters; product from left to right). -/
@[expose] def co1RepWord (i : Fin 101) : List ℕ := (co1RepEx i).flat

theorem coe_prod_genG (l : List ℕ) : (((l.map genG).prod : ↥GA) : GL24) = wordElt l := by
  induction l with
  | nil => simp [wordElt]
  | cons c l ih =>
    rw [List.map_cons, List.prod_cons, Subgroup.coe_mul, ih]
    simp only [wordElt, List.map_cons, List.prod_cons]
    rfl

theorem g_eq_prod (i : Fin 101) : (co1RepEx i).g = ((co1RepWord i).map genG).prod := by
  apply Subtype.ext
  rw [coe_prod_genG]
  exact (co1RepEx i).elt_eq_wordElt

theorem rep_eq_word_Co1 (i : Fin 101) :
    co1MatEquiv.symm (co1RepEx i).g =
      ((co1RepWord i).map fun c => co1MatEquiv.symm (genG c)).prod := by
  rw [g_eq_prod, map_list_prod, List.map_map]
  rfl

theorem co1Rep_eq_word (i : Fin 101) : co1Rep i = ((co1RepWord i).map co1Gen).prod :=
  rep_eq_word_Co1 i

open Classical in
/-- Indices of the classes of elements of `2`-power order (including the identity). -/
@[expose] noncomputable def co1TwoIdx : Finset (Fin 101) :=
  Finset.univ.filter fun i => ∃ k : ℕ, co1RepOrder i = 2 ^ k

/-- Every element of `2`-power order is conjugate to a representative with index in `co1TwoIdx`. -/
theorem co1_two_cover (g : Carrier .Co1) (k : ℕ) (hg : orderOf g = 2 ^ k) :
    ∃ i ∈ co1TwoIdx, IsConj (co1Rep i) g := by
  obtain ⟨i, hi⟩ := co1_conj_cover g
  refine ⟨i, ?_, hi⟩
  have h1 : co1RepOrder i = 2 ^ k := by
    rw [← co1Rep_orderOf, ← hg]
    obtain ⟨c, hc⟩ := isConj_iff.1 hi
    rw [← hc]
    exact ((MulAut.conj c).orderOf_eq _).symm
  simp only [co1TwoIdx, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨k, h1⟩

end CFSG.LeanEval.Ore.Co1S
