module

public import LeanEval.Ore.Sporadic.Co2.ExportDefs
public import LeanEval.Ore.Sporadic.Co2.Final
public import LeanEval.Ore.Sporadic.Co2.Orders
public import LeanEval.Ore.Sporadic.ClassCover
public import LeanEval.Ore.Sporadic.Co2.Assemble
public import CFSG.Sporadic.Co2

/-!
# Export: theorems about the `Co2` representatives (see `ExportDefs`)
-/

public section

-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0
set_option maxRecDepth 400000

namespace CFSG.LeanEval.Ore.Co2M

open CFSG.Sporadic.SmallF2 CFSG.Blueprint.NativeSporadic

theorem co2Rep_eq (i : Fin 60) : co2Rep i = eqvD.symm (Collect.rr i) := by
  unfold co2Rep
  congr 1
  have h1 := Classical.choose_spec (genL_evalWL hBD (co2RepWord i))
  have h2 := (Collect.rr_spec i).1
  have e : co2RepWord i = Collect.rwords.getD i [] := by
    simp only [co2RepWord, Collect.rwords_eq]
  rw [← e] at h2
  exact RepL.unique h1 h2 rfl

/-- Every element of `Co2` is conjugate to one of the 60 representatives. -/
theorem co2_conj_cover : ∀ g : Carrier .Co2, ∃ i : Fin 60, IsConj (co2Rep i) g := by
  intro g
  have hcard : Nat.card (Carrier .Co2) = 42305421312000 := CFSG.Sporadic.Co2.card_Co2
  haveI : Finite (Carrier .Co2) := Nat.finite_of_card_ne_zero (by rw [hcard]; norm_num)
  obtain ⟨i, hi⟩ := CFSG.LeanEval.Ore.exists_isConj_of_class_cover (G := Carrier .Co2)
    (fun i => eqvD.symm (Collect.rr i)) (fun i => Collect.cvals.getD i 0) Collect.hc_pos
    (fun i => (@card_centralizer_symm (Carrier .Co2) (J DD) inferInstance inferInstance eqvD
      (Collect.rr i)).trans_le (Collect.rr_spec i).2.1)
    (fun i j hij h => Collect.rr_conj_ne i j hij
      (@isConj_of_symm (Carrier .Co2) (J DD) inferInstance inferInstance eqvD _ _ h))
    (by rw [hcard]; exact Collect.hsum_ok) g
  exact ⟨i, by rw [co2Rep_eq]; exact hi⟩

/-- Orders of the representatives. -/
theorem co2Rep_orderOf : ∀ i : Fin 60, orderOf (co2Rep i) = co2RepOrder i := by
  intro i
  obtain ⟨hpos, h1, h2⟩ := ordersOK i
  unfold co2Rep
  refine (@orderOf_symm (Carrier .Co2) (J DD) inferInstance inferInstance eqvD _).trans ?_
  exact orderOf_of_data (Classical.choose_spec (genL_evalWL hBD (co2RepWord i))) _ hpos h1 h2

/-- Upper bounds for the centraliser orders (these are the true centraliser orders). -/
@[expose] def co2Cent (i : Fin 60) : ℕ := Collect.cvals.getD i 0

theorem co2_cent_le : ∀ i : Fin 60,
    Nat.card ↥(Subgroup.centralizer ({co2Rep i} : Set (Carrier .Co2))) ≤ co2Cent i := by
  intro i
  rw [co2Rep_eq]
  exact (@card_centralizer_symm (Carrier .Co2) (J DD) inferInstance inferInstance eqvD
      (Collect.rr i)).trans_le (Collect.rr_spec i).2.1

theorem co2_rep_not_conj : ∀ i j : Fin 60, i ≠ j → ¬ IsConj (co2Rep i) (co2Rep j) := by
  intro i j hij h
  rw [co2Rep_eq, co2Rep_eq] at h
  exact Collect.rr_conj_ne i j hij
    (@isConj_of_symm (Carrier .Co2) (J DD) inferInstance inferInstance eqvD _ _ h)

theorem co2_rep_commutator : ∀ i : Fin 60, co2Rep i ∈ commutatorSet (Carrier .Co2) := by
  intro i
  rw [co2Rep_eq]
  exact @comm_symm (Carrier .Co2) (J DD) inferInstance inferInstance eqvD _ (Collect.rr_spec i).2.2.1

/-- Indices of the classes of elements of `2`-power order (including the identity). -/
@[expose] def co2TwoIdx : Finset (Fin 60) :=
  Finset.univ.filter fun i => 2 ^ (co2RepOrder i).log2 = co2RepOrder i

/-- Every element of `2`-power order is conjugate to a representative with index in `co2TwoIdx`. -/
theorem co2_two_cover (g : Carrier .Co2) (k : ℕ) (hg : orderOf g = 2 ^ k) :
    ∃ i ∈ co2TwoIdx, IsConj (co2Rep i) g := by
  obtain ⟨i, hi⟩ := co2_conj_cover g
  refine ⟨i, ?_, hi⟩
  simp only [co2TwoIdx, Finset.mem_filter, Finset.mem_univ, true_and]
  have hord : orderOf g = orderOf (co2Rep i) :=
    @orderOf_eq_of_isConj (Carrier .Co2) inferInstance _ _ hi
  rw [← co2Rep_orderOf i, ← hord, hg, Nat.log2_two_pow]

/-- Letter convention: generators and words. `co2WordElt w` is the product `x₁ ⋯ xₙ` where letter `0`
is `co2GenA` (the first ATLAS standard generator) and letter `1` is `co2GenB`. -/
noncomputable def co2GenA : Carrier .Co2 := eqvD.symm (a DD)
noncomputable def co2GenB : Carrier .Co2 := eqvD.symm (b DD)

noncomputable def co2WordElt (w : List ℕ) : Carrier .Co2 :=
  (w.map fun x => if x = 0 then co2GenA else co2GenB).prod

/-- The same word evaluated in `J DD`. -/
noncomputable def jWord (w : List ℕ) : J DD := (w.map fun x => if x = 0 then a DD else b DD).prod

theorem repL_jWord (w : List ℕ) : RepL DD (evalWL DD w) (jWord w) := by
  induction w with
  | nil => simpa [evalWL, jWord] using repL_one
  | cons x w ih =>
    unfold evalWL
    simp only [jWord, List.map_cons, List.prod_cons]
    split_ifs
    · exact (repL_a hBD).mul ih
    · exact (repL_b hBD).mul ih

theorem co2Rep_eq_word (i : Fin 60) : co2Rep i = co2WordElt (co2RepWord i) := by
  have h1 := Classical.choose_spec (genL_evalWL hBD (co2RepWord i))
  have h2 := repL_jWord (co2RepWord i)
  have e : Classical.choose (genL_evalWL hBD (co2RepWord i)) = jWord (co2RepWord i) :=
    RepL.unique h1 h2 rfl
  unfold co2Rep
  rw [e]
  unfold co2WordElt jWord co2GenA co2GenB
  rw [map_list_prod, List.map_map]
  congr 1
  apply List.map_congr_left
  intro x _
  by_cases hx : x = 0
  · simp only [Function.comp_apply, hx, ↓reduceIte]
  · simp only [Function.comp_apply, hx, ↓reduceIte]


end CFSG.LeanEval.Ore.Co2M
