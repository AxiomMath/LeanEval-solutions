module

public import LeanEval.Ore.Sporadic.LyR3.A11.Classes

/-!
# `A₁₁` class data: the 43 classes with explicit representatives
-/

public section

namespace CFSG.LeanEval.Ore.LyA11

open Equiv Perm

/-- The 31 classes: the 29 even partitions (plain), then the 2 split twins (flag `true`). -/
@[expose] def spec : List (List ℕ × Bool) :=
  types.map (fun p => (p, false)) ++ [([11], true), ([7, 3, 1], true)]

theorem spec_length : spec.length = 31 := by decide

theorem spec_ok : ∀ q ∈ spec, q.1.sum = 11 ∧ Even ((pf q.1).sum + (pf q.1).length) ∧
    (q.2 = true → splitP q.1) := by decide

theorem spec_nodup : spec.Nodup := by decide

theorem pf_inj : ∀ a ∈ spec, ∀ b ∈ spec, a.1 ≠ b.1 →
    ((pf a.1 : List ℕ) : Multiset ℕ) ≠ ((pf b.1 : List ℕ) : Multiset ℕ) := by decide

theorem repOf_mem_alt {p : List ℕ} (hs : p.sum = 11) (hev : Even ((pf p).sum + (pf p).length)) :
    repOf 0 p ∈ alternatingGroup (Fin 11) := by
  rw [mem_alternatingGroup, Equiv.Perm.sign_of_cycleType, cycleType_repOf p 0 (by omega)]
  simp only [Multiset.sum_coe, Multiset.coe_card]
  exact hev.neg_one_pow

/-- The base representative: product of consecutive cycles. -/
@[expose] def baseRep (p : List ℕ) (hs : p.sum = 11) (hev : Even ((pf p).sum + (pf p).length)) :
    alternatingGroup (Fin 11) := ⟨repOf 0 p, repOf_mem_alt hs hev⟩

theorem cycleType_baseRep {p : List ℕ} (hs : p.sum = 11) (hev : Even ((pf p).sum + (pf p).length)) :
    ((baseRep p hs hev : alternatingGroup (Fin 11)) : Perm (Fin 11)).cycleType =
      ((pf p : List ℕ) : Multiset ℕ) := cycleType_repOf p 0 (by omega)

/-- Representative of the class `q ∈ spec` (twisted: conjugate by the transposition `(0 1)`). -/
@[expose] noncomputable def repQ (q : List ℕ × Bool) (hq : q ∈ spec) : alternatingGroup (Fin 11) :=
  if q.2 then conjAlt (swap 0 1) (baseRep q.1 (spec_ok q hq).1 (spec_ok q hq).2.1)
  else baseRep q.1 (spec_ok q hq).1 (spec_ok q hq).2.1

/-- Representative of the `j`-th class of `A₁₁`. -/
@[expose] noncomputable def repA (j : Fin 31) : alternatingGroup (Fin 11) :=
  repQ (spec[j.1]'(by rw [spec_length]; exact j.2)) (List.getElem_mem _)

theorem cycleType_repQ (q : List ℕ × Bool) (hq : q ∈ spec) :
    ((repQ q hq : alternatingGroup (Fin 11)) : Perm (Fin 11)).cycleType =
      ((pf q.1 : List ℕ) : Multiset ℕ) := by
  unfold repQ
  split_ifs
  · rw [coe_conjAlt, Equiv.Perm.cycleType_conj]
    exact cycleType_baseRep _ _
  · exact cycleType_baseRep _ _

/-- Orders of the centralisers `C_{A₁₁}(repA j)`. -/
@[expose] def cAj (j : Fin 31) : ℕ := cA (spec[j.1]'(by rw [spec_length]; exact j.2)).1

theorem cycleType_repA (j : Fin 31) :
    ((repA j : alternatingGroup (Fin 11)) : Perm (Fin 11)).cycleType =
      ((pf (spec[j.1]'(by rw [spec_length]; exact j.2)).1 : List ℕ) : Multiset ℕ) :=
  cycleType_repQ _ _

end CFSG.LeanEval.Ore.LyA11
