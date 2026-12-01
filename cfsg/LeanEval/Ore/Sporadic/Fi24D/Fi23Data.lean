module

public import LeanEval.Ore.Sporadic.Fi24D.Words
public import LeanEval.Ore.Sporadic.Fi24K.Fusion
public import LeanEval.Ore.Sporadic.Fi23.RepWords4
public import LeanEval.Ore.Sporadic.Fi24S3.All

/-!
# Fi24-D: sorried inputs from the Fi23 side

* `fi23_class_data` (**SORRIED**, to be supplied by Fi23-B, branch `s-Fi23-cls`): 98 pairwise
  non-conjugate elements of `Fi23.J` (ATLAS/CTblLib class order, names as in `Table.lean`'s
  `fi23CentL`) with `|C(r j)| ≤ fi23CentT j`.
* `fusion_hk` (**SORRIED**, to be supplied by Fi24-A's fusion pipeline `tools/pipeline.py`): for each
  Fi24' class `i` meeting Fi23 and each Fi23 class `a` fusing into it, the image of `fi23R` in
  `M ≤ J` is `J`-conjugate to `rep i`.
-/

public section

namespace CFSG.LeanEval.Ore.Fi24D

open CFSG.Sporadic.Fi24 CFSG.LeanEval.Ore.Fi24K

/-- the explicit Fi23 class representatives -/
noncomputable def fi23R (a : Fin 98) : CFSG.Sporadic.Fi23.J :=
  CFSG.Sporadic.Fi23.wordJ (CFSG.LeanEval.Ore.Fi23S.Wa a)

theorem fi23R_nonconj : ∀ a b, a ≠ b → ¬ IsConj (fi23R a) (fi23R b) :=
  CFSG.LeanEval.Ore.Fi23S.fi23_class_data_w.1

theorem fi23R_cent : ∀ j, Nat.card (Subgroup.centralizer {fi23R j}) ≤ fi23CentT j := fun j => by
  have h := CFSG.LeanEval.Ore.Fi23S.fi23_class_data_w.2 j
  have e : fi23CentT j = CFSG.LeanEval.Ore.Fi23S.Asm.atlasCent.getD j 1 := rfl
  rw [e]; exact h

/-- Fi23 class data. -/
theorem fi23_class_data : ∃ r : Fin 98 → CFSG.Sporadic.Fi23.J,
    (∀ a b, a ≠ b → ¬ IsConj (r a) (r b)) ∧
    ∀ j, Nat.card (Subgroup.centralizer {r j}) ≤ fi23CentT j :=
  ⟨fi23R, fi23R_nonconj, fi23R_cent⟩

/-- Conjugation witnesses `Fi23 class ↦ Fi24' rep`. -/
theorem fusion_hk (i : Fin 108) (a : Fin (fusT i).length) :
    IsConj ((fi23EquivM.symm (fi23R (fusIdx i a)) : M) : J) (rep i) := by
  have e : fi23EquivM.symm (fi23R (fusIdx i a)) = CFSG.LeanEval.Ore.Fi24K.liftM
      (CFSG.LeanEval.Ore.Fi23S.Wa (fusIdx i a)) := by
    rw [fi23R, ← fi23EquivM_liftM, MulEquiv.symm_apply_apply]
  rw [e]; exact CFSG.LeanEval.Ore.Fi24S3.fusion_S3 i a

end CFSG.LeanEval.Ore.Fi24D
