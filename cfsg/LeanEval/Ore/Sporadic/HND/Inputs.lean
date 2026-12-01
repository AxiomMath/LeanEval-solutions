module

public import LeanEval.Ore.Sporadic.HND.Model
public import LeanEval.Ore.Sporadic.HND.Data
public import LeanEval.Ore.Sporadic.HNCls.Interface

/-!
# HN: the remaining inputs of the 54-class partition proof

The fusion classes (`fixTab i > 0`, 27 classes) are handled by `HNCls.Interface` (HN-C: sorried inputs
`bridge_kW`, `hconj_all`, `hkit_all`, `hbaseord_all`).  Element orders are proved in `OrderRw`.
What remains is collected in `HNInputs` (single sorried statement `hn_inputs`):

* `hcent0` (9e2f97e9 / 35e0ba62): `|C(rep i)| ≤ c_i` for the 27 classes with no fixed point;
* `hcomm0` (f8de26a9): their representatives are commutators;
* `hnc`: non-conjugacy of classes with equal order and equal number of fixed points.

Classes are indexed `0..53` in the order of GAP's `CharacterTable("HN")`.
-/

public section

namespace CFSG.LeanEval.Ore.HND

open CFSG.Sporadic.HNSchreier CFSG.LeanEval.Ore.HNCls

/-- the representative of class `i`: `wordPH (repW i)`, `repW i = (rwBase i)^(rwK i)` -/
@[expose] noncomputable def repP (i : Fin 54) : PH := wordPH (repW i)

/-- twin pairs settled in `Twins.lean` (fusion double count for 5a/5e, 10b/10f, 35a/35b; Sylow for 19a/19b) -/
@[expose] def solvedPair (i j : Fin 54) : Bool :=
  [((8 : Fin 54), (12 : Fin 54)), (21, 25), (50, 51), (36, 37)].any fun p =>
    (p.1 == i && p.2 == j) || (p.1 == j && p.2 == i)

structure HNInputs : Prop where
  /-- (9e2f97e9, 35e0ba62) centraliser bounds for the 27 non-fusing classes -/
  hcent0 : ∀ i, fixTab i = 0 → Nat.card (Subgroup.centralizer {repP i}) ≤ cTab i
  /-- (f8de26a9) the representatives of the non-fusing classes are commutators -/
  hcomm0 : ∀ i, fixTab i = 0 → repP i ∈ commutatorSet PH
  /-- non-conjugacy of classes with equal order and equal fixed-point number (twins and the like) -/
  hnc : ∀ i j, i ≠ j → ordTab i = ordTab j → fixTab i = fixTab j → solvedPair i j = false →
    ¬ IsConj (repP i) (repP j)

end CFSG.LeanEval.Ore.HND
