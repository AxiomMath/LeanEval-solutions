module

public import LeanEval.Ore.Sporadic.Co1.Bound

/-!
# One conjugacy class: commutator witness and centraliser bound
-/

public section

namespace CFSG.LeanEval.Ore.Co1S

open CFSG.Sporadic.Co1Schreier CFSG.HardMathSupport.Dickson.I271.TabCo1 CFSG.KC.Co1B CFSG.KC.Co1F2

theorem mrep_mulWK {A B : Nat} {g h : GL24} (ha : MRep (unpackR 24 A) g)
    (hb : MRep (unpackR 24 B) h) : MRep (unpackR 24 (mulWK A B)) (g * h) := by
  rw [← mulWK_unpack]
  exact ha.mul hb

theorem comm_of_pk {x y r : Ex}
    (hw : mulWK (mulWK r.pk y.pk) x.pk = mulWK x.pk y.pk) : r.g ∈ commutatorSet ↥GA := by
  refine ⟨x.g, y.g, ?_⟩
  have h1 := mrep_mulWK (mrep_mulWK r.mrep y.mrep) x.mrep
  have h2 := mrep_mulWK x.mrep y.mrep
  rw [hw] at h1
  have h3 : r.elt * y.elt * x.elt = x.elt * y.elt := h1.eq h2
  apply Subtype.ext
  show x.elt * y.elt * x.elt⁻¹ * y.elt⁻¹ = r.elt
  calc x.elt * y.elt * x.elt⁻¹ * y.elt⁻¹ = (r.elt * y.elt * x.elt) * x.elt⁻¹ * y.elt⁻¹ := by
        rw [h3]
    _ = r.elt := by group

/-- Class certificate soundness: `r` is a commutator in `GA` with `|C(r)| ≤ ∏ cnts`. -/
theorem class_sound {x y r : Ex} (n : Nat) {T0 T1 T2 : List Nat}
    (h0 : T0 = (tlP r.pk n).map fun M => tabB M 0) (h1 : T1 = (tlP r.pk n).map fun M => tabB M 1)
    (h2 : T2 = (tlP r.pk n).map fun M => tabB M 2) {base : List Nat} {conds : List (List Cond)}
    {cnts : List Nat} {span : List (Nat × Nat)} {comb : List Nat}
    (hw : mulWK (mulWK r.pk y.pk) x.pk = mulWK x.pk y.pk)
    (hcon : conds.length = base.length) (hcnt : cnts.length = base.length)
    (hl : ∀ i < base.length, levelP n (tlP r.pk n) T0 T1 T2 base conds cnts i = true)
    (hsp : spanOK ((tlP r.pk n).map (unpackR 24)).toArray n base span comb = true) :
    r.g ∈ commutatorSet ↥GA ∧ Nat.card ↥(Subgroup.centralizer ({r.g} : Set ↥GA)) ≤ cnts.prod := by
  refine ⟨comm_of_pk hw, ?_⟩
  rw [card_centralizer_GA_eq_inf]
  have hcs : colsOf (powList r.rows n) = ((tlP r.pk n).map (unpackR 24)).toArray := cs_pack r.pk n
  exact card_cent_le_fast r.mrep n hcs (tlP_length _ _) h0 h1 h2 hcon hcnt hl (by rw [hcs]; exact hsp)

end CFSG.LeanEval.Ore.Co1S
