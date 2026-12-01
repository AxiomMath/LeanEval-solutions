module

public import LeanEval.Ore.Sporadic.Co1.Q4.Fast
public import LeanEval.Ore.Sporadic.Co1.Class

/-!
# One conjugacy class with the refined type `typ4`: commutator witness and centraliser bound
-/

public section

namespace CFSG.LeanEval.Ore.Co1S

open CFSG.KC.Co1BBound CFSG.KC.M1F2 CFSG.KC.Co1BSpin CFSG.KC.Co1F2 CFSG.Sporadic.SmallF2.Native
  CFSG.HardMathSupport.Dickson.I271.TabCo1 CertificateChecks.KernelCo1B CFSG.Sporadic.Co1Schreier
  CFSG.KC.Co1B

/-- Centraliser bound from the fast level checks with `typ4`. -/
theorem card_cent_le_fast4 {k : GL24} {R : Native.Rows} (rk : MRep R k) (n : Nat) {TL : List Nat}
    (hcs : colsOf (powList R n) = (TL.map (unpackR 24)).toArray) (hTL : TL.length = n)
    {T0 T1 T2 : List Nat} (h0 : T0 = TL.map fun M => tabB M 0)
    (h1 : T1 = TL.map fun M => tabB M 1) (h2 : T2 = TL.map fun M => tabB M 2)
    {base : List Nat} {conds : List (List Cond)} {cnts : List Nat} {span : List (Nat × Nat)}
    {comb : List Nat} (hcon : conds.length = base.length) (hcnt : cnts.length = base.length)
    (hl : ∀ i < base.length, levelP4 n TL T0 T1 T2 base conds cnts i = true)
    (hsp : spanOK (colsOf (powList R n)) n base span comb = true) :
    Nat.card ↥(Subgroup.centralizer ({k} : Set GL24) ⊓ GA) ≤ cnts.prod := by
  refine card_inf_GA_le_of_powBound4 rk n (conds := conds) (cnts := cnts) (span := span)
    (comb := comb) (base := base) ?_
  unfold boundOK4
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range]
  refine ⟨⟨⟨⟨colsOf_size R n, hcon⟩, hcnt⟩, fun i hi => ?_⟩, hsp⟩
  subst hTL
  exact lvlOK4_of_levelV4 hcs base conds cnts i
    (levelV4_of_levelP4 h0 h1 h2 base conds cnts i (hl i hi))

/-- Class certificate soundness with `typ4`. -/
theorem class_sound4 {x y r : Ex} (n : Nat) {T0 T1 T2 : List Nat}
    (h0 : T0 = (tlP r.pk n).map fun M => tabB M 0) (h1 : T1 = (tlP r.pk n).map fun M => tabB M 1)
    (h2 : T2 = (tlP r.pk n).map fun M => tabB M 2) {base : List Nat} {conds : List (List Cond)}
    {cnts : List Nat} {span : List (Nat × Nat)} {comb : List Nat}
    (hw : mulWK (mulWK r.pk y.pk) x.pk = mulWK x.pk y.pk)
    (hcon : conds.length = base.length) (hcnt : cnts.length = base.length)
    (hl : ∀ i < base.length, levelP4 n (tlP r.pk n) T0 T1 T2 base conds cnts i = true)
    (hsp : spanOK ((tlP r.pk n).map (unpackR 24)).toArray n base span comb = true) :
    r.g ∈ commutatorSet ↥GA ∧ Nat.card ↥(Subgroup.centralizer ({r.g} : Set ↥GA)) ≤ cnts.prod := by
  refine ⟨comm_of_pk hw, ?_⟩
  rw [card_centralizer_GA_eq_inf]
  have hcs : colsOf (powList r.rows n) = ((tlP r.pk n).map (unpackR 24)).toArray := cs_pack r.pk n
  exact card_cent_le_fast4 r.mrep n hcs (tlP_length _ _) h0 h1 h2 hcon hcnt hl (by rw [hcs]; exact hsp)

end CFSG.LeanEval.Ore.Co1S
