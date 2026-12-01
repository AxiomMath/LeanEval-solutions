module

public import LeanEval.Ore.Sporadic.Co1.FastQ
public import LeanEval.Ore.Sporadic.Co1.Rows
public import CFSG.Certificates.Kernel.Co1BTrSound

/-!
# From the fast level checks to the centraliser bound

All matrices are given by packed `Nat`s; `tlP M n` is the list of packed transposed powers of `M`.
-/

public section

namespace CFSG.LeanEval.Ore.Co1S

open CFSG.KC.Co1BBound CFSG.KC.M1F2 CFSG.KC.Co1BSpin CFSG.KC.Co1F2 CFSG.KC.Co1B CFSG.Sporadic.SmallF2.Native
  CFSG.HardMathSupport.Dickson.I271.TabCo1 CertificateChecks.KernelCo1B CFSG.Sporadic.Co1Schreier

/-- Packed transposed powers `M^0, …, M^(n-1)`. -/
@[expose] noncomputable def tlP (M n : Nat) : List Nat :=
  (List.range n).map fun e => CFSG.KC.Co1F2.trK 24 (powWK M e)

theorem tlP_length (M n : Nat) : (tlP M n).length = n := by simp [tlP]

theorem cs_pack (M n : Nat) :
    colsOf (powList (unpackR 24 M) n) = ((tlP M n).map (unpackR 24)).toArray := by
  simp only [colsOf, powList, tlP, List.map_map, List.map_toArray, Function.comp_def,
    CFSG.KC.Co1BSpin.pow_unpack', CFSG.KC.F2W.transposeRows_unpackR]

theorem colsOf_size (R : Native.Rows) (n : Nat) : (colsOf (powList R n)).size = n := by
  simp [colsOf, powList]

/-- Centraliser bound from the fast level checks. -/
theorem card_cent_le_fast {k : GL24} {R : Native.Rows} (rk : MRep R k) (n : Nat) {TL : List Nat}
    (hcs : colsOf (powList R n) = (TL.map (unpackR 24)).toArray) (hTL : TL.length = n)
    {T0 T1 T2 : List Nat} (h0 : T0 = TL.map fun M => tabB M 0)
    (h1 : T1 = TL.map fun M => tabB M 1) (h2 : T2 = TL.map fun M => tabB M 2)
    {base : List Nat} {conds : List (List Cond)} {cnts : List Nat} {span : List (Nat × Nat)}
    {comb : List Nat} (hcon : conds.length = base.length) (hcnt : cnts.length = base.length)
    (hl : ∀ i < base.length, levelP n TL T0 T1 T2 base conds cnts i = true)
    (hsp : spanOK (colsOf (powList R n)) n base span comb = true) :
    Nat.card ↥(Subgroup.centralizer ({k} : Set GL24) ⊓ GA) ≤ cnts.prod := by
  refine card_inf_GA_le_of_powBound rk n (conds := conds) (cnts := cnts) (span := span)
    (comb := comb) (base := base) ?_
  unfold boundOK
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range]
  refine ⟨⟨⟨⟨colsOf_size R n, hcon⟩, hcnt⟩, fun i hi => ?_⟩, hsp⟩
  subst hTL
  exact lvlOK_of_levelV hcs base conds cnts i
    (levelV_of_levelP h0 h1 h2 base conds cnts i (hl i hi))

end CFSG.LeanEval.Ore.Co1S
