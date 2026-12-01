module

public import LeanEval.Ore.Sporadic.Co1.Q4.Spec
public import LeanEval.Ore.Sporadic.Co1.FastQ
public import LeanEval.Ore.Sporadic.Co1.Bound

/-!
# Table-based fast level check with the refined type `typ4` (copy of `Fast`, `FastQ`, `Bound`)
-/

public section

namespace CFSG.LeanEval.Ore.Co1S

open CFSG.KC.Co1BBound CFSG.KC.M1F2 CFSG.KC.Co1BSpin CFSG.KC.Co1F2 CFSG.Sporadic.SmallF2.Native
  CFSG.HardMathSupport.Dickson.I271.TabCo1 CertificateChecks.KernelCo1B

@[expose] noncomputable def storeP4 (nT : Nat) (TL b : List Nat) (u : Nat)
    (conds : List Cond) : List (List Nat) :=
  conds.map fun c => typ4K (combP nT TL c.1 (fP nT TL b c.2) u) :: fP nT TL b c.2 :: c.1

@[expose] noncomputable def condsP4 (nT : Nat) (TL : List Nat) (CF : List (List Nat)) (x : Nat) : Bool :=
  CF.all fun c => Nat.beq (typ4K (combP nT TL c.tail.tail (c.tail.headD 0) x)) (c.headD 0)

@[expose] noncomputable def levelV4 (nT : Nat) (TL base : List Nat) (conds : List (List Cond))
    (cnts : List Nat) (i : Nat) : Bool :=
  memK Bound17591.XB (base.getD i 0) &&
    Nat.ble (cntTabK (condsP4 nT TL (storeP4 nT TL (base.take i) (base.getD i 0) (conds.getD i [])))
      CertificateChecks.KernelCo1B.CV.F 0 117) (cnts.getD i 0)

variable {cs : Array (Array Nat)} {TL : List Nat}

theorem conds_all_eq4 (hcs : cs = (TL.map (unpackR 24)).toArray) (b : List Nat) (u x : Nat) :
    ∀ conds : List Cond,
    conds.all (fun c => typ4N (xsSet ()) (combN cs c.1 (fN cs b c.2) x) ==
      typ4N (xsSet ()) (combN cs c.1 (fN cs b c.2) u)) =
      condsP4 TL.length TL (storeP4 TL.length TL b u conds) x := by
  intro conds
  unfold condsP4 storeP4
  rw [List.all_map]
  congr 1
  funext c
  simp only [Function.comp, List.tail_cons, List.headD_cons]
  rw [typ4N_eq_K, typ4N_eq_K, combN_eq hcs, combN_eq hcs, fN_eq hcs, beq_nat']

theorem lvlOK4_of_levelV4 (hcs : cs = (TL.map (unpackR 24)).toArray) (base : List Nat)
    (conds : List (List Cond)) (cnts : List Nat) (i : Nat)
    (h : levelV4 TL.length TL base conds cnts i = true) :
    lvlOK4 (xsSet ()) cs base i (conds.getD i []) (cnts.getD i 0) = true := by
  unfold levelV4 at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨hm, hc⟩ := h
  unfold lvlOK4 candList4
  rw [Bound17591.mem_eq, hm, Bool.true_and]
  rw [Bound17591.foldl_filter (fun (c : Cond) x =>
    typ4N (xsSet ()) (combN cs c.1 (fN cs (base.take i) c.2) x) ==
    typ4N (xsSet ()) (combN cs c.1 (fN cs (base.take i) c.2) (base.getD i 0)))]
  simp only [conds_all_eq4 hcs]
  rw [Bound17591.filter_length]
  exact decide_eq_true (Nat.le_of_ble_eq_true hc)

/-! ### table-based version -/

@[expose] noncomputable def storeQ4 (nT : Nat) (TL T0 T1 T2 b : List Nat) (u : Nat)
    (conds : List Cond) : List (List Nat) :=
  conds.map fun c => typ4K (combQ nT T0 T1 T2 c.1 (fP nT TL b c.2) u) ::
    fP nT TL b c.2 :: c.1

@[expose] noncomputable def condsQ4 (nT : Nat) (T0 T1 T2 : List Nat) (CF : List (List Nat))
    (x : Nat) : Bool :=
  CF.all fun c => Nat.beq (typ4K (combQ nT T0 T1 T2 c.tail.tail (c.tail.headD 0) x))
    (c.headD 0)

@[expose] noncomputable def lvlCnt4 (nT : Nat) (TL T0 T1 T2 base : List Nat)
    (conds : List (List Cond)) (i a m : Nat) : Nat :=
  cntTabK (condsQ4 nT T0 T1 T2 (storeQ4 nT TL T0 T1 T2 (base.take i) (base.getD i 0)
    (conds.getD i []))) CertificateChecks.KernelCo1B.CV.F a m

@[expose] noncomputable def levelP4 (nT : Nat) (TL T0 T1 T2 base : List Nat)
    (conds : List (List Cond)) (cnts : List Nat) (i : Nat) : Bool :=
  memK Bound17591.XB (base.getD i 0) &&
    Nat.ble (lvlCnt4 nT TL T0 T1 T2 base conds i 0 117) (cnts.getD i 0)

theorem levelP4_of_chunks {nT : Nat} {TL T0 T1 T2 base : List Nat} {conds : List (List Cond)}
    {cnts : List Nat} {i c1 c2 c3 c4 : Nat}
    (hm : memK Bound17591.XB (base.getD i 0) = true)
    (h1 : Nat.beq (lvlCnt4 nT TL T0 T1 T2 base conds i 0 30) c1 = true)
    (h2 : Nat.beq (lvlCnt4 nT TL T0 T1 T2 base conds i 30 29) c2 = true)
    (h3 : Nat.beq (lvlCnt4 nT TL T0 T1 T2 base conds i 59 29) c3 = true)
    (h4 : Nat.beq (lvlCnt4 nT TL T0 T1 T2 base conds i 88 29) c4 = true)
    (hs : Nat.ble (c4 + c3 + c2 + c1) (cnts.getD i 0) = true) :
    levelP4 nT TL T0 T1 T2 base conds cnts i = true := by
  unfold levelP4
  rw [hm, Bool.true_and]
  have e : lvlCnt4 nT TL T0 T1 T2 base conds i 0 117 = c4 + c3 + c2 + c1 := by
    unfold lvlCnt4
    rw [split4]
    unfold lvlCnt4 at h1 h2 h3 h4
    rw [Nat.eq_of_beq_eq_true h1, Nat.eq_of_beq_eq_true h2, Nat.eq_of_beq_eq_true h3,
      Nat.eq_of_beq_eq_true h4]
  rw [e]
  exact hs

theorem storeQ4_eq {u : Nat} (hu : u < 2 ^ 24) (b : List Nat) (conds : List Cond) :
    storeQ4 TL.length TL (TL.map fun M => tabB M 0) (TL.map fun M => tabB M 1)
      (TL.map fun M => tabB M 2) b u conds = storeP4 TL.length TL b u conds := by
  unfold storeQ4 storeP4
  congr 1
  funext c
  rw [combQ_eq hu]

theorem condsQ4_eq {x : Nat} (hx : x < 2 ^ 24) (CF : List (List Nat)) :
    condsQ4 TL.length (TL.map fun M => tabB M 0) (TL.map fun M => tabB M 1)
      (TL.map fun M => tabB M 2) CF x = condsP4 TL.length TL CF x := by
  unfold condsQ4 condsP4
  congr 1
  funext c
  rw [combQ_eq hx]

theorem levelV4_of_levelP4 {T0 T1 T2 : List Nat} (h0 : T0 = TL.map fun M => tabB M 0)
    (h1 : T1 = TL.map fun M => tabB M 1) (h2 : T2 = TL.map fun M => tabB M 2)
    (base : List Nat) (conds : List (List Cond)) (cnts : List Nat) (i : Nat)
    (h : levelP4 TL.length TL T0 T1 T2 base conds cnts i = true) :
    levelV4 TL.length TL base conds cnts i = true := by
  subst h0 h1 h2
  unfold levelP4 lvlCnt4 at h
  unfold levelV4
  simp only [Bool.and_eq_true] at h ⊢
  obtain ⟨hm, hc⟩ := h
  refine ⟨hm, ?_⟩
  have hu : base.getD i 0 < 2 ^ 24 :=
    lt_of_mem_certVecs (Bound17591.mem_of_memK hm)
  rw [storeQ4_eq hu] at hc
  have hcnt : cntTabK (condsQ4 TL.length (TL.map fun M => tabB M 0) (TL.map fun M => tabB M 1)
        (TL.map fun M => tabB M 2)
        (storeP4 TL.length TL (base.take i) (base.getD i 0) (conds.getD i [])))
        CertificateChecks.KernelCo1B.CV.F 0 117 =
      cntTabK (condsP4 TL.length TL
        (storeP4 TL.length TL (base.take i) (base.getD i 0) (conds.getD i [])))
        CertificateChecks.KernelCo1B.CV.F 0 117 := by
    rw [← Bound17591.filter_length, ← Bound17591.filter_length]
    exact congrArg List.length (List.filter_congr fun x hx => condsQ4_eq (lt_of_mem_certVecs hx) _)
  rw [hcnt] at hc
  exact hc

end CFSG.LeanEval.Ore.Co1S
