module

public import LeanEval.Ore.Sporadic.Co1.Fast
public import LeanEval.Ore.Sporadic.Co1.Tab

/-!
# Table-based fast level check

`levelP` is `levelV` with the matrix applications done by `ap3` lookups (about ten times fewer
kernel operations); `levelV_of_levelP` shows it implies the `vmF`-based version.
-/

public section

namespace CFSG.LeanEval.Ore.Co1S

open CFSG.KC.Co1BBound CFSG.KC.M1F2 CFSG.KC.Co1BSpin CFSG.KC.Co1F2 CFSG.Sporadic.SmallF2.Native
  CFSG.HardMathSupport.Dickson.I271.TabCo1 CertificateChecks.KernelCo1B

@[expose] noncomputable def vmQ (nT : Nat) (T0 T1 T2 : List Nat) (a x : Nat) : Nat :=
  if a < nT then ap3 (T0.getD a 0) (T1.getD a 0) (T2.getD a 0) x else 0

@[expose] noncomputable def combQ (nT : Nat) (T0 T1 T2 : List Nat) (S : List Nat) (F x : Nat) : Nat :=
  S.foldl (fun acc a => acc ^^^ vmQ nT T0 T1 T2 a x) F

@[expose] noncomputable def storeQ (nT : Nat) (TL T0 T1 T2 b : List Nat) (u : Nat)
    (conds : List Cond) : List (List Nat) :=
  conds.map fun c => typK Bound17591.XB (combQ nT T0 T1 T2 c.1 (fP nT TL b c.2) u) ::
    fP nT TL b c.2 :: c.1

@[expose] noncomputable def condsQ (nT : Nat) (T0 T1 T2 : List Nat) (CF : List (List Nat))
    (x : Nat) : Bool :=
  CF.all fun c => Nat.beq (typK Bound17591.XB (combQ nT T0 T1 T2 c.tail.tail (c.tail.headD 0) x))
    (c.headD 0)

/-- Count of the candidates of level `i` in the vector blocks `a, …, a+m-1`. -/
@[expose] noncomputable def lvlCnt (nT : Nat) (TL T0 T1 T2 base : List Nat)
    (conds : List (List Cond)) (i a m : Nat) : Nat :=
  cntTabK (condsQ nT T0 T1 T2 (storeQ nT TL T0 T1 T2 (base.take i) (base.getD i 0)
    (conds.getD i []))) CertificateChecks.KernelCo1B.CV.F a m

/-- The table-based fast level check (tables `T0 T1 T2` are the byte tables of the packed powers
`TL`, checked once per class). -/
@[expose] noncomputable def levelP (nT : Nat) (TL T0 T1 T2 base : List Nat)
    (conds : List (List Cond)) (cnts : List Nat) (i : Nat) : Bool :=
  memK Bound17591.XB (base.getD i 0) &&
    Nat.ble (lvlCnt nT TL T0 T1 T2 base conds i 0 117) (cnts.getD i 0)

theorem split4 (p : Nat → Bool) (F : Nat → Nat) :
    cntTabK p F 0 117 = cntTabK p F 88 29 + cntTabK p F 59 29 + cntTabK p F 30 29 +
      cntTabK p F 0 30 := by
  have h1 := Bound17591.cntTab_add p F 0 30 87
  have h2 := Bound17591.cntTab_add p F 30 29 58
  have h3 := Bound17591.cntTab_add p F 59 29 29
  simp only [Nat.zero_add] at h1
  rw [show (30 + 87 : Nat) = 117 from rfl] at h1
  rw [show (29 + 58 : Nat) = 87 from rfl] at h2
  rw [show (29 + 29 : Nat) = 58 from rfl] at h3
  rw [h1, h2, h3]

/-- A level check from four chunk counts. -/
theorem levelP_of_chunks {nT : Nat} {TL T0 T1 T2 base : List Nat} {conds : List (List Cond)}
    {cnts : List Nat} {i c1 c2 c3 c4 : Nat}
    (hm : memK Bound17591.XB (base.getD i 0) = true)
    (h1 : Nat.beq (lvlCnt nT TL T0 T1 T2 base conds i 0 30) c1 = true)
    (h2 : Nat.beq (lvlCnt nT TL T0 T1 T2 base conds i 30 29) c2 = true)
    (h3 : Nat.beq (lvlCnt nT TL T0 T1 T2 base conds i 59 29) c3 = true)
    (h4 : Nat.beq (lvlCnt nT TL T0 T1 T2 base conds i 88 29) c4 = true)
    (hs : Nat.ble (c4 + c3 + c2 + c1) (cnts.getD i 0) = true) :
    levelP nT TL T0 T1 T2 base conds cnts i = true := by
  unfold levelP
  rw [hm, Bool.true_and]
  have e : lvlCnt nT TL T0 T1 T2 base conds i 0 117 = c4 + c3 + c2 + c1 := by
    unfold lvlCnt
    rw [split4]
    unfold lvlCnt at h1 h2 h3 h4
    rw [Nat.eq_of_beq_eq_true h1, Nat.eq_of_beq_eq_true h2, Nat.eq_of_beq_eq_true h3,
      Nat.eq_of_beq_eq_true h4]
  rw [e]
  exact hs

variable {TL : List Nat}

theorem vmQ_eq {x : Nat} (hx : x < 2 ^ 24) (a : Nat) :
    vmQ TL.length (TL.map fun M => tabB M 0) (TL.map fun M => tabB M 1)
      (TL.map fun M => tabB M 2) a x = vmP TL.length TL a x := by
  unfold vmQ vmP
  by_cases ha : a < TL.length
  · rw [if_pos ha, if_pos ha]
    have hl : a < (TL.map fun M => tabB M 0).length := by simpa using ha
    simp only [List.getD_eq_getElem _ _ ha, List.getD_eq_getElem _ _ hl,
      List.getElem_map]
    have h1 : a < (TL.map fun M => tabB M 1).length := by simpa using ha
    have h2 : a < (TL.map fun M => tabB M 2).length := by simpa using ha
    simp only [List.getD_eq_getElem _ _ h1, List.getD_eq_getElem _ _ h2, List.getElem_map]
    exact ap3_eq _ x hx
  · rw [if_neg ha, if_neg ha]

theorem combQ_eq {x : Nat} (hx : x < 2 ^ 24) (S : List Nat) :
    ∀ F, combQ TL.length (TL.map fun M => tabB M 0) (TL.map fun M => tabB M 1)
      (TL.map fun M => tabB M 2) S F x = combP TL.length TL S F x := by
  induction S with
  | nil => intro F; rfl
  | cons a S ih =>
    intro F
    unfold combQ combP at ih ⊢
    simp only [List.foldl_cons]
    rw [vmQ_eq hx]
    exact ih _

theorem storeQ_eq {u : Nat} (hu : u < 2 ^ 24) (b : List Nat) (conds : List Cond) :
    storeQ TL.length TL (TL.map fun M => tabB M 0) (TL.map fun M => tabB M 1)
      (TL.map fun M => tabB M 2) b u conds = storeP TL.length TL b u conds := by
  unfold storeQ storeP
  congr 1
  funext c
  rw [combQ_eq hu]

theorem condsQ_eq {x : Nat} (hx : x < 2 ^ 24) (CF : List (List Nat)) :
    condsQ TL.length (TL.map fun M => tabB M 0) (TL.map fun M => tabB M 1)
      (TL.map fun M => tabB M 2) CF x = condsP TL.length TL CF x := by
  unfold condsQ condsP
  congr 1
  funext c
  rw [combQ_eq hx]

theorem levelV_of_levelP {T0 T1 T2 : List Nat} (h0 : T0 = TL.map fun M => tabB M 0)
    (h1 : T1 = TL.map fun M => tabB M 1) (h2 : T2 = TL.map fun M => tabB M 2)
    (base : List Nat) (conds : List (List Cond)) (cnts : List Nat) (i : Nat)
    (h : levelP TL.length TL T0 T1 T2 base conds cnts i = true) :
    levelV TL.length TL base conds cnts i = true := by
  subst h0 h1 h2
  unfold levelP lvlCnt at h
  unfold levelV
  simp only [Bool.and_eq_true] at h ⊢
  obtain ⟨hm, hc⟩ := h
  refine ⟨hm, ?_⟩
  have hu : base.getD i 0 < 2 ^ 24 :=
    lt_of_mem_certVecs (Bound17591.mem_of_memK hm)
  rw [storeQ_eq hu] at hc
  have hcnt : cntTabK (condsQ TL.length (TL.map fun M => tabB M 0) (TL.map fun M => tabB M 1)
        (TL.map fun M => tabB M 2)
        (storeP TL.length TL (base.take i) (base.getD i 0) (conds.getD i [])))
        CertificateChecks.KernelCo1B.CV.F 0 117 =
      cntTabK (condsP TL.length TL
        (storeP TL.length TL (base.take i) (base.getD i 0) (conds.getD i [])))
        CertificateChecks.KernelCo1B.CV.F 0 117 := by
    rw [← Bound17591.filter_length, ← Bound17591.filter_length]
    exact congrArg List.length (List.filter_congr fun x hx => condsQ_eq (lt_of_mem_certVecs hx) _)
  rw [hcnt] at hc
  exact hc

end CFSG.LeanEval.Ore.Co1S
