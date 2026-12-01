module

public import LeanEval.Ore.Sporadic.CertKitFast.SLP

/-!
# CertKitFast: the certificate data structure and its Boolean checks

A `CertData` bundles the generated data; every `*OK` function below is a Boolean that is
kernel-evaluated (`decide +kernel`) for a concrete literal `CertData`.
-/

public section

namespace CFSG.LeanEval.Ore.CertKitFast

open Equiv CFSG.LeanEval.Ore.Sporadic

/-- Generated data.  Points `0..n-1`, base `0..m-1`, `K` non-identity class representatives.
Codes are base-`n` digit codes of permutations (`cd`). -/
structure CertData where
  n : ℕ
  E : Enc n
  m : ℕ
  K : ℕ
  pw : ℕ
  order : ℕ
  LB : ℕ
  LT : LTree
  CA : ℕ
  CAi : ℕ
  CB : ℕ
  CBi : ℕ
  prog : List (ℕ × ℕ × ℕ)
  Tidx : List (List ℕ)
  Olit : List (List ℕ)
  repNode : List ℕ
  xNode : List ℕ
  yNode : List ℕ
  ordL : List ℕ
  Aall : List (List (List ℕ))
  PWlit : List (List ℕ)
  TsLit : List (List ℕ)
  /-- Per class: `(e, Fix(g^e))` for the fixed-point profile pruning. -/
  FXlit : List (List (ℕ × List ℕ))
  /-- Bits per label in the profile sums (`n < 2 ^ FXs`). -/
  FXs : ℕ
  /-- Per class: numbers of fixed points of the powers `g^e`, `e < pw`. -/
  FC : List (List ℕ) := []

/-- `[cur, c·cur, c²·cur, …]` (`j` terms), in codes. -/
@[expose] def powL {n : ℕ} (E : Enc n) (c : ℕ) : ℕ → ℕ → List ℕ
  | 0, _ => []
  | j + 1, cur => cur :: powL E c j (E.mc c cur)

namespace CertData

variable (D : CertData)

@[expose] def lab (p q : ℕ) : ℕ := labf D.LB D.LT p q

@[expose] def E0 : List (ℕ × ℕ) :=
  [(D.E.idC, D.E.idC), (D.CA, D.CAi), (D.CB, D.CBi)]

@[expose] def Eall : List (ℕ × ℕ) := slpEval D.E D.E0 D.prog

@[expose] def TsOf (i : ℕ) : List ℕ :=
  (D.Tidx.getD i []).map fun k => (D.Eall.getD k (D.E.idC, D.E.idC)).1

/-- The labelling is invariant under both generators. -/
@[expose] def labInvRow (p : ℕ) : Bool :=
  (List.range D.n).all fun q =>
    D.lab (D.E.dg D.CA p) (D.E.dg D.CA q) == D.lab p q &&
    D.lab (D.E.dg D.CB p) (D.E.dg D.CB q) == D.lab p q

@[expose] def labInvOK : Bool := (List.range D.n).all D.labInvRow

/-- Every point of each orbit list is the image of the base point under a listed transversal. -/
@[expose] def coverOK : Bool :=
  (List.range D.m).all fun i => (D.Olit.getD i []).all fun q => (D.TsOf i).any fun t =>
    D.E.dg t i == q && (List.range i).all fun j => D.E.dg t j == j

/-- `coverOK` stated on the literal transversal lists. -/
@[expose] def coverLevel (i : ℕ) : Bool :=
  (D.Olit.getD i []).all fun q => (D.TsLit.getD i []).any fun t =>
    D.E.dg t i == q && (List.range i).all fun j => D.E.dg t j == j

@[expose] def coverOKL : Bool := (List.range D.m).all D.coverLevel

@[expose] def TsLevel (i : ℕ) : Bool := D.TsLit.getD i [] == D.TsOf i

@[expose] def TsOK : Bool := (List.range D.m).all D.TsLevel

@[expose] def repC (k : ℕ) : ℕ := (D.PWlit.getD k []).getD 1 0

@[expose] def ordK (j k : ℕ) : ℕ := max (D.ordL.getD j 1) (D.ordL.getD k 1)

@[expose] def mkCfg (GPP : List (ℕ × ℕ)) (FX : List (List ℕ × List ℕ)) (cg cg2 : ℕ) :
    Cfg D.n D.m :=
  ⟨D.E, D.LB, D.LT, fun i => D.TsLit.getD i [], GPP, cg, cg2, FX, D.FXs⟩

/-- Fixed-point set pairs for the classes `j`, `k` (common exponents only). -/
@[expose] def FXpairs (j k : ℕ) : List (List ℕ × List ℕ) :=
  (D.FXlit.getD j []).filterMap fun p =>
    ((D.FXlit.getD k []).find? fun q => q.1 == p.1).map fun q => (p.2, q.2)

@[expose] def cfgK (j k : ℕ) : Cfg D.n D.m :=
  D.mkCfg (((D.PWlit.getD j []).take (D.ordK j k)).zip ((D.PWlit.getD k []).take (D.ordK j k)))
    (D.FXpairs j k) (D.repC j) (D.repC k)

@[expose] def Ai (k i : ℕ) : List ℕ := (D.Aall.getD k []).getD i []

@[expose] def classOK (k : ℕ) : Bool :=
  (List.range D.m).all fun i => ((D.cfgK k k).Ts i).all fun t =>
    (D.Ai k i).contains (D.E.dg t i) || !((D.cfgK k k).condK i (D.E.idC) t) ||
      ((D.cfgK k k).sub (D.m - 1 - i) (i + 1) t == 0)

/-- Number of fixed points of the `e`-th stored power of class `k`. -/
@[expose] def fcnt (k e : ℕ) : ℕ :=
  ((List.range D.n).filter fun y => D.E.dg ((D.PWlit.getD k []).getD e 0) y == y).length

/-- The tabulated fixed-point counts are correct (shardable by class: `fcOKk`). -/
@[expose] def fcOKk (k : ℕ) : Bool :=
  (List.range D.pw).all fun e => (D.FC.getD k []).getD e 0 == D.fcnt k e

@[expose] def fcOK : Bool := (List.range D.K).all D.fcOKk

/-- Classes `j`, `k` have different numbers of fixed points of some power. -/
@[expose] def fcSep (j k : ℕ) : Bool :=
  (List.range D.pw).any fun e => (D.FC.getD j []).getD e 0 != (D.FC.getD k []).getD e 0

@[expose] def pairOK (j k : ℕ) : Bool :=
  D.fcSep j k || (D.cfgK j k).sub D.m 0 (D.E.idC) == 0

@[expose] def Nk (k : ℕ) : ℕ := Nprod (D.Ai k) 0 D.m

@[expose] def repOK (k : ℕ) : Bool :=
  let c := (D.Eall.getD (D.repNode.getD k 0) (D.E.idC, D.E.idC)).1
  let X := D.Eall.getD (D.xNode.getD k 0) (D.E.idC, D.E.idC)
  let Y := D.Eall.getD (D.yNode.getD k 0) (D.E.idC, D.E.idC)
  (D.PWlit.getD k [] == powL D.E c D.pw (D.E.idC)) && ((D.PWlit.getD k []).getD 1 0 == c) &&
    ((List.range D.n).any fun y => D.E.dg c y != y) &&
    (c == D.E.mc (D.E.mc (D.E.mc X.1 Y.1) X.2) Y.2) && decide (D.ordL.getD k 1 ≤ D.pw) &&
    decide (2 ≤ D.pw)

@[expose] def sumOK : Bool :=
  decide (D.order ≤ 1 + ∑ k : Fin D.K, D.order / D.Nk k.val)

/-- The fixed-point lists are the fixed-point sets of the stored powers. -/
@[expose] def fxOKk (k : ℕ) : Bool :=
  (D.FXlit.getD k []).all fun p =>
    decide (p.1 < D.pw) && decide p.2.Nodup && p.2.all (fun y => decide (y < D.n)) &&
    (List.range D.n).all fun y =>
      decide (y ∈ p.2) == decide (D.E.dg ((D.PWlit.getD k []).getD p.1 0) y = y)

@[expose] def fxOK : Bool := (List.range D.K).all D.fxOKk

/-- Product of the orbit-list lengths of levels `i, …, i+d-1`. -/
@[expose] def prodA : ℕ → ℕ → ℕ
  | _, 0 => 1
  | i, d + 1 => (D.Olit.getD i []).length * prodA (i + 1) d

/-- Transversal data for `GpFacts.ofDecomp`: `Olit i` is the list of base-point images of the
level-`i` transversals, which are pairwise distinct and fix the base points `< i`, and
`order = ∏ |Olit i|`. -/
@[expose] def decompOK : Bool :=
  (List.range D.m).all (fun i =>
      (D.Olit.getD i [] == (D.TsOf i).map (fun t => D.E.dg t i)) &&
      decide (((D.TsOf i).map fun t => D.E.dg t i).Nodup) &&
      (D.TsOf i).all fun t => (List.range i).all fun j => D.E.dg t j == j) &&
    decide (D.prodA 0 D.m = D.order)

/-- `decompOK` stated on the literal transversal lists. -/
@[expose] def decompLevel (i : ℕ) : Bool :=
  (D.Olit.getD i [] == (D.TsLit.getD i []).map (fun t => D.E.dg t i)) &&
      decide (((D.TsLit.getD i []).map fun t => D.E.dg t i).Nodup) &&
      (D.TsLit.getD i []).all fun t => (List.range i).all fun j => D.E.dg t j == j

@[expose] def decompOKL : Bool :=
  (List.range D.m).all D.decompLevel && decide (D.prodA 0 D.m = D.order)

theorem TsLit_eq (hTs : D.TsOK = true) (i : ℕ) (hi : i < D.m) : D.TsLit.getD i [] = D.TsOf i := by
  unfold CertData.TsOK CertData.TsLevel at hTs
  simpa using (List.all_eq_true.1 hTs) i (List.mem_range.2 hi)

theorem coverOK_of_L (hTs : D.TsOK = true) (h : D.coverOKL = true) : D.coverOK = true := by
  unfold CertData.coverOKL CertData.coverLevel at h
  unfold CertData.coverOK
  simp only [List.all_eq_true, List.mem_range] at h ⊢
  intro i hi
  rw [← TsLit_eq D hTs i hi]
  exact h i hi

theorem decompOK_of_L (hTs : D.TsOK = true) (h : D.decompOKL = true) : D.decompOK = true := by
  unfold CertData.decompOKL CertData.decompLevel at h
  unfold CertData.decompOK
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range] at h ⊢
  obtain ⟨h1, h2⟩ := h
  refine ⟨fun i hi => ?_, h2⟩
  rw [← TsLit_eq D hTs i hi]
  exact h1 i hi

/-- One chunk of the root candidates of the transporter search for the pair `(j, k)`. -/
@[expose] def pairRoots (j k a len : ℕ) : Bool :=
  ((((D.cfgK j k).Ts 0).drop a).take len).all fun t =>
    !((D.cfgK j k).condK 0 (D.E.idC) t) ||
      ((D.cfgK j k).sub (D.m - 1) 1 (D.E.mc D.E.idC t) == 0)

theorem sub_zero_of_roots {n m : ℕ} (c : Cfg n m) (r : ℕ) (hm : m = r + 1) (x : ℕ)
    (h : ∀ t ∈ c.Ts 0, (!c.condK 0 x t || (c.sub r 1 (c.E.mc x t) == 0)) = true) :
    c.sub m 0 x = 0 := by
  subst hm
  unfold Cfg.sub
  apply List.sum_eq_zero
  intro v hv
  obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hv
  have := h t ht
  by_cases hc : c.condK 0 x t = true
  · simp only [hc, Bool.not_true, Bool.false_or, beq_iff_eq] at this
    simp [hc, this]
  · rw [if_neg hc]

theorem mem_chunk {α : Type*} (L : List α) (S N : ℕ) (hS : 0 < S) (hN : L.length ≤ N * S)
    (t : α) (ht : t ∈ L) : ∃ c < N, t ∈ (L.drop (c * S)).take S := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 ht
  refine ⟨i / S, ?_, ?_⟩
  · have : i < N * S := lt_of_lt_of_le hi hN
    exact (Nat.div_lt_iff_lt_mul hS).2 (by linarith [this])
  · rw [List.mem_iff_getElem]
    have h1 : i % S < S := Nat.mod_lt _ hS
    have h2 : i / S * S + i % S = i := by
      have := Nat.div_add_mod i S; linarith [Nat.mul_comm S (i / S)]
    refine ⟨i % S, ?_, ?_⟩
    · rw [List.length_take, List.length_drop]; omega
    · rw [List.getElem_take, List.getElem_drop]
      congr 1

theorem pairOK_of_roots (hm : 1 ≤ D.m) (j k S N : ℕ) (hS : 0 < S)
    (hN : ((D.cfgK j k).Ts 0).length ≤ N * S)
    (h : ∀ c, c < N → D.pairRoots j k (c * S) S = true) : D.pairOK j k = true := by
  unfold CertData.pairOK
  have : (D.cfgK j k).sub D.m 0 D.E.idC = 0 := by
    apply sub_zero_of_roots _ (D.m - 1) (by omega)
    intro t ht
    obtain ⟨c, hc, hmem⟩ := mem_chunk _ S N hS hN t ht
    have := List.all_eq_true.1 (h c hc) t hmem
    exact this
  simp [this]

/-- All non-identity-class checks bundled (convenient when one theorem suffices). -/
@[expose] def classesOK : Bool := (List.range D.K).all D.classOK

end CertData

end CFSG.LeanEval.Ore.CertKitFast
