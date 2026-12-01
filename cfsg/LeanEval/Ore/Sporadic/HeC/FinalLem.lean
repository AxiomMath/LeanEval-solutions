module

public import LeanEval.Ore.Sporadic.HeC.Gen

/-!
# He: Boolean (kernel-checkable) forms of the per-class hypotheses of `ore_v2_gen`

Generic over the path data `D`: `validB`, `baseB`, `neB`, `ordB`, `frcB`, `fixB` and the soundness lemmas
that give `hvc`, `hbase`, `hne`, `hord`, `hfrc`, `hFX`.
-/

public noncomputable section

namespace CFSG.LeanEval.Ore.HeC

open Equiv CFSG.LeanEval.Ore.CertKitBig

variable {n m : ℕ} {Gp : Subgroup (P n)}

@[expose] def validB (D : PathData n m Gp) (c : List PA) : Bool :=
  c.all fun a => decide (a.2.1 < m) && decide (a.2.2 < D.cnt a.2.1)

theorem valid_of_validB {D : PathData n m Gp} {c : List PA} (h : validB D c = true) : D.Valid c := by
  intro a ha
  have := List.all_eq_true.1 h a ha
  simpa using this

@[expose] def baseB (D : PathData n m Gp) (c1 c2 : List PA) : Bool :=
  (List.range m).all fun j => D.ev c1 j == D.ev c2 j

theorem base_of_baseB {D : PathData n m Gp} {c1 c2 : List PA} (h : baseB D c1 c2 = true) :
    ∀ j < m, D.ev c1 j = D.ev c2 j := by
  intro j hj
  have := List.all_eq_true.1 h j (List.mem_range.2 hj)
  simpa using this

@[expose] def neB (D : PathData n m Gp) (c : List PA) (p : ℕ) : Bool :=
  decide (p < n) && (D.ev c p != p)

theorem ne_of_neB {D : PathData n m Gp} {c : List PA} {p : ℕ} (h : neB D c p = true) :
    ∃ p < n, D.ev c p ≠ p := by
  unfold neB at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq] at h
  exact ⟨p, h.1, h.2⟩

@[expose] def ordB (D : PathData n m Gp) (c : List PA) (o : ℕ) : Bool :=
  decide (0 < o) && (List.range m).all (fun j => (fun z => D.ev c z)^[o] j == j) &&
    (Nat.primeFactorsList o).all fun p =>
      (List.range m).any fun j => (fun z => D.ev c z)^[o / p] j != j

theorem ord_of_ordB {D : PathData n m Gp} {c : List PA} {o : ℕ} (h : ordB D c o = true) :
    0 < o ∧ (∀ j < m, (fun z => D.ev c z)^[o] j = j) ∧
      ∀ p ∈ Nat.primeFactorsList o, ∃ j < m, (fun z => D.ev c z)^[o / p] j ≠ j := by
  unfold ordB at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range, beq_iff_eq] at h
  obtain ⟨⟨h0, h1⟩, h2⟩ := h
  refine ⟨h0, h1, fun p hp => ?_⟩
  have := h2 p hp
  simp only [List.any_eq_true, List.mem_range, bne_iff_ne, ne_eq] at this
  obtain ⟨j, hj, hne⟩ := this
  exact ⟨j, hj, hne⟩

@[expose] def frcB (D : PathData n m Gp) (c : List PA) (fr : List (Option (ℕ × ℕ))) : Bool :=
  (List.range m).all fun i =>
    match fr.getD i none with
    | none => true
    | some p => decide (p.2 < i) && ((fun z => D.ev c z)^[p.1] p.2 == i)

theorem hfrc_of_frcB {D : PathData n m Gp} {c : List PA} (hv : D.Valid c) (hmn : m ≤ n)
    {fr : List (Option (ℕ × ℕ))} (h : frcB D c fr = true) :
    ∀ i < m, ∀ e j, fr.getD i none = some (e, j) → j < i ∧ app (D.perm c ^ e) j = i := by
  intro i hi e j hij
  have := List.all_eq_true.1 h i (List.mem_range.2 hi)
  rw [hij] at this
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at this
  refine ⟨this.1, ?_⟩
  rw [← iter_ev (D := D) (cg2 := c) ⟨hv, rfl⟩ e j (by omega)]
  exact this.2

@[expose] def fixB (D : PathData n m Gp) (c : List PA) (e : ℕ) (F : List ℕ) : Bool :=
  F == (List.range n).filter fun y => (fun z => D.ev c z)^[e] y == y

theorem fix_of_fixB {D : PathData n m Gp} {c : List PA} (hv : D.Valid c) {e : ℕ} {F : List ℕ}
    (h : fixB D c e F = true) :
    F.Nodup ∧ (∀ y ∈ F, y < n) ∧ ∀ y < n, (y ∈ F ↔ app (D.perm c ^ e) y = y) := by
  unfold fixB at h
  have hF : F = (List.range n).filter fun y => (fun z => D.ev c z)^[e] y == y := by
    simpa using h
  subst hF
  refine ⟨(List.nodup_range).filter _, fun y hy => ?_, fun y hy => ?_⟩
  · have := (List.mem_filter.1 hy).1
    exact List.mem_range.1 this
  · rw [List.mem_filter, List.mem_range, iter_ev (D := D) (cg2 := c) ⟨hv, rfl⟩ e y hy]
    simp [hy]

/-- the `FX` profile of a pair of classes: the common exponents of the two fixed-point lists -/
@[expose] def mkFX (Lj Lk : List (ℕ × List ℕ)) : List (List ℕ × List ℕ) :=
  Lj.filterMap fun q => (Lk.find? fun r => r.1 == q.1).map fun r => (q.2, r.2)

@[expose] def fxB (D : PathData n m Gp) (c : List PA) (L : List (ℕ × List ℕ)) : Bool :=
  L.all fun q => fixB D c q.1 q.2

theorem hFX_of {D : PathData n m Gp} {cj ck : List PA} (hj : D.Valid cj) (hk : D.Valid ck)
    {Lj Lk : List (ℕ × List ℕ)} (h1 : fxB D cj Lj = true) (h2 : fxB D ck Lk = true) :
    ∀ fp ∈ mkFX Lj Lk, ∃ e : ℕ, fp.1.Nodup ∧ fp.2.Nodup ∧ (∀ y ∈ fp.1, y < n) ∧
      (∀ y ∈ fp.2, y < n) ∧ (∀ y < n, (y ∈ fp.1 ↔ app (D.perm cj ^ e) y = y)) ∧
      (∀ y < n, (y ∈ fp.2 ↔ app (D.perm ck ^ e) y = y)) := by
  intro fp hfp
  unfold mkFX at hfp
  obtain ⟨q, hq, hqe⟩ := List.mem_filterMap.1 hfp
  cases hr : Lk.find? (fun r => r.1 == q.1) with
  | none => rw [hr] at hqe; simp at hqe
  | some r =>
    rw [hr] at hqe
    simp only [Option.map_some, Option.some.injEq] at hqe
    subst hqe
    have hrm := List.mem_of_find?_eq_some hr
    have hre := List.find?_some hr
    simp only [beq_iff_eq] at hre
    have a1 := fix_of_fixB hj (List.all_eq_true.1 h1 q hq)
    have a2 := fix_of_fixB hk (List.all_eq_true.1 h2 r hrm)
    rw [hre] at a2
    exact ⟨q.1, a1.1, a2.1, a1.2.1, a2.2.1, a1.2.2, a2.2.2⟩

end CFSG.LeanEval.Ore.HeC
