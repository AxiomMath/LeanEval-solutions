module

public import Certificates.Data.Kernel.Misc.ChainTail
public import CFSG.Certificates.Kernel.Misc.ChainTailSound
public import LeanEval.Ore.Sporadic.B.P5A.HS2Cnt
import CFSG.Certificates.Kernel.Spor.RawSiftK
import CFSG.Certificates.Kernel.Spor.RawAgree

/-!
# Kernel twin of `cntTail` on packed permutations (`cntK`) and its soundness
-/

public section

namespace CFSG.KC.Misc.ChainTail

open CFSG.KC.Enum CFSG.KS CFSG.KS.Raw CFSG.KC.Misc.ArrEnum CFSG.Monster.B.Co2.Native
  CFSG.Monster.B.Co2 CFSG.Certificates.Native CFSG.RankThree.Native
open CFSG.KC.BfsPin (PP)
open CFSG.LeanEval.Ore.P5A (cntTail)

@[expose] noncomputable def sumN (n : Nat) (f : Nat → Nat) : Nat :=
  Nat.rec (motive := fun _ => Nat) (nat_lit 0) (fun k acc => Nat.add acc (f k)) n

/-- counting search on packed permutations (twin of `cntTail`) -/
@[expose] noncomputable def cntK (n w : Nat) (LR TR : Nat → Nat) (BP X : Nat) (XP : Nat → Nat)
    (rels : List (Nat × Nat × Nat)) : Nat → Nat → Nat → Nat :=
  Nat.rec (motive := fun _ => Nat → Nat → Nat)
    (fun _ acc => Bool.rec (motive := fun _ => Nat) (nat_lit 0) (nat_lit 1)
      (Nat.beq (pcomp n w (mask w) acc X) (pcomp n w (mask w) X acc)))
    (fun _ ih i acc => strictN (LR i) fun R => sumN (rcnt R) fun k =>
      Bool.rec (motive := fun _ => Nat) (nat_lit 0)
        (ih (Nat.succ i) (pcomp n w (mask w) acc (TR (Nat.add (roff n (Nat.mul n w) R) k))))
        (relOKK w (mask w) BP XP rels i acc (rpt w (mask w) R k)))

theorem sumN_eq (f : ℕ → ℕ) : ∀ m, sumN m f = ((List.range m).map f).sum := by
  intro m
  induction m with
  | zero => rfl
  | succ m ih =>
    show sumN m f + f m = _
    rw [ih, List.range_succ, List.map_append, List.sum_append]
    simp

theorem strictN_eq' (y : Nat) (k : Nat → Nat) : strictN y k = k y := by cases y <;> rfl

theorem nIf_eq' (c : Bool) (t e : Nat) :
    Bool.rec (motive := fun _ => Nat) e t c = if c = true then t else e := by cases c <;> rfl

theorem cntK_sound {n w kS nb BP : ℕ} {PS PSI LR TR TRI : ℕ → ℕ} {S : Array (Array ℕ)}
    {base : Array ℕ} (hb : Binds n w PS kS nb BP S base)
    (hp : allN kS (fun j => permOK n w (mask w) (n * w) (PS j) (PSI j)) = true)
    (hl : LevelsOK n w PS PSI LR TR TRI kS nb BP) {x : Array ℕ} {X : ℕ}
    (hx : x = unpack n w X) (hX : permB n w X = true) {xs : Array (Array ℕ)} {XP : ℕ → ℕ}
    (hxs : ∀ e < xs.size, xs[e]! = unpack n w (XP e)) {rels : List (ℕ × ℕ × ℕ)}
    (hrels : ∀ r ∈ rels, r.2.2 < xs.size) (hnb : 0 < nb) :
    cntK n w LR TR BP X XP rels nb 0 (pidn n w) =
      cntTail n (rawLevels n S base) base x xs rels nb 0 (idA n) := by
  have hn : n < 2 ^ 32 := by have := hb.2.2.1; omega
  have hn24 : n < 16777216 := by have := hb.2.2.1; omega
  have hw2 : n + 1 < 2 ^ w := hb.2.1
  have hsz : szOK n w = true := (Orb.levelK_facts (hl 0 hnb)).1
  have hbl := Orb.base_lt_of_levels hb hl
  have hbase : ∀ t < nb, base[t]! = pg w (mask w) BP t := hb.2.2.2.2.2.2
  have hbn : ∀ t < nb, pg w (mask w) BP t < n := fun t ht => by
    rw [← hbase t ht]
    exact hbl t ht
  have hXP : PP n w X := pp_of_permB hsz hX
  have hxa : Ag n w x X := by
    rw [hx]
    exact ag_unpack n w X
  have hlev : ∀ i < nb, ((rawLevels n S base)[i]!).pts.size = rcnt (LR i) ∧
      ∀ k < rcnt (LR i), ((rawLevels n S base)[i]!).pts[k]! = rpt w (mask w) (LR i) k ∧
        rpt w (mask w) (LR i) k < n ∧ PP n w (TR (roff n (n * w) (LR i) + k)) ∧
        Ag n w (((rawLevels n S base)[i]!).tr[k]!) (TR (roff n (n * w) (LR i) + k)) := by
    intro i hi
    obtain ⟨A, P⟩ := Orb.agree_levelK hb hp hbl (R := LR) (TRI := TRI) hi (hl i hi)
    obtain ⟨-, -, hR, -, -, hperm⟩ := Orb.levelK_facts (hl i hi)
    refine ⟨A.cnt.symm, fun k hk => ⟨(A.pt k (by rw [← A.cnt]; exact hk)).symm, (hR.pt k hk).1,
      pp_of_permOK hsz (hperm k hk), fun y hy => ?_⟩⟩
    have R := (A.tr k (by rw [← A.cnt]; exact hk)).1 ⟨y, hy⟩
    rw [(P k hk).1 ⟨y, hy⟩]
    exact R
  have key : ∀ fuel i, i + fuel = nb → ∀ (acc : Array ℕ) (ACC : ℕ), PP n w ACC →
      Ag n w acc ACC →
      cntK n w LR TR BP X XP rels fuel i ACC =
        cntTail n (rawLevels n S base) base x xs rels fuel i acc := by
    intro fuel
    induction fuel with
    | zero =>
      intro i _ acc ACC hA hacc
      have hc : commA n acc x =
          Nat.beq (pcomp n w (mask w) ACC X) (pcomp n w (mask w) X ACC) :=
        eqA_ag (ag_compA hn hacc hxa hXP.2.1) (ag_compA hn hxa hacc hA.2.1) (hA.mul hXP)
          (hXP.mul hA)
      show Bool.rec (motive := fun _ => Nat) 0 1
        (Nat.beq (pcomp n w (mask w) ACC X) (pcomp n w (mask w) X ACC)) = _
      rw [nIf_eq', ← hc]
      simp only [cntTail]
    | succ fuel ih =>
      intro i hif acc ACC hA hacc
      have hi : i < nb := by omega
      obtain ⟨hsz', hpt⟩ := hlev i hi
      have e : cntK n w LR TR BP X XP rels (fuel + 1) i ACC = strictN (LR i) fun R =>
          sumN (rcnt R) fun k => Bool.rec (motive := fun _ => Nat) 0
            (cntK n w LR TR BP X XP rels fuel (Nat.succ i)
              (pcomp n w (mask w) ACC (TR (Nat.add (roff n (Nat.mul n w) R) k))))
            (relOKK w (mask w) BP XP rels i ACC (rpt w (mask w) R k)) := rfl
      rw [e, strictN_eq', sumN_eq]
      simp only [cntTail]
      rw [hsz']
      refine congrArg List.sum (List.map_congr_left fun k hk => ?_)
      have hkc : k < rcnt (LR i) := List.mem_range.1 hk
      obtain ⟨hp1, hp2, hp3, hp4⟩ := hpt k hkc
      rw [hp1, relOK_eq hbase hbn hxs hrels hi hacc hA.2.1 hp2]
      cases hr : relOKK w (mask w) BP XP rels i ACC (rpt w (mask w) (LR i) k)
      · rfl
      · have := ih (i + 1) (by omega) (compA n acc ((rawLevels n S base)[i]!).tr[k]!)
          (pcomp n w (mask w) ACC (TR (roff n (n * w) (LR i) + k))) (hA.mul hp3)
          (ag_compA hn hacc hp4 hp3.2.1)
        exact this.trans (if_pos rfl).symm
  obtain ⟨m, rfl⟩ : ∃ m, nb = m + 1 := ⟨nb - 1, by omega⟩
  have hI : PP n w (pidn n w) := CFSG.KC.BfsPin.PP.id hsz
  have hacc0 : Ag n w (idA n) (pidn n w) := fun y hy => by rw [idA_get hy, PF.pg_pidn hn24 hw2 hy]
  exact key (m + 1) 0 (by omega) _ _ hI hacc0

end CFSG.KC.Misc.ChainTail
