module

public import LeanEval.Ore.Sporadic.HN5b.OFacts2
public import LeanEval.Ore.Sporadic.HN5b.OChkV
public import LeanEval.Ore.Sporadic.HN5b.OChkN
public import LeanEval.Ore.Sporadic.HN5b.OTsel
public import LeanEval.Ore.Sporadic.HN5b.OSound2
public import LeanEval.Ore.Sporadic.HN5b.Reach
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.IntervalCases

/-! `OrbFacts` for `Ω₂`, assembled from the kernel checks. -/

public section

namespace Om

open CFSG.KC CFSG.KC.YModel CFSG.KC.YModel.Sch CFSG.KC.Benes HN5b

set_option maxRecDepth 100000

/-- the lane values: coordinate `j` of the key of lane `r` -/
@[expose] noncomputable def xsO (j r : ℕ) : ℕ := xv 2097152 (KcF j) r

theorem valid_all' : ∀ j, j < 133 → validOK 2097152 (KcF j) = true := by
  intro j hj
  have h := allR_true valid_all j hj
  rwa [Nat.zero_add] at h

theorem coefA_lt' : ∀ j, j < 133 → ∀ i, i < 133 → ent Om.mats 0 j i < 5 := by
  intro j hj i hi
  have h := allR_true (allR_true coefA_lt j hj) i hi
  rw [Nat.zero_add, Nat.zero_add] at h
  rw [Nat.blt_eq] at h
  exact h

theorem coefB_lt' : ∀ j, j < 133 → ∀ i, i < 133 → ent Om.mats 1 j i < 5 := by
  intro j hj i hi
  have h := allR_true (allR_true coefB_lt j hj) i hi
  rw [Nat.zero_add, Nat.zero_add] at h
  rw [Nat.blt_eq] at h
  exact h

theorem valid_j {j : ℕ} (hj : j < 133) : V5 2097152 (xv 2097152 (KcF j)) :=
  valid_sound (valid_all' j hj)

theorem Tsel_lt : ∀ t, t < 21 → Tsel t < 133 := by
  intro t ht; interval_cases t <;> decide

theorem benes_inj {n : ℕ} {N : ℕ} (h : Good 21 n N) {i j : ℕ} (hi : i < n) (hj : j < n)
    (e : benesPerm 21 N i = benesPerm 21 N j) : i = j := by
  have a := benesInv_benesPerm h.2.1 i
  have b := benesInv_benesPerm h.2.1 j
  rw [e] at a
  omega

theorem orbFacts : OrbFacts 1539000 xsO (benesPerm 21 NA0) (benesPerm 21 NB0) where
  xs_lt j hj r hr := valid_j hj r (by omega)
  α_lt i hi := good_NA.lt hi
  β_lt i hi := good_NB.lt hi
  α_inj i hi j hj e := benes_inj good_NA hi hj e
  β_inj i hi j hj e := benes_inj good_NB hi hj e
  rowA r hr j hj :=
    (matvec_facts (L := 2097152) (k := 21) (n := 1539000) rfl good_NA
      (c := fun j i => ent Om.mats 0 j i) (Kc := KcF)
      coefA_lt'
      valid_all' (fun j hj => rowA_all j hj) r hr j hj)
  rowB r hr j hj :=
    (matvec_facts (L := 2097152) (k := 21) (n := 1539000) rfl good_NB
      (c := fun j i => ent Om.mats 1 j i) (Kc := KcF)
      coefB_lt'
      valid_all' (fun j hj => rowB_all j hj) r hr j hj)
  inj r s hr hs h :=
    key_inj_of_sort (L := 2097152) (k := 21) (n := 1539000) (c := 21) (Nt := NT0) rfl good_NT
      (Kc := KcF) (Tsel := Tsel) (by exact sort_ok) hr hs
      (fun t ht => h (Tsel t) (Tsel_lt t ht))
  reach P P0 hα hβ i hi := by
    have hr := reach_sound (L := 2097152) (k := 21) rfl good_NA good_NB (P := P) P0 (by omega)
      hα hβ 61
    have e := Nat.eq_of_beq_eq_true reach_ok
    have hb : (reachFold 2097152 21 (netRev 21 NA0) (netRev 21 NB0) 61).testBit i = true := by
      rw [e]
      show ((1 <<< 1539000) - 1).testBit i = true
      rw [Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow_sub_one]
      simp [hi]
    exact (hr i hb).2

end Om
