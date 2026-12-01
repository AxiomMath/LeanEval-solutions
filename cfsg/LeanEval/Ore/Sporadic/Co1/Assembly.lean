module

public import LeanEval.Ore.Sporadic.Co1.Cert
public import LeanEval.Ore.Sporadic.Co1.Cover
public import CFSG.Sporadic.Co1Block.Co1Equiv
public import CFSG.Sporadic.Schreier.Co1AutTrivial

/-!
# Assembly: the class cover of `GA`, and transport to the native carrier
-/

public section

namespace CFSG.LeanEval.Ore.Co1S

open CFSG.Sporadic.Co1Schreier

@[expose] def dflt : CertData := { r := Ex.w [], n := 0, c := 0, sig := [] }

/-- All pairs of distinct entries are separated, or listed in `extra` (proved separately). -/
@[expose] def sepAll (ds : List CertData) (extra : List (Nat × Nat)) : Bool :=
  (List.range ds.length).all fun i => (List.range ds.length).all fun j =>
    i == j || sepB (ds.getD i dflt) (ds.getD j dflt) || extra.contains (i, j) || extra.contains (j, i)

@[expose] def sumOK (ds : List CertData) : Bool :=
  decide (4157776806543360000 ≤ (ds.map fun d => 4157776806543360000 / d.c).sum)

theorem conj_cover_GA_of_certs (ds : List CertData) (extra : List (Nat × Nat))
    (hcert : ∀ i (hi : i < ds.length), ClassCert (ds[i]'hi))
    (hextra : ∀ i j (hi : i < ds.length) (hj : j < ds.length), (i, j) ∈ extra →
      ¬ IsConj (ds[i]'hi).r.g (ds[j]'hj).r.g)
    (hsep : sepAll ds extra = true) (hsum : sumOK ds = true) :
    ∀ g : ↥GA, ∃ i : Fin ds.length, IsConj (ds[i.1]'i.2).r.g g := by
  haveI : Finite ↥GA := Nat.finite_of_card_ne_zero (by rw [card_GA_eq]; norm_num)
  have hcard : Nat.card ↥GA = 4157776806543360000 := card_GA_eq
  refine co1_class_cover_conj (ι := Fin ds.length) (fun i => (ds[i.1]'i.2).r.g)
    (fun i => (ds[i.1]'i.2).c) (fun i => (hcert i.1 i.2).2.1) ?_ ?_
  · intro i j hij
    have h := List.all_eq_true.1 (List.all_eq_true.1 hsep i.1 (List.mem_range.2 i.2)) j.1
      (List.mem_range.2 j.2)
    have hne : i.1 ≠ j.1 := fun e => hij (Fin.ext e)
    simp only [Bool.or_eq_true, beq_iff_eq, List.contains_iff_mem] at h
    have e1 : ds.getD i.1 dflt = ds[i.1]'i.2 := by simp
    have e2 : ds.getD j.1 dflt = ds[j.1]'j.2 := by simp
    rcases h with ((h | h) | h) | h
    · exact absurd h hne
    · rw [e1, e2] at h
      exact not_conj_of_sepB (hcert i.1 i.2) (hcert j.1 j.2) h
    · exact hextra i.1 j.1 i.2 j.2 h
    · exact fun hc => hextra j.1 i.1 j.2 i.2 h hc.symm
  · rw [hcard]
    unfold sumOK at hsum
    have := of_decide_eq_true hsum
    calc 4157776806543360000 ≤ (ds.map fun d => 4157776806543360000 / d.c).sum := this
      _ = ∑ i : Fin ds.length, 4157776806543360000 / (ds[i.1]'i.2).c := by
        have : ds.map (fun d => 4157776806543360000 / d.c) =
            List.ofFn (fun i : Fin ds.length => 4157776806543360000 / (ds[i.1]'i.2).c) := by
          apply List.ext_getElem <;> simp
        rw [this, List.sum_ofFn]

theorem commutatorSet_GA_of_certs (ds : List CertData) (extra : List (Nat × Nat))
    (hcert : ∀ i (hi : i < ds.length), ClassCert (ds[i]'hi))
    (hextra : ∀ i j (hi : i < ds.length) (hj : j < ds.length), (i, j) ∈ extra →
      ¬ IsConj (ds[i]'hi).r.g (ds[j]'hj).r.g)
    (hsep : sepAll ds extra = true) (hsum : sumOK ds = true) :
    commutatorSet ↥GA = Set.univ := by
  refine Set.eq_univ_of_forall fun g => ?_
  obtain ⟨i, hi⟩ := conj_cover_GA_of_certs ds extra hcert hextra hsep hsum g
  exact mem_commutatorSet_of_isConj hi (hcert i.1 i.2).1

end CFSG.LeanEval.Ore.Co1S
