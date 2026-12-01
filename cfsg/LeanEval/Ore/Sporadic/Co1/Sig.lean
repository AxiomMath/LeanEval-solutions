module

public import LeanEval.Ore.Sporadic.Co1.Class
public import CFSG.Sporadic.Co1Block.XFix

/-!
# Conjugacy invariants: fixed-point counts of `g^e` on the 98280 certificate vectors
-/

public section

namespace CFSG.LeanEval.Ore.Co1S

open CFSG.KC.Co1BBound CFSG.KC.M1F2 CFSG.KC.Co1BSpin CFSG.KC.Co1F2 CFSG.KC.Co1B
  CFSG.Sporadic.SmallF2.Native CertificateChecks.KernelCo1B CFSG.Sporadic.Co1Schreier
  CFSG.Sporadic.Co1Block

/-- Fast fixed point count of the matrix with packed transposed table `M` on the certificate
vectors. -/
@[expose] noncomputable def fixP (M : Nat) : Nat :=
  cntTabK (fun v => Nat.beq (vmF 24 M v) v) CertificateChecks.KernelCo1B.CV.F 0 117

theorem card_range_filter (q : Nat → Bool) (n : Nat) :
    ((Finset.range n).filter fun i => q i = true).card = ((List.range n).filter q).length := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.range_add_one, Finset.filter_insert, List.range_succ, List.filter_append]
    by_cases hq : q n = true
    · simp [hq, ih, Finset.card_insert_of_notMem]
    · simp [hq, ih]

theorem len_filter_congr (n : Nat) {p q : Nat → Bool} (h : ∀ i, p i = q i) :
    ((List.range n).filter p).length = ((List.range n).filter q).length := by
  have : p = q := funext h
  rw [this]

theorem count_gen (n : Nat) (f : Nat → Nat) (R : Native.Rows) (M : Nat)
    (h : ∀ v, Native.act R v = vmF 24 M v) :
    ((Finset.range n).filter fun i => (Native.act R (f i) == f i) = true).card =
      (((List.range n).map f).filter fun v => Nat.beq (vmF 24 M v) v).length := by
  rw [card_range_filter, List.filter_map, List.length_map]
  exact len_filter_congr n fun i => by
    simp only [Function.comp]
    rw [h, beq_nat']

theorem xFixCount_eq_fixP {R : Native.Rows} {M : Nat} (h : ∀ v, Native.act R v = vmF 24 M v) :
    xFixCount certVecs R = fixP M := by
  unfold xFixCount fixP
  rw [CFSG.Sporadic.Co1.Module.countBelow_eq, Nat.zero_add, ← Bound17591.filter_length,
    Bound17591.certVecs_list]
  exact count_gen 98280 (fun i => certVecs[i]!) R M h

theorem act_pow_pk (P e v : Nat) :
    Native.act (Native.pow (unpackR 24 P) e) v = vmF 24 (trK 24 (powWK P e)) v := by
  unfold Native.act
  rw [pow_unpack', CFSG.KC.F2W.transposeRows_unpackR, CFSG.KC.F2W.vecMulN_unpackR]

theorem fix_pow_isConj {g h : ↥GA} (hgh : IsConj g h) (e : Nat) {Pg Ph : Nat}
    (rg : MRep (unpackR 24 Pg) (g : GL24)) (rh : MRep (unpackR 24 Ph) (h : GL24)) :
    fixP (trK 24 (powWK Pg e)) = fixP (trK 24 (powWK Ph e)) := by
  have hc : IsConj (g ^ e) (h ^ e) := hgh.pow e
  have h1 := ncard_fix_isConj hc
  have e1 : ((g ^ e : ↥GA) : GL24) = (g : GL24) ^ e := rfl
  have e2 : ((h ^ e : ↥GA) : GL24) = (h : GL24) ^ e := rfl
  rw [e1, e2, ncard_fix_certX (rh.pow e), ncard_fix_certX (rg.pow e),
    xFixCount_eq_fixP (act_pow_pk Pg e), xFixCount_eq_fixP (act_pow_pk Ph e)] at h1
  exact h1.symm

/-- Elements whose powers have different fixed point counts on the certificate vectors are not
conjugate. -/
theorem not_conj_of_fix {g h : ↥GA} (e : Nat) {Pg Ph : Nat}
    (rg : MRep (unpackR 24 Pg) (g : GL24)) (rh : MRep (unpackR 24 Ph) (h : GL24))
    (hne : fixP (trK 24 (powWK Pg e)) ≠ fixP (trK 24 (powWK Ph e))) : ¬ IsConj g h :=
  fun hc => hne (fix_pow_isConj hc e rg rh)

end CFSG.LeanEval.Ore.Co1S
