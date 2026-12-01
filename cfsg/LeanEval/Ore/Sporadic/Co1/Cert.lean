module

public import LeanEval.Ore.Sporadic.Co1.Sig

/-!
# The per-class certificate `ClassCert` and pairwise non-conjugacy
-/

public section

namespace CFSG.LeanEval.Ore.Co1S

open CFSG.Sporadic.Co1Schreier CFSG.KC.Co1B CFSG.KC.Co1F2 CFSG.KC.M1F2 CFSG.Sporadic.SmallF2 Matrix

/-- Data of one class: representative expression, order, centraliser bound, fixed point profile. -/
structure CertData where
  r : Ex
  n : Nat
  c : Nat
  sig : List (Nat × Nat)

/-- What the per-class files prove. -/
abbrev ClassCert (d : CertData) : Prop :=
  d.r.g ∈ commutatorSet ↥GA ∧ Nat.card ↥(Subgroup.centralizer ({d.r.g} : Set ↥GA)) ≤ d.c ∧
    orderOf d.r.g = d.n ∧
    ∀ p ∈ d.sig, fixP (trK 24 (powWK d.r.pk p.1)) = p.2

/-- Separation of two classes by order or by a common exponent with different counts. -/
@[expose] def sepB (a b : CertData) : Bool :=
  a.n != b.n || a.sig.any fun p => b.sig.any fun q => p.1 == q.1 && p.2 != q.2

theorem not_conj_of_sepB {a b : CertData} (ha : ClassCert a) (hb : ClassCert b)
    (h : sepB a b = true) : ¬ IsConj a.r.g b.r.g := by
  unfold sepB at h
  simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, List.any_eq_true, Bool.and_eq_true,
    beq_iff_eq] at h
  intro hc
  rcases h with h | ⟨p, hp, q, hq, hpq, hne⟩
  · apply h
    obtain ⟨c, hc'⟩ := isConj_iff.1 hc
    rw [← ha.2.2.1, ← hb.2.2.1, ← hc']
    exact ((MulAut.conj c).orderOf_eq a.r.g).symm
  · have fa := ha.2.2.2 p hp
    have fb := hb.2.2.2 q hq
    have := not_conj_of_fix (g := a.r.g) (h := b.r.g) p.1 a.r.mrep b.r.mrep
      (by rw [fa, hpq, fb]; exact hne)
    exact this hc

/-- Boolean order check: `M^n = 1` and `M^(n/p)` moves the witness vector for each listed prime. -/
@[expose] noncomputable def ordCheckP (M n : Nat) (pv : List (Nat × Nat)) : Bool :=
  Nat.beq (powWK M n) oneK && pv.all fun q =>
    Nat.blt q.2 (2 ^ 24) && !Nat.beq (vmF 24 (trK 24 (powWK M (n / q.1))) q.2) q.2

theorem orderOf_of_pk (e : Ex) (n : Nat) (pv : List (Nat × Nat)) (hn : 0 < n)
    (hps : n.primeFactors = (pv.map Prod.fst).toFinset) (h : ordCheckP e.pk n pv = true) :
    orderOf e.g = n := by
  unfold ordCheckP at h
  simp only [Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true'] at h
  obtain ⟨h1, h2⟩ := h
  refine orderOf_eq_of_pow_and_pow_div_prime hn ?_ ?_
  · apply Subtype.ext
    have := e.mrep.pow n
    rw [Ex.rows, CFSG.KC.Co1BSpin.pow_unpack', Nat.eq_of_beq_eq_true h1, ← CFSG.KC.Co1B.one_eq] at this
    exact this.eq MRep.one
  · intro p hp hpn
    have hp' : p ∈ pv.map Prod.fst := by
      have : p ∈ n.primeFactors := Nat.mem_primeFactors.2 ⟨hp, hpn, hn.ne'⟩
      rw [hps] at this
      simpa using this
    obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp'
    have hq2 := h2 q hq
    obtain ⟨hlt, hne⟩ := hq2
    intro hc
    have hlt' : q.2 < 2 ^ 24 := Nat.le_of_ble_eq_true hlt
    have hone : ((e.g ^ (n / q.1) : ↥GA) : GL24) = 1 := by rw [hc]; rfl
    have h3 : ((e.elt ^ (n / q.1) : GL24) : Matrix (Fin 24) (Fin 24) (ZMod 2)) *ᵥ toVecD 24 q.2 =
        toVecD 24 q.2 := by
      have : e.elt ^ (n / q.1) = 1 := hone
      rw [this, Units.val_one, Matrix.one_mulVec]
    have h4 : toVecD 24 (vmF 24 (trK 24 (powWK e.pk (n / q.1))) q.2) = toVecD 24 q.2 :=
      calc toVecD 24 (vmF 24 (trK 24 (powWK e.pk (n / q.1))) q.2)
          = toVecD 24 (Native.act (Native.pow e.rows (n / q.1)) q.2) := by
            rw [Ex.rows, act_pow_pk]
        _ = ((e.elt ^ (n / q.1) : GL24) : Matrix (Fin 24) (Fin 24) (ZMod 2)) *ᵥ toVecD 24 q.2 :=
            ((e.mrep.pow (n / q.1)).mulVec q.2).symm
        _ = toVecD 24 q.2 := h3
    have h5 := toVecD_injective (CFSG.KC.F2W.vmF_lt 24 _ q.2) hlt' h4
    rw [h5] at hne
    exact absurd hne (by simp [Nat.beq_refl])

end CFSG.LeanEval.Ore.Co1S
