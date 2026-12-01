module

public import LeanEval.Ore.Lie.ExcResidue.Q4Inst
public import LeanEval.Ore.Lie.ExcResidue.Q4E8Cert
public import LeanEval.Ore.Lie.ExcSmall.RoutePCarrier

/-!
# Route P at `q = 4` on the TauCeti carriers: `G2(4)`, `E7(4)`
-/

public section

namespace CFSG.LeanEval.Ore.ExcResidue

open TauCeti CFSG.Blueprint CFSG.Blueprint.Chevalley CFSG.LeanEval.Ore.ExcSmall

theorem charP_two_of_card_four {K : Type} [Field K] [Finite K] (hK : Nat.card K = 4) :
    CharP K 2 := by
  haveI : Fintype K := Fintype.ofFinite K
  obtain ⟨p, hpc⟩ := CharP.exists K
  haveI := hpc
  have hp : p.Prime := CharP.char_is_prime K p
  haveI : Fact p.Prime := ⟨hp⟩
  obtain ⟨n, -, hn⟩ := FiniteField.card K p
  rw [Nat.card_eq_fintype_card] at hK
  have hdvd : p ∣ 2 ^ 2 := by
    rw [show (2 : ℕ) ^ 2 = 4 by norm_num, ← hK, hn]
    exact dvd_pow_self p n.ne_zero
  have : p = 2 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1 (hp.dvd_of_dvd_pow hdvd)
  subst this
  exact hpc

/-- Ore's conjecture for `G₂(4)` on the TauCeti carrier, given a torus-inclusion certificate `Q4TorusIn` over `𝔽₄`. -/
theorem ore_lie_G2_four (q : TauCeti.PrimePower) (hv : (.G2 q : LieTypeIndex).Valid)
    (hq : q.card = 4)
    (hT : ∀ (K : Type) [Field K] [Finite K] [CharP K 2], Nat.card K = 4 →
      Nonempty (Q4TorusIn Tag.G2 K nodeG2))
    [Finite (ValidLieTypeIndex.Group ⟨.G2 q, hv⟩)]
    [IsSimpleGroup (ValidLieTypeIndex.Group ⟨.G2 q, hv⟩)] :
    commutatorSet (ValidLieTypeIndex.Group ⟨.G2 q, hv⟩) = Set.univ := by
  obtain ⟨K, _, _, hK⟩ := exists_field_card q
  have hK4 : Nat.card K = 4 := hK.trans hq
  haveI := charP_two_of_card_four hK4
  obtain ⟨e⟩ := CFSG.TauCetiBridge.Even.chevalleyBridgesAll.g2 q hv K hK
  obtain ⟨T⟩ := hT K hK4
  exact commutatorSet_univ_of_mulEquiv e (q4_G2 hK4 T)

/-- Ore's conjecture for `E₇(4)` on the TauCeti carrier, given a torus-inclusion certificate `Q4TorusIn` over `𝔽₄`. -/
theorem ore_lie_E7_four (q : TauCeti.PrimePower) (hv : (.E7 q : LieTypeIndex).Valid)
    (hq : q.card = 4)
    (hT : ∀ (K : Type) [Field K] [Finite K] [CharP K 2], Nat.card K = 4 →
      Nonempty (Q4TorusIn Tag.E7 K nodeE7))
    [Finite (ValidLieTypeIndex.Group ⟨.E7 q, hv⟩)]
    [IsSimpleGroup (ValidLieTypeIndex.Group ⟨.E7 q, hv⟩)] :
    commutatorSet (ValidLieTypeIndex.Group ⟨.E7 q, hv⟩) = Set.univ := by
  obtain ⟨K, _, _, hK⟩ := exists_field_card q
  have hK4 : Nat.card K = 4 := hK.trans hq
  haveI := charP_two_of_card_four hK4
  obtain ⟨e⟩ := CFSG.TauCetiBridge.Even.chevalleyBridgesAll.e7 q hv K hK
  obtain ⟨T⟩ := hT K hK4
  exact commutatorSet_univ_of_mulEquiv e (q4_E7 hK4 T)

/-- Ore's conjecture for `E₈(4)` on the TauCeti carrier, given the `E₈` data `Q4E8Data` over `𝔽₄`. -/
theorem ore_lie_E8_four (q : TauCeti.PrimePower) (hv : (.E8 q : LieTypeIndex).Valid)
    (hq : q.card = 4)
    (hT : ∀ (K : Type) [Field K] [Finite K] [CharP K 2], Nat.card K = 4 → Nonempty (Q4E8Data K))
    [Finite (ValidLieTypeIndex.Group ⟨.E8 q, hv⟩)]
    [IsSimpleGroup (ValidLieTypeIndex.Group ⟨.E8 q, hv⟩)] :
    commutatorSet (ValidLieTypeIndex.Group ⟨.E8 q, hv⟩) = Set.univ := by
  obtain ⟨K, _, _, hK⟩ := exists_field_card q
  have hK4 : Nat.card K = 4 := hK.trans hq
  haveI := charP_two_of_card_four hK4
  obtain ⟨e⟩ := CFSG.TauCetiBridge.Even.chevalleyBridgesAll.e8 q hv K hK
  obtain ⟨D⟩ := hT K hK4
  exact commutatorSet_univ_of_mulEquiv e (q4_E8 hK4 D)

/-- Ore's conjecture for `E₈(4)` on the TauCeti carrier, from an explicit certificate `E8Cert`. -/
theorem ore_lie_E8_four_of_cert (q : TauCeti.PrimePower) (hv : (.E8 q : LieTypeIndex).Valid)
    (hq : q.card = 4) (C : E8Cert)
    [Finite (ValidLieTypeIndex.Group ⟨.E8 q, hv⟩)]
    [IsSimpleGroup (ValidLieTypeIndex.Group ⟨.E8 q, hv⟩)] :
    commutatorSet (ValidLieTypeIndex.Group ⟨.E8 q, hv⟩) = Set.univ :=
  ore_lie_E8_four q hv hq (fun _ _ _ _ hK => ⟨C.toData hK⟩)

end CFSG.LeanEval.Ore.ExcResidue
