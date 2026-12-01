module

public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.LargeField.TwE.Basic
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.Generic
public import CFSG.Adapters.TauCetiExceptional.EvenAll
public import CFSG.LieType.Chevalley.TwistedE6NormalForm

/-!
# Node `lf-TwE-bridge`: catalogue carriers `²E6(q)`, `³D4(q)` ≃* `graphFixedRootGroup`

Corpus: `CFSG.TauCetiBridge.Even.chevalleyBridgesAll.twistedE6/.trialityD4`
(`DerivedCentralQuotient (twistedFixedGroup t K σ) ≃* d.Group`), then
`nonempty_derivedCentralQuotient_equiv` with `finite_fixed_root_group_perfect`
(`⁅H,H⁆ = graphFixedRootGroup`) and `exceptional_fixed_center_trivial`
(see `exists_mulEquiv_graphFixedRootGroup_E6` for the E6 pattern).
-/

public noncomputable section

namespace NikolovSegal.Quasisimple.LargeField.TwE

open CFSG.Blueprint CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley TauCeti
  NikolovSegal.Quasisimple.LargeField

/-- Transfer of the catalogue bridge to `graphFixedRootGroup`, for any twist tag. -/
theorem twbridge_transfer {q : PrimePower} (t : TwistTag) (K : Type) [Field K] [Finite K]
    (σ : K ≃+* K) (hK : Nat.card K = q.card ^ t.order) (hσ : ∀ c, σ c = c ^ q.card)
    {G : Type} [Group G]
    (φ : CFSG.Blueprint.DerivedCentralQuotient (twistedFixedGroup t K σ.toRingHom) ≃* G) :
    Nonempty (G ≃* TwC t K σ) := by
  have hσ'' : ∀ c, σ.toRingHom c = c ^ (q.p ^ q.exponent) := fun c => by
    rw [show σ.toRingHom c = σ c from rfl, hσ c, PrimePower.card_def]
  have hK' : Nat.card K = (q.p ^ q.exponent) ^ t.order := by
    rw [hK, PrimePower.card_def]
  have hperf := finite_fixed_root_group_perfect t q.prime_p q.exponent_pos K hK'
    σ.toRingHom hσ''
  have hZ := exceptional_fixed_center_trivial t K σ
  obtain ⟨ψ⟩ := nonempty_derivedCentralQuotient_equiv hperf.2.2.1 hZ
  exact ⟨φ.symm.trans ψ⟩

theorem twbridge_exists_field (q : PrimePower) (m : ℕ) (hm : 0 < m) :
    ∃ (K : Type) (_ : Field K) (_ : Finite K) (σ : K ≃+* K),
      Nat.card K = q.card ^ m ∧ ∀ c, σ c = c ^ q.card := by
  have : Fact q.p.Prime := ⟨q.prime_p⟩
  have hn : q.exponent * m ≠ 0 := (Nat.mul_pos q.exponent_pos hm).ne'
  let σ0 : GaloisField q.p (q.exponent * m) →+* GaloisField q.p (q.exponent * m) :=
    iterateFrobenius _ q.p q.exponent
  have hinj : Function.Injective σ0 := σ0.injective
  refine ⟨GaloisField q.p (q.exponent * m), inferInstance, inferInstance,
    RingEquiv.ofBijective σ0 ⟨hinj, Finite.surjective_of_injective hinj⟩, ?_, ?_⟩
  · rw [GaloisField.card _ _ hn, PrimePower.card_def, ← pow_mul, mul_comm]
  · intro c
    show iterateFrobenius _ q.p q.exponent c = _
    rw [iterateFrobenius_def, PrimePower.card_def]

/-- (`lf-TwE-bridge`) For `d` of type `²E6(q)`, `³D4(q)`: a field `K` with `|K| = q^order`,
`σ = Frob_q`, and `d.Group ≃* graphFixedRootGroup t K σ`; `q = d.fieldOrder`. -/
theorem tw_bridge (d : ValidLieTypeIndex) (hd : (∃ q, d.1 = .twistedE6 q) ∨
    (∃ q, d.1 = .trialityD4 q)) :
    ∃ (t : TwistTag) (K : Type) (_ : Field K) (_ : Finite K) (σ : K ≃+* K),
      Nat.card K = d.fieldOrder ^ t.order ∧ (∀ c, σ c = c ^ d.fieldOrder) ∧
      Nonempty (d.Group ≃* TwC t K σ) := by
  obtain ⟨d, hv⟩ := d
  rcases hd with ⟨q, rfl⟩ | ⟨q, rfl⟩
  · have hq : ValidLieTypeIndex.fieldOrder ⟨_, hv⟩ = q.card := LieTypeIndex.fieldOrder_twistedE6 q
    obtain ⟨K, _, _, σ, hK, hσ⟩ := twbridge_exists_field q TwistTag.E6.order (by decide)
    obtain ⟨φ⟩ := CFSG.TauCetiBridge.Even.chevalleyBridgesAll.twistedE6 q hv K hK σ.toRingHom hσ
    refine ⟨.E6, K, inferInstance, inferInstance, σ, by rw [hq]; exact hK,
      fun c => by rw [hq]; exact hσ c, ?_⟩
    exact twbridge_transfer (q := q) .E6 K σ hK hσ φ
  · have hq : ValidLieTypeIndex.fieldOrder ⟨_, hv⟩ = q.card := LieTypeIndex.fieldOrder_trialityD4 q
    obtain ⟨K, _, _, σ, hK, hσ⟩ := twbridge_exists_field q TwistTag.D4.order (by decide)
    obtain ⟨φ⟩ := CFSG.TauCetiBridge.Even.chevalleyBridgesAll.trialityD4 q hv K hK σ.toRingHom hσ
    refine ⟨.D4, K, inferInstance, inferInstance, σ, by rw [hq]; exact hK,
      fun c => by rw [hq]; exact hσ c, ?_⟩
    exact twbridge_transfer (q := q) .D4 K σ hK hσ φ

/-- Elements of a finite field with `x^q = x` number at least `q` when `|K| = q^m`, `m ≥ 1`. -/
theorem twbridge_card_fixed_ge (K : Type) [Field K] [Finite K] (q m : ℕ) (hm : 0 < m)
    (hK : Nat.card K = q ^ m) : q ≤ Nat.card {x : K // x ^ q = x} := by
  have : Fintype K := Fintype.ofFinite K
  have hq1 : 1 < q := by
    rcases Nat.lt_or_ge 1 q with h | h
    · exact h
    · exfalso
      have hc : 1 < Nat.card K := Finite.one_lt_card
      interval_cases q
      · rw [zero_pow hm.ne'] at hK; omega
      · rw [one_pow] at hK; omega
  have hdvd : q - 1 ∣ Nat.card Kˣ := by
    rw [Nat.card_units, hK]
    simpa using Nat.sub_dvd_pow_sub_pow q 1 m
  haveI : NeZero (q - 1) := ⟨by omega⟩
  obtain ⟨g, hg⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := Kˣ)
  have hprim : IsPrimitiveRoot g (Nat.card Kˣ) := by
    rw [← hg]; exact IsPrimitiveRoot.orderOf g
  obtain ⟨k, hk⟩ := hdvd
  have hkpos : 0 < k := by
    rcases Nat.eq_zero_or_pos k with h | h
    · simp [h] at hk; exact absurd hk Nat.card_pos.ne'
    · exact h
  have hprim' : IsPrimitiveRoot (g ^ k) (q - 1) := by
    have := hprim.pow (Nat.card_pos) (hk.trans (mul_comm _ _))
    exact this
  have hcard := hprim'.card_rootsOfUnity'
  let f : Option (rootsOfUnity (q - 1) K) → {x : K // x ^ q = x} := fun o =>
    match o with
    | none => ⟨0, by simp [zero_pow (by omega : q ≠ 0)]⟩
    | some u => ⟨(u : Kˣ), by
        have h := u.2
        rw [mem_rootsOfUnity] at h
        have h2 : ((u : Kˣ) : K) ^ (q - 1) = 1 := by
          have := congrArg Units.val h
          simpa using this
        calc ((u : Kˣ) : K) ^ q = ((u : Kˣ) : K) ^ (q - 1) * ((u : Kˣ) : K) := by
              rw [← pow_succ]; congr 1; omega
          _ = _ := by rw [h2, one_mul]⟩
  have finj : Function.Injective f := by
    intro a b hab
    cases a <;> cases b <;> simp only [f, Subtype.mk.injEq] at hab
    · rfl
    · exact absurd hab.symm (Units.ne_zero _)
    · exact absurd hab (Units.ne_zero _)
    · exact congrArg some (Subtype.ext (Units.ext hab))
  have : Fintype (rootsOfUnity (q - 1) K) := Fintype.ofFinite _
  have := Nat.card_le_card_of_injective f finj
  rw [Nat.card_eq_fintype_card, Fintype.card_option, ← Nat.card_eq_fintype_card, hcard] at this
  omega

/-- (`lf-TwE-card`) the orbit fields contain the fixed field of `σ`, of order `q`. -/
theorem tw_card_orbitField_ge (t : TwistTag) (K : Type) [Field K] [Finite K] (σ : K ≃+* K)
    (q : ℕ) (hK : Nat.card K = q ^ t.order) (hσ : ∀ c, σ c = c ^ q) (a : Fin t.foldedTag.rank) :
    q ≤ Nat.card (TwF t K σ a) := by
  have hm : 0 < t.order := by cases t <;> decide
  refine (twbridge_card_fixed_ge K q t.order hm hK).trans (Nat.card_le_card_of_injective
    (fun x => ⟨x.1, mem_orbitField_of_fixed (σ := σ.toRingHom) (by
      show σ x.1 = x.1
      rw [hσ]; exact x.2) a⟩) ?_)
  intro x y h
  exact Subtype.ext (Subtype.mk.inj h)

end NikolovSegal.Quasisimple.LargeField.TwE
