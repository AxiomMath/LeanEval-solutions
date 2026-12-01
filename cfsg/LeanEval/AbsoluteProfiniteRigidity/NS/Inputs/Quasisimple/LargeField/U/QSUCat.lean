module

public import Mathlib
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.LargeField.U.QSU
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.LargeField.U.Odd.AutCover
public import CFSG.Adapters.TauCetiLieModels

/-!
# Catalogue form of the large-field `AutCover` for `²A_r`, `r` odd (node `lfU-cat`)
-/

public section

namespace NikolovSegal.Quasisimple.LargeField.U

open TauCeti CFSG.Open

universe u

/-- Bridge `d.Group ≃* PSU_{r+1}(K)` for catalogue type `²A_r`. -/
theorem bridgeTwA (d : ValidLieTypeIndex) (r : ℕ) (q : PrimePower) (hd : d.1 = .twistedA r q) :
    ∃ (K : Type) (_ : Field K) (_ : Finite K) (p f : ℕ) (_ : Fact p.Prime) (_ : CharP K p),
      Nat.card K = (p ^ f) ^ 2 ∧ p ^ f = d.fieldOrder ∧
      Nonempty (d.Group ≃* StatedProj (StatedSU (r + 1) (p ^ f) K)) := by
  obtain ⟨d, hv⟩ := d
  simp only at hd
  subst hd
  have hm := CFSG.Models.lieModel_twistedA r q hv (MulEquiv.refl _)
  have hc : ValidLieTypeIndex.characteristic ⟨.twistedA r q, hv⟩ = q.p :=
    LieTypeIndex.characteristic_twistedA r q
  have hf : ValidLieTypeIndex.fieldExponent ⟨.twistedA r q, hv⟩ = q.exponent :=
    LieTypeIndex.fieldExponent_twistedA r q
  rw [hc, hf] at hm
  rcases hm.2 with ⟨-, K, _, _, hK, ⟨φ⟩⟩ | ⟨h0, -⟩
  · haveI : Fact q.p.Prime := ⟨q.prime_p⟩
    haveI : CharP K q.p := by
      have := Fintype.ofFinite K
      exact charP_of_card_eq_prime_pow (f := q.exponent * 2) (by
        rw [← Nat.card_eq_fintype_card, hK, ← pow_mul])
    refine ⟨K, inferInstance, inferInstance, q.p, q.exponent, inferInstance, inferInstance, hK, ?_, ⟨φ⟩⟩
    simp only [ValidLieTypeIndex.fieldOrder, LieTypeIndex.fieldOrder_twistedA, PrimePower.card_def]
  · omega

/-- Catalogue form: `d.1 = .twistedA r q`, `r + 1 = 2(m+1)`, `m ≥ 2`. -/
theorem qs_su_even_catalog_autCover : ∃ K₀ M : ℕ, ∀ (d : ValidLieTypeIndex) (r : ℕ) (q : PrimePower),
    d.1 = .twistedA r q → 5 ≤ r → Odd r → K₀ < d.fieldOrder →
    ∀ {S : Type u} [Group S] [Finite S], Group.IsPerfect S → (S ⧸ Subgroup.center S ≃* d.Group) →
    AutCover S M := by
  obtain ⟨K₀, M, h⟩ := qs_su_even_autCover.{u}
  refine ⟨K₀, M, fun d r q hd hr hodd hK S _ _ hperf e => ?_⟩
  obtain ⟨K, _, _, p, f, _, _, hKc, hpf, ⟨g⟩⟩ := bridgeTwA d r q hd
  obtain ⟨m, hm⟩ : ∃ m, r + 1 = (m + 1) + (m + 1) := by
    obtain ⟨k, hk⟩ := hodd
    exact ⟨k, by omega⟩
  have hm2 : 2 ≤ m := by obtain ⟨k, hk⟩ := hodd; omega
  have hlt : K₀ < Nat.card K := by
    rw [hKc]
    calc K₀ < d.fieldOrder := hK
      _ = p ^ f := hpf.symm
      _ ≤ (p ^ f) ^ 2 := Nat.le_self_pow (by norm_num) _
  rw [hm] at g
  exact h K p f hKc hlt m hm2 hperf (e.trans g)


/-- Catalogue form for odd dimension: `d.1 = .twistedA r q`, `r + 1 = 2(m+1)+1`, `m ≥ 2` (`r` even `≥ 6`). -/
theorem qs_su_odd_catalog_autCover : ∃ K₀ M : ℕ, ∀ (d : ValidLieTypeIndex) (r : ℕ) (q : PrimePower),
    d.1 = .twistedA r q → 5 ≤ r → ¬ Odd r → K₀ < d.fieldOrder →
    ∀ {S : Type u} [Group S] [Finite S], Group.IsPerfect S → (S ⧸ Subgroup.center S ≃* d.Group) →
    AutCover S M := by
  obtain ⟨K₀, M, h⟩ := UO.qs_su_odd_autCover.{u}
  refine ⟨K₀, M, fun d r q hd hr hodd hK S _ _ hperf e => ?_⟩
  obtain ⟨K, _, _, p, f, _, _, hKc, hpf, ⟨g⟩⟩ := bridgeTwA d r q hd
  obtain ⟨m, hm⟩ : ∃ m, r + 1 = (m + 1) + 1 + (m + 1) := by
    rw [Nat.not_odd_iff_even] at hodd
    obtain ⟨k, hk⟩ := hodd
    exact ⟨k - 1, by omega⟩
  have hm2 : 2 ≤ m := by
    rw [Nat.not_odd_iff_even] at hodd
    obtain ⟨k, hk⟩ := hodd
    omega
  have hlt : K₀ < Nat.card K := by
    rw [hKc]
    calc K₀ < d.fieldOrder := hK
      _ = p ^ f := hpf.symm
      _ ≤ (p ^ f) ^ 2 := Nat.le_self_pow (by norm_num) _
  rw [hm] at g
  exact h K p f hKc hlt m hm2 hperf (e.trans g)

/-- Catalogue form for `²A_r`, `r ≥ 5` (SU in dimension `≥ 6`). -/
theorem qs_su_catalog_autCover : ∃ K₀ M : ℕ, ∀ (d : ValidLieTypeIndex) (r : ℕ) (q : PrimePower),
    d.1 = .twistedA r q → 5 ≤ r → K₀ < d.fieldOrder →
    ∀ {S : Type u} [Group S] [Finite S], Group.IsPerfect S → (S ⧸ Subgroup.center S ≃* d.Group) →
    AutCover S M := by
  obtain ⟨K₁, M₁, h₁⟩ := qs_su_even_catalog_autCover.{u}
  obtain ⟨K₂, M₂, h₂⟩ := qs_su_odd_catalog_autCover.{u}
  refine ⟨max K₁ K₂, max M₁ M₂, fun d r q hd hr hK S _ _ hperf e => ?_⟩
  by_cases hodd : Odd r
  · exact (h₁ d r q hd hr hodd (lt_of_le_of_lt (le_max_left _ _) hK) hperf e).mono (le_max_left _ _)
  · exact (h₂ d r q hd hr hodd (lt_of_le_of_lt (le_max_right _ _) hK) hperf e).mono (le_max_right _ _)

end NikolovSegal.Quasisimple.LargeField.U
