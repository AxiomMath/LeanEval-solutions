module

public import Mathlib
public import LeanEval.NikolovSegal.Inputs.Quasisimple.LargeField.U.AutCover
public import LeanEval.NikolovSegal.Inputs.Quasisimple.LargeField.U.Cover
public import CFSG.LieType.Steinberg.CentralExt.PSUMultiplier

/-!
# Quasisimple groups of type `²A_{2m+1}` over large fields (`AutCover`), even rank (node `lfU-qs`)

A perfect `S` with `S/Z(S) ≃* PSU_{2k}(K)` is a quotient of `SU_{2k}(K)` (centrally closed:
`statedSU_exists_section_of_central`); `uh_autCover` is transported along `UH ≃ SU ≃ StatedSU`.
-/

public section

namespace NikolovSegal.Quasisimple.LargeField.U

open CFSG.Open CFSG.Assembly.LowTwoRank CFSG.LieType.Universal.Unitary CFSG.ClassicalGroups.Unitary
  CFSG.LieType.BorelTits

universe u w

variable {K : Type} [Field K] [Finite K] {p f : ℕ} [Fact p.Prime] [CharP K p]

theorem su_centrallyClosed (hK : Nat.card K = (p ^ f) ^ 2) {n : ℕ} (he : Even n) (hn : 4 ≤ n)
    (hq : 4 ≤ p ^ f) : CentrallyClosed.{w} (StatedSU n (p ^ f) K) := by
  intro E _ _ π hπ hcen
  let e : Shrink.{0} E ≃* E := Shrink.mulEquiv
  haveI : Finite (Shrink.{0} E) := inferInstance
  have hker : (π.comp e.toMonoidHom).ker ≤ Subgroup.center (Shrink.{0} E) := by
    intro x hx
    have hx' : e x ∈ Subgroup.center E := hcen hx
    rw [Subgroup.mem_center_iff] at hx' ⊢
    intro y
    apply e.injective
    rw [map_mul, map_mul]
    exact hx' (e y)
  obtain ⟨s, hs⟩ := CFSG.LieType.Steinberg.CentralExt.SUClosed.statedSU_exists_section_of_central hK
    he hn hq (π := π.comp e.toMonoidHom) (hπ.comp e.surjective) hker
  exact ⟨e.toMonoidHom.comp s, fun g => hs g⟩

/-- `AutCover` of the stated `SU_{2k}` over a large field. -/
theorem statedSU_autCover : ∃ K₀ L : ℕ, ∀ (K : Type) [Field K] [Finite K] (p f : ℕ) [Fact p.Prime]
    [CharP K p], Nat.card K = (p ^ f) ^ 2 → K₀ < Nat.card K → ∀ m : ℕ, 2 ≤ m →
    AutCover (StatedSU ((m + 1) + (m + 1)) (p ^ f) K) L := by
  obtain ⟨K₀, L, h⟩ := uh_autCover
  refine ⟨K₀, L, fun K _ _ p f _ _ hK hK₀ m hm => ?_⟩
  exact AutCover.of_mulEquiv ((uhSU (unitaryInvolution K p f) (m + 1)).trans
    (equivStatedSU hK ((m + 1) + (m + 1)))) (h K p f hK hK₀ m hm)

/-- Large-field `AutCover` for every finite perfect `S` with `S/Z(S) ≃* PSU_{2(m+1)}(K)`,
`m ≥ 2`. -/
theorem qs_su_even_autCover : ∃ K₀ M : ℕ, ∀ (K : Type) [Field K] [Finite K] (p f : ℕ) [Fact p.Prime]
    [CharP K p], Nat.card K = (p ^ f) ^ 2 → K₀ < Nat.card K → ∀ m : ℕ, 2 ≤ m →
    ∀ {S : Type u} [Group S] [Finite S], Group.IsPerfect S →
    (S ⧸ Subgroup.center S ≃* StatedProj (StatedSU ((m + 1) + (m + 1)) (p ^ f) K)) → AutCover S M :=
        by
  obtain ⟨K₀, M, h⟩ := statedSU_autCover
  refine ⟨max K₀ 16, M, fun K _ _ p f _ _ hK hK₀ m hm S _ _ hperf e => ?_⟩
  have hKc : K₀ < Nat.card K := lt_of_le_of_lt (le_max_left _ _) hK₀
  have h16 : 16 < Nat.card K := lt_of_le_of_lt (le_max_right _ _) hK₀
  have hq : 4 ≤ p ^ f := by
    by_contra hlt
    push Not at hlt
    have : (p ^ f) ^ 2 ≤ 3 ^ 2 := Nat.pow_le_pow_left (by omega) 2
    omega
  have hn : 4 ≤ (m + 1) + (m + 1) := by omega
  have hev : Even ((m + 1) + (m + 1)) := ⟨m + 1, rfl⟩
  have hsecu : CentrallyClosed.{u} (StatedSU ((m + 1) + (m + 1)) (p ^ f) K) :=
      su_centrallyClosed.{u} (K := K) (p := p) (f := f) hK hev hn hq
  have hsec0 : CentrallyClosed.{0} (StatedSU ((m + 1) + (m + 1)) (p ^ f) K) :=
      su_centrallyClosed.{0} (K := K) (p := p) (f := f) hK hev hn hq
  have hperfG : commutator (StatedSU ((m + 1) + (m + 1)) (p ^ f) K) = ⊤ :=
    (CFSG.LieType.Steinberg.CentralExt.SUClosed.isPerfect_statedSU hK hn).commutator_eq_top
  let Z := (StatedScalars (Fin ((m + 1) + (m + 1))) K).subgroupOf
      (StatedSU ((m + 1) + (m + 1)) (p ^ f) K)
  let q := QuotientGroup.mk' Z
  have hker : q.ker ≤ Subgroup.center (StatedSU ((m + 1) + (m + 1)) (p ^ f) K) := by
    rw [QuotientGroup.ker_mk']
    exact statedScalars_subgroupOf_le_center _ _
  obtain ⟨Φ, hΦ, hΦe⟩ := su_exists_cover (G := StatedSU ((m + 1) + (m + 1)) (p ^ f) K) hsecu q
      (QuotientGroup.mk'_surjective _) hker hperf e
  have hkerΦ : Φ.ker ≤ Subgroup.center (StatedSU ((m + 1) + (m + 1)) (p ^ f) K) := by
    intro g hg
    have h1 : Φ g = 1 := hg
    have := hΦe g
    rw [h1, QuotientGroup.mk_one, map_one] at this
    exact hker (by exact this.symm)
  exact su_autCover_of_cover (h K p f hK hKc m hm) Φ hΦ (su_lift_aut hsec0 hperfG Φ hΦ hkerΦ)

end NikolovSegal.Quasisimple.LargeField.U
