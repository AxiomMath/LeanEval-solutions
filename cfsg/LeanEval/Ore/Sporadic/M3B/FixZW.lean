module

public import LeanEval.Ore.Sporadic.M3B.StepTM
public import LeanEval.Ore.Sporadic.M3B.Coset

/-!
# M-3B P14: unique fixed points for the involutions of `H0` that are not of fixdim 8

`fixUnique_inv` is the `htype` input of `stepT_index`.  Every involution `g ∈ H0` with
`mfix (ρ g) ≠ 8` is `H0`-conjugate (via a power of `y'g`, `y'g ∈ ker ρ` of odd order) to a
conjugate `h₀ y h₀⁻¹` of `zH0` or `wH0`, and `FixUnique` transports along `H0`-conjugation
(relative to `C = C(tbw)`).
-/

@[expose] public section

set_option linter.unusedSectionVars false

attribute [-instance] instCommGroupOfIsSimpleGroupOfIsNilpotent
  instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

namespace CFSG.LeanEval.Ore.M3B

/-- `FixUnique` relative to a larger group `C`: only conjugators from `C` are considered. -/
def FixUniqueIn {G : Type*} [Group G] (H C : Subgroup G) (x : G) : Prop :=
  ∀ a ∈ C, a⁻¹ * x * a ∈ H → a ∈ H

theorem fixUniqueIn_conj {G : Type*} [Group G] {H C : Subgroup G} (hHC : H ≤ C) {x : G}
    (hx : FixUniqueIn H C x) {h : G} (hh : h ∈ H) : FixUniqueIn H C (h * x * h⁻¹) := by
  intro a ha hxa
  have h1 : (h⁻¹ * a)⁻¹ * x * (h⁻¹ * a) ∈ H := by simpa [mul_assoc] using hxa
  have h2 := hx (h⁻¹ * a) (C.mul_mem (C.inv_mem (hHC hh)) ha) h1
  simpa using H.mul_mem hh h2

theorem fixUniqueIn_of_conj {G : Type*} [Group G] {H C : Subgroup G} (hHC : H ≤ C) {x g c : G}
    (hx : FixUniqueIn H C x) (hc : c ∈ H) (hg : c⁻¹ * x * c = g) : FixUniqueIn H C g := by
  intro a ha hga
  have h1 : (c * a)⁻¹ * x * (c * a) ∈ H := by
    rw [← hg] at hga; simpa [mul_assoc] using hga
  have h2 := hx (c * a) (C.mul_mem (hHC hc) ha) h1
  simpa using H.mul_mem (H.inv_mem hc) h2

open CFSG.HardMathSupport.Timmesfeld.SporadicBalance.ThreeBNF CFSG.AGLEmbedding.Norton.MON5_7
  CFSG.Monster.Generated CFSG.Monster.B.Pinned Module UPure

-- kernel-checked certificate check by `decide`/`simp` over large literal matrix data; default budget too small.
set_option maxHeartbeats 1000000 in
/-- **P14.** Unique fixed points for the involutions of `H0` with `ρ`-fixed space of dimension
`≠ 8`.  Upstream inputs are hypotheses: `ker ρ = Q` (P11), `FixUnique` for `zH0`, `wH0`
(from P13 via `fixUnique_of_centralizer`), and the class data `hcls` of the involutions of
`ρ(H0)` (P9). -/
theorem fixUnique_inv (zH0 wH0 : H0) (hz2 : orderOf zH0 = 2) (hw2 : orderOf wH0 = 2)
    (hzρ : rhoH0 zH0 = -1) (hker : rhoH0.ker = QQ.subgroupOf H0)
    (hFz : FixUniqueIn H0 (Subgroup.centralizer {tbw}) (zH0 : Gmat))
    (hFw : FixUniqueIn H0 (Subgroup.centralizer {tbw}) (wH0 : Gmat))
    (hcls : ∀ A ∈ rhoH0.range, orderOf A = 2 →
      (mfix A = 0 ∧ A = -1) ∨ (mfix A = 4 ∧ ∃ h ∈ rhoH0.range, A = h * rhoH0 wH0 * h⁻¹) ∨
        mfix A = 8) :
    ∀ g : H0, orderOf g = 2 → mfix (rhoH0 g) ≠ 8 →
      ∀ a ∈ Subgroup.centralizer {tbw}, a⁻¹ * (g : Gmat) * a ∈ H0 → a ∈ H0 := by
  haveI : Finite Gmat := CFSG.Monster.Generated.finite_Gmat
  intro g hg2 hg8
  -- the image of `g` is an involution
  have hgg : g * g = 1 := by rw [← pow_two]; exact orderOf_dvd_iff_pow_eq_one.mp (by rw [hg2])
  have hρg1 : rhoH0 g ≠ 1 := by
    intro h1
    have hmem : g ∈ rhoH0.ker := h1
    rw [hker] at hmem
    have h3 : orderOf (g : Gmat) ∣ 3 ^ 13 := orderOf_dvd_of_QQ (Subgroup.mem_subgroupOf.mp hmem)
    rw [Subgroup.orderOf_coe, hg2] at h3
    have : (2 : ℕ) ∣ 3 ^ 13 := h3
    omega
  have hρ2 : orderOf (rhoH0 g) = 2 := by
    apply orderOf_eq_prime
    · rw [← map_pow, pow_two, hgg, map_one]
    · exact hρg1
  have hmem : rhoH0 g ∈ rhoH0.range := ⟨g, rfl⟩
  -- find `y ∈ {zH0, wH0}` and `h₀ ∈ H0` with `ρ(h₀ y h₀⁻¹) = ρ g`
  obtain ⟨y, h₀, hy, hρ, hyo⟩ : ∃ (y : H0), ∃ h₀ : H0,
      (FixUniqueIn H0 (Subgroup.centralizer {tbw}) (y : Gmat)) ∧
        rhoH0 (h₀ * y * h₀⁻¹) = rhoH0 g ∧ orderOf y = 2 := by
    rcases hcls (rhoH0 g) hmem hρ2 with ⟨-, hA⟩ | ⟨-, ⟨h, hh, hA⟩⟩ | h8
    · refine ⟨zH0, 1, hFz, ?_, hz2⟩
      rw [one_mul, inv_one, mul_one, hzρ, hA]
    · obtain ⟨h₀, rfl⟩ := hh
      refine ⟨wH0, h₀, hFw, ?_, hw2⟩
      rw [map_mul, map_mul, map_inv, hA]
    · exact absurd h8 hg8
  have hyy : y * y = 1 := by
    rw [← pow_two]; exact orderOf_dvd_iff_pow_eq_one.mp (by rw [hyo])
  set y' : H0 := h₀ * y * h₀⁻¹ with hy'
  have hy'y' : y' * y' = 1 := by
    rw [hy']
    calc h₀ * y * h₀⁻¹ * (h₀ * y * h₀⁻¹) = h₀ * (y * y) * h₀⁻¹ := by group
      _ = 1 := by rw [hyy]; group
  have hp : y' * g ∈ rhoH0.ker := by
    rw [MonoidHom.mem_ker, map_mul, hρ, ← pow_two, ← map_pow, pow_two, hgg, map_one]
  have hodd : Odd (orderOf (y' * g)) := by
    rw [hker] at hp
    have h3 : orderOf ((y' * g : H0) : Gmat) ∣ 3 ^ 13 :=
      orderOf_dvd_of_QQ (Subgroup.mem_subgroupOf.mp hp)
    rw [Subgroup.orderOf_coe] at h3
    exact Odd.of_dvd_nat (by decide) h3
  obtain ⟨c, hcz, hc⟩ := conj_of_odd hgg hy'y' hodd
  have hFy' := fixUniqueIn_conj (H := H0) (C := Subgroup.centralizer {tbw}) H0_le_C hy h₀.2
  have hgc : (c : Gmat)⁻¹ * ((h₀ : Gmat) * (y : Gmat) * (h₀ : Gmat)⁻¹) * c = (g : Gmat) := by
    have := congrArg (fun z : H0 => (z : Gmat)) hc
    simpa [hy'] using this
  intro a ha hga
  exact fixUniqueIn_of_conj H0_le_C hFy' c.2 hgc a ha hga

end CFSG.LeanEval.Ore.M3B
