module

public import LeanEval.Ore.Sporadic.M3B.FixZW
public import LeanEval.Ore.Sporadic.MLoc.Defs
public import CFSG.Monster.Existence.TwoB

/-!
# L3B, piece 1(b): the 2B mechanism (M-3B analogue of P14)

`twoB_of_mfix`: an involution `x ∈ H0` with `mfix (ρ x) ≠ 8` is `M`-conjugate to `xGmat` (class 2B).
Proof as `fixUnique_inv`: `x` has the `ρ`-image of a conjugate `y' = h₀ y h₀⁻¹` of `zH0` or `wH0`,
`y' x ∈ ker ρ = Q` has odd order, and `conj_of_odd` makes `x` and `y'` conjugate in `H0`.
-/

@[expose] public section

set_option linter.unusedSectionVars false

attribute [-instance] instCommGroupOfIsSimpleGroupOfIsNilpotent
  instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

namespace CFSG.LeanEval.Ore.M3B

open CFSG.HardMathSupport.Timmesfeld.SporadicBalance.ThreeBNF CFSG.AGLEmbedding.Norton.MON5_7
  CFSG.Monster.Generated CFSG.Monster.B.Pinned Module UPure CFSG.Monster.Existence

-- raised heartbeat budget: elaboration of large literal certificate data / big `simp`/`decide` normalisation
set_option maxHeartbeats 1000000 in
/-- Route to 2B: involutions of `H0` whose `ρ`-image has the 2B-type fixed-space dimension (`mfix ≠
4`, i.e. `-1` or `mfix 8`) are conjugate to `xGmat`, given the involution classification `hcls`
of `ρ(H0)`. -/
theorem twoB_of_mfix (zH0 wH0 : H0) (hz2 : orderOf zH0 = 2) (hw2 : orderOf wH0 = 2)
    (hzρ : rhoH0 zH0 = -1) (hker : rhoH0.ker = QQ.subgroupOf H0)
    (hcls : ∀ A ∈ rhoH0.range, orderOf A = 2 →
      (mfix A = 0 ∧ A = -1) ∨ (mfix A = 4 ∧ ∃ h ∈ rhoH0.range, A = h * rhoH0 wH0 * h⁻¹) ∨
        mfix A = 8)
    (hzx : IsConj xGmat (zH0 : Gmat)) (hwx : IsConj xGmat (wH0 : Gmat)) :
    ∀ x : H0, orderOf x = 2 → mfix (rhoH0 x) ≠ 8 → IsConj xGmat (x : Gmat) := by
  haveI : Finite Gmat := CFSG.Monster.Generated.finite_Gmat
  intro g hg2 hg8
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
  obtain ⟨y, h₀, hy, hρ, hyo⟩ : ∃ (y : H0), ∃ h₀ : H0,
      IsConj xGmat (y : Gmat) ∧ rhoH0 (h₀ * y * h₀⁻¹) = rhoH0 g ∧ orderOf y = 2 := by
    rcases hcls (rhoH0 g) hmem hρ2 with ⟨-, hA⟩ | ⟨-, ⟨h, hh, hA⟩⟩ | h8
    · refine ⟨zH0, 1, hzx, ?_, hz2⟩
      rw [one_mul, inv_one, mul_one, hzρ, hA]
    · obtain ⟨h₀, rfl⟩ := hh
      refine ⟨wH0, h₀, hwx, ?_, hw2⟩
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
  obtain ⟨c, -, hc⟩ := conj_of_odd hgg hy'y' hodd
  have hgc : (c : Gmat)⁻¹ * ((h₀ : Gmat) * (y : Gmat) * (h₀ : Gmat)⁻¹) * c = (g : Gmat) := by
    have := congrArg (fun z : H0 => (z : Gmat)) hc
    simpa [hy'] using this
  refine hy.trans (isConj_iff.2 ⟨(c : Gmat)⁻¹ * h₀, ?_⟩)
  rw [← hgc]; group

end CFSG.LeanEval.Ore.M3B

namespace CFSG.LeanEval.Ore.M

open CFSG.Monster.Generated CFSG.Monster.Existence

/-- The centraliser of the 2B involution `xGmat` lies in the matrix-model group `HmatG`. -/
theorem cent_xGmat_le_HmatG_l3b : Subgroup.centralizer ({xGmat} : Set Gmat) ≤ HmatG := by
  intro g hg
  have : g.1 ∈ (cent xGmat).map Gmat.subtype := ⟨g, hg, rfl⟩
  rw [map_cent_xGmat] at this
  exact Subgroup.mem_subgroupOf.2 this

/-- an element commuting with a 2B-conjugate `x` of `xGmat` has an `HmatG`-conjugate -/
theorem noHmat_false {g x : Gmat} (hx : IsConj xGmat x) (hcomm : x * g = g * x) :
    ∃ c : Gmat, c * g * c⁻¹ ∈ HmatG := by
  obtain ⟨c, hc⟩ := isConj_iff.mp hx
  refine ⟨c⁻¹, cent_xGmat_le_HmatG_l3b ?_⟩
  rw [Subgroup.mem_centralizer_iff]
  intro m hm
  rw [Set.mem_singleton_iff.mp hm]
  have : xGmat = c⁻¹ * x * c := by rw [← hc]; group
  rw [this]
  calc c⁻¹ * x * c * (c⁻¹ * g * c⁻¹⁻¹) = c⁻¹ * (x * g) * c := by group
    _ = c⁻¹ * (g * x) * c := by rw [hcomm]
    _ = _ := by group

end CFSG.LeanEval.Ore.M
