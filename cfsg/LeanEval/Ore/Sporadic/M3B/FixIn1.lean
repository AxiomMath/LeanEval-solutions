module

public import LeanEval.Ore.Sporadic.M3B.FixZW
public import LeanEval.Ore.Sporadic.M3B.Core

/-!
# M3B P14 (generic): lifting and counting in `H0`

For an involution `x ∈ H0`: `ρ`-fusion of involutions lifts to `H0` (`fuse`, `lift`), and
`|C_{H0}(x)| ≥ |T| · |C_R(ρ x)|` for a subgroup `T ≤ Q ∩ C(x)` (`card_cent_H0_ge`).
-/

@[expose] public section

set_option linter.unusedSectionVars false

attribute [-instance] instCommGroupOfIsSimpleGroupOfIsNilpotent
  instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

namespace CFSG.LeanEval.Ore.M3B

open CFSG.HardMathSupport.Timmesfeld.SporadicBalance.ThreeBNF CFSG.AGLEmbedding.Norton.MON5_7
  CFSG.Monster.Generated CFSG.Monster.B.Pinned

theorem odd_of_ker (hker : rhoH0.ker = QQ.subgroupOf H0) {k : H0} (hk : k ∈ rhoH0.ker) :
    Odd (orderOf k) := by
  rw [hker] at hk
  have h3 : orderOf (k : Gmat) ∣ 3 ^ 13 := orderOf_dvd_of_QQ (Subgroup.mem_subgroupOf.mp hk)
  rw [Subgroup.orderOf_coe] at h3
  exact Odd.of_dvd_nat (by decide) h3

/-- involutions of `H0` with the same `ρ`-image are conjugate by an element of `ker ρ` -/
theorem fuse (hker : rhoH0.ker = QQ.subgroupOf H0) {x y : H0} (hx : x * x = 1) (hy : y * y = 1)
    (h : rhoH0 y = rhoH0 x) : ∃ c : H0, rhoH0 c = 1 ∧ c⁻¹ * y * c = x := by
  have hp : y * x ∈ rhoH0.ker := by
    rw [MonoidHom.mem_ker, map_mul, h, ← map_mul, hx, map_one]
  obtain ⟨c, hc, e⟩ := conj_of_odd hx hy (odd_of_ker hker hp)
  exact ⟨c, (Subgroup.zpowers_le.2 hp) hc, e⟩

theorem lift (hker : rhoH0.ker = QQ.subgroupOf H0) {x : H0} (hx : x * x = 1) (h : H0)
    (hh : rhoH0 (h * x * h⁻¹) = rhoH0 x) :
    ∃ s : H0, s * x = x * s ∧ rhoH0 s = rhoH0 h := by
  have hy : (h * x * h⁻¹) * (h * x * h⁻¹) = 1 := by
    calc (h * x * h⁻¹) * (h * x * h⁻¹) = h * (x * x) * h⁻¹ := by group
      _ = 1 := by rw [hx]; group
  obtain ⟨c, hc1, e⟩ := fuse hker hx hy hh
  refine ⟨c⁻¹ * h, ?_, by rw [map_mul, map_inv, hc1, inv_one, one_mul]⟩
  calc c⁻¹ * h * x = (c⁻¹ * (h * x * h⁻¹) * c) * (c⁻¹ * h) := by group
    _ = x * (c⁻¹ * h) := by rw [e]

/-- `|T| · |C_R(ρ x)| ≤ |C_{H0}(x)|` -/
theorem card_cent_H0_ge (hker : rhoH0.ker = QQ.subgroupOf H0) {x : H0} (hx : x * x = 1)
    (T : Subgroup Gmat) (hT1 : T ≤ QQ) (hT2 : T ≤ Subgroup.centralizer ({(x : Gmat)} : Set Gmat)) :
    Nat.card T * Nat.card ↥(Subgroup.centralizer ({rhoH0 x} : Set (GL (Fin 12) (ZMod 3))) ⊓
        rhoH0.range) ≤
      Nat.card ↥(Subgroup.centralizer ({(x : Gmat)} : Set Gmat) ⊓ H0) := by
  haveI : Finite Gmat := CFSG.Monster.Generated.finite_Gmat
  set K := Subgroup.centralizer ({(x : Gmat)} : Set Gmat) ⊓ H0 with hK
  let φ : K →* GL (Fin 12) (ZMod 3) := rhoH0.comp (Subgroup.inclusion (inf_le_right : K ≤ H0))
  have hrange : φ.range = Subgroup.centralizer ({rhoH0 x} : Set (GL (Fin 12) (ZMod 3))) ⊓
      rhoH0.range := by
    ext r
    constructor
    · rintro ⟨k, rfl⟩
      refine Subgroup.mem_inf.2 ⟨?_, ⟨_, rfl⟩⟩
      rw [Subgroup.mem_centralizer_iff]
      intro y hy
      rw [Set.mem_singleton_iff] at hy
      subst hy
      have hk := Subgroup.mem_centralizer_iff.1 (Subgroup.mem_inf.1 k.2).1 (x : Gmat) rfl
      have : (x : H0) * Subgroup.inclusion inf_le_right k = Subgroup.inclusion inf_le_right k * x :=
        Subtype.ext hk
      show rhoH0 x * rhoH0 (Subgroup.inclusion inf_le_right k) =
        rhoH0 (Subgroup.inclusion inf_le_right k) * rhoH0 x
      rw [← map_mul, ← map_mul, this]
    · intro hr
      obtain ⟨hc, ⟨h, rfl⟩⟩ := Subgroup.mem_inf.1 hr
      have hh := Subgroup.mem_centralizer_iff.1 hc (rhoH0 x) rfl
      have hh' : rhoH0 (h * x * h⁻¹) = rhoH0 x := by
        rw [map_mul, map_mul, map_inv]
        calc rhoH0 h * rhoH0 x * (rhoH0 h)⁻¹ = (rhoH0 x * rhoH0 h) * (rhoH0 h)⁻¹ := by rw [← hh]
          _ = rhoH0 x := by group
      obtain ⟨s, hs, hρ⟩ := lift hker hx h hh'
      refine ⟨⟨(s : Gmat), Subgroup.mem_inf.2 ⟨?_, s.2⟩⟩, ?_⟩
      · rw [Subgroup.mem_centralizer_iff]
        intro y hy
        rw [Set.mem_singleton_iff] at hy
        subst hy
        exact (congrArg Subtype.val hs).symm
      · exact hρ
  have hcard := Subgroup.card_ker_mul_card_range φ
  have hT : Nat.card T ≤ Nat.card φ.ker := by
    refine Nat.card_le_card_of_injective (fun t : T => (⟨⟨(t : Gmat),
      Subgroup.mem_inf.2 ⟨hT2 t.2, ?_⟩⟩, ?_⟩ : φ.ker)) ?_
    · have := QQ_le_H0 (hT1 t.2)
      exact this
    · rw [MonoidHom.mem_ker]
      show rhoH0 ⟨(t : Gmat), _⟩ = 1
      have hmem : (⟨(t : Gmat), QQ_le_H0 (hT1 t.2)⟩ : H0) ∈ rhoH0.ker := by
        rw [hker]; exact Subgroup.mem_subgroupOf.2 (hT1 t.2)
      exact hmem
    · intro a b hab
      apply Subtype.ext
      exact congrArg (fun y => ((y.1 : K) : Gmat)) hab
  rw [← hcard, hrange]
  exact Nat.mul_le_mul_right _ hT

end CFSG.LeanEval.Ore.M3B
