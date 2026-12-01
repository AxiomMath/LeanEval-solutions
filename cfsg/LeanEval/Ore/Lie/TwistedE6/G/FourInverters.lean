module

public import LeanEval.Ore.Lie.TwistedE6.G.FourOmega3
public import LeanEval.Ore.Lie.TwistedE6.G.RoutePTorusPow

/-!
# ²E₆(4), node 0: the inverters of `four0_datum` from `four_omega`

Given `ω` inverting `z` and centralising `su6Hom`, and the fixed-point-freeness of `z^m f`, `z^m f⁻¹`
for `3 ∤ m`, every `j : ℤ` splits as `α + β` with the required reality:
* `3 ∣ j`: `(α, β) = (1, j-1)`, `ω = 1`;
* `3 ∤ j`: `(α, β) = (2j, -j)`, `ω` the highest-root Weyl element.
-/

public noncomputable section

namespace CFSG.LeanEval.Ore.TwistedE6Core

open CFSG.Blueprint.Chevalley CFSG.LieType.Steinberg CFSG.LieType.Steinberg.TwistedE6
  CFSG.LieType.Universal CFSG.LieType.Steinberg.Minuscule CFSG.LeanEval.Ore Matrix
  CFSG.LieType.CurtisTits CFSG.LeanEval.Ore.TwistedE6G
open scoped MatrixGroups

variable {k : Type} [Field k] [Finite k] {θ : k →+* k}

theorem HL_map_one (l : List (Fin (Tag.rank .E6) × kˣ)) :
    (HL (l.map fun p => (p.1, (1 : kˣ))) : e6Data_valid.minGroup k) = 1 := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    have e : HL ((p :: l).map fun p => (p.1, (1 : kˣ))) =
        e6Data_valid.hm k p.1 1 * HL (l.map fun p => (p.1, (1 : kˣ))) := by simp [HL]
    rw [e, ih, e6Data_valid.hm_one, one_mul]

theorem z_pow_three (ν : kˣ) (hν3 : ν ^ 3 = 1) (z : fixedGroup k θ)
    (hz : (z : e6Data_valid.minGroup k) = HL (levList0 ν)) : z ^ 3 = 1 := by
  apply Subtype.ext
  rw [Subgroup.coe_pow, hz, HL_pow]
  have h3 : ∀ c : ℤ, (ν ^ c) ^ 3 = 1 := fun c => by
    rw [← _root_.zpow_natCast, ← _root_.zpow_mul, mul_comm, _root_.zpow_mul, _root_.zpow_natCast,
      hν3, _root_.one_zpow]
  have hl : (levList0 ν).map (fun p => (p.1, p.2 ^ 3)) = (levList0 ν).map (fun p => (p.1, (1 : kˣ))) := by
    refine List.map_congr_left fun p hp => ?_
    simp only [levList0, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [h3]
  rw [hl, HL_map_one]
  rfl

theorem four0_inverters (ν : kˣ) (hν3 : ν ^ 3 = 1) (z : fixedGroup k θ)
    (hz : (z : e6Data_valid.minGroup k) = HL (levList0 ν)) (f : SU6 θ)
    (hcent : z * su6Hom θ f = su6Hom θ f * z)
    (hneg : ∀ m : ℤ, ¬ (3 : ℤ) ∣ m → ∀ y ∈ NegRadN k θ (nf 0) 1,
      (z ^ m * su6Hom θ f) * y = y * (z ^ m * su6Hom θ f) → y = 1)
    (hpos : ∀ m : ℤ, ¬ (3 : ℤ) ∣ m → ∀ y ∈ RadN k θ (nf 0) 1,
      (z ^ m * (su6Hom θ f)⁻¹) * y = y * (z ^ m * (su6Hom θ f)⁻¹) → y = 1) :
    ∀ j : ℤ, ∃ (α β : ℤ) (ω : fixedGroup k θ), α + β = j ∧
      (∀ y ∈ NegRadN k θ (nf 0) 1,
        (z ^ α * su6Hom θ f) * y = y * (z ^ α * su6Hom θ f) → y = 1) ∧
      (∀ y ∈ RadN k θ (nf 0) 1,
        (z ^ β * (su6Hom θ f)⁻¹) * y = y * (z ^ β * (su6Hom θ f)⁻¹) → y = 1) ∧
      ω * (z ^ α * su6Hom θ f)⁻¹ * ω⁻¹ = z ^ β * (su6Hom θ f)⁻¹ := by
  intro j
  have hz3 := z_pow_three ν hν3 z hz
  obtain ⟨ω, hωz, hωf⟩ := four_omega ν hν3 z hz
  set F := su6Hom θ f with hF
  have hc : Commute z F := hcent
  have hzj : ∀ m : ℤ, z ^ (3 * m) = 1 := fun m => by rw [_root_.zpow_mul]; simp [hz3]
  by_cases h : (3 : ℤ) ∣ j
  · obtain ⟨m, hm⟩ := h
    refine ⟨1, j - 1, 1, by ring, hneg 1 (by omega), hpos (j - 1) (by omega), ?_⟩
    have e1 : z ^ (j - 1) = z ^ (-1 : ℤ) := by
      have : j - 1 = 3 * m + (-1) := by omega
      rw [this, _root_.zpow_add, hzj m, one_mul]
    rw [e1, inv_one, mul_one, zpow_one, _root_.mul_inv_rev, _root_.zpow_neg_one]
    exact hc.inv_inv.eq.symm
  · refine ⟨2 * j, -j, ω, by ring, hneg (2 * j) (by omega), hpos (-j) (by omega), ?_⟩
    have hcom : Commute ω F := hωf f
    have hFi : ω * F⁻¹ * ω⁻¹ = F⁻¹ := by
      have : Commute ω F⁻¹ := hcom.inv_right
      rw [this.eq]; group
    have hzc : ∀ n : ℤ, ω * z ^ n * ω⁻¹ = (z⁻¹) ^ n := fun n => by
      rw [← hωz, conj_zpow]
    have e2 : z ^ (2 * j) = z ^ (-j) := by
      have : 2 * j = 3 * j + (-j) := by ring
      rw [this, _root_.zpow_add, hzj j, one_mul]
    calc ω * (z ^ (2 * j) * F)⁻¹ * ω⁻¹
        = (ω * F⁻¹ * ω⁻¹) * (ω * (z ^ (2 * j))⁻¹ * ω⁻¹) := by
          rw [_root_.mul_inv_rev]; group
      _ = F⁻¹ * z ^ (2 * j) := by
          rw [hFi, ← _root_.zpow_neg, hzc, _root_.inv_zpow', neg_neg]
      _ = z ^ (-j) * F⁻¹ := by
          rw [e2]; exact (hc.zpow_left (-j)).inv_right.eq.symm

end CFSG.LeanEval.Ore.TwistedE6Core
