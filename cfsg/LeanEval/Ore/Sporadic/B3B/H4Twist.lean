module

public import LeanEval.Ore.Sporadic.B3B.H5Main

/-!
# H4 (model side): every `t`-twist of a commutator is a commutator

If `a, b ∈ G` act as `A, B ∈ Mod` and `B.A` fixes a vector `z₀` with `Om B.u z₀ ≠ 0`, then `t^j ⁅a, b⁆` is a commutator
for every `j` (`⁅a φ⟨z,0⟩, b⁆ = t^{-Om B.u z} ⁅a, b⁆` for `z` fixed by `B.A`).
-/

set_option maxRecDepth 100000

public section

namespace CFSG.LeanEval.Ore.B3B.H4

open scoped Matrix commutatorElement

variable {G : Type*} [Group G] [Finite G] (D : ConjData G)

theorem conj_phi_of_acts {g : G} {B : Mod} (hg : D.Acts g B) (y : Heis frmA) :
    D.φ y * g * (D.φ y)⁻¹ = D.φ (y * iota B y⁻¹) * g := by
  have h := hg y⁻¹
  calc D.φ y * g * (D.φ y)⁻¹ = D.φ y * (g * D.φ y⁻¹ * g⁻¹) * g := by simp only [map_inv]; group
    _ = _ := by rw [h, map_mul]

theorem comm_twist {a b : G} {A B : Mod} (ha : D.Acts a A) (hb : D.Acts b B) {z : V}
    (hz : act B.A z = z) :
    ⁅a * D.φ ⟨z, 0⟩, b⁆ = D.t ^ ((-(Om B.u z)).val) * ⁅a, b⁆ := by
  have hq : (⟨z, 0⟩ : Heis frmA) * iota B (⟨z, 0⟩ : Heis frmA)⁻¹ = Heis.cen (-(Om B.u z)) := by
    refine Heis.ext ?_ ?_
    · simp [Heis.mul_def, Heis.inv_def, iota_apply, act_neg, hz, Heis.cen]
    · simp [Heis.mul_def, Heis.inv_def, iota_apply, act_neg, hz, frmA_B, Heis.cen, Om_neg_right, Om_self]
  have hqA : a * D.φ (Heis.cen (-(Om B.u z))) * a⁻¹ = D.φ (Heis.cen (-(Om B.u z))) := by
    have h := ha (Heis.cen (-(Om B.u z)))
    have e : iota A (Heis.cen (-(Om B.u z))) = Heis.cen (-(Om B.u z)) := by
      simp [iota_apply, act_zero, Heis.cen, Om_zero_right]
    rw [e] at h
    exact h
  calc ⁅a * D.φ ⟨z, 0⟩, b⁆ = a * (D.φ ⟨z, 0⟩ * b * (D.φ ⟨z, 0⟩)⁻¹) * a⁻¹ * b⁻¹ := by
        simp only [commutatorElement_def, mul_inv_rev]; group
    _ = a * (D.φ ((⟨z, 0⟩ : Heis frmA) * iota B (⟨z, 0⟩ : Heis frmA)⁻¹) * b) * a⁻¹ * b⁻¹ := by
        rw [conj_phi_of_acts D hb]
    _ = (a * D.φ (Heis.cen (-(Om B.u z))) * a⁻¹) * ⁅a, b⁆ := by
        rw [hq, commutatorElement_def]; group
    _ = _ := by rw [hqA, D.phi_cen]

theorem solve_scalar : ∀ a : ZMod 3, a ≠ 0 → ∀ c : ZMod 3, ∃ s : ZMod 3, -(s * a) = c := by decide

theorem comm_all_lifts {a b : G} {A B : Mod} (ha : D.Acts a A) (hb : D.Acts b B) {z₀ : V}
    (hz : act B.A z₀ = z₀) (hom : Om B.u z₀ ≠ 0) (j : ℤ) :
    D.t ^ j * ⁅a, b⁆ ∈ commutatorSet G := by
  obtain ⟨s, hs⟩ := solve_scalar _ hom (j : ZMod 3)
  have hz' : act B.A (s • z₀) = s • z₀ := by rw [act_smul, hz]
  have := comm_twist D ha hb hz'
  have e : Om B.u (s • z₀) = s * Om B.u z₀ := by
    simp [Om_smul_right]
  rw [e, hs] at this
  refine ⟨a * D.φ ⟨s • z₀, 0⟩, b, ?_⟩
  rw [this, D.t_zpow_eq]

end CFSG.LeanEval.Ore.B3B.H4
