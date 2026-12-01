module

public import LeanEval.Ore.Sporadic.B3B.H5Cube3
public import LeanEval.Ore.Sporadic.B3B.NineWFix

/-!
# H5a: L4 for the `9`-type witnesses (R-transitivity on the fibre)
-/

public section

namespace CFSG.LeanEval.Ore.B3B

open scoped Matrix

theorem Om_smul_left (c : ZMod 3) (v w : V) : Om (c • v) w = c * Om v w := by
  simp [Om, smul_dotProduct]

theorem Om_smul_right (v : V) (c : ZMod 3) (w : V) : Om v (c • w) = c * Om v w := by
  simp [Om, Matrix.mulVec_smul, dotProduct_smul]

variable {G : Type*} [Group G] [Finite G]

namespace ConjData

variable {D : ConjData G}

theorem t_zpow_eq (j : ℤ) : D.t ^ j = D.t ^ ((j : ZMod 3).val) := by
  have h : ((j - (((j : ZMod 3).val : ℕ) : ℤ) : ℤ) : ZMod 3) = 0 := by
    push_cast; simp [ZMod.natCast_zmod_val]
  have h3 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).1 h
  have : D.t ^ (j - (((j : ZMod 3).val : ℕ) : ℤ)) = 1 := by
    rw [← orderOf_dvd_iff_zpow_eq_one, D.orderOf_t]; exact_mod_cast h3
  rw [zpow_sub, mul_inv_eq_one, zpow_natCast] at this
  exact this

end ConjData

/-- the four `9`-type witnesses -/
structure W9Data (D : ConjData G) where
  wit : ∀ W ∈ Wset, ∃ w : G, w ∈ commutatorSet G ∧ D.Acts w W

namespace Setup

variable {D : ConjData G} (hD : Setup D)

include hD

/-- **R-transitivity**: conjugating `w` by `φ(Heis)` reaches all of `w · ⟨t⟩` -/
theorem R_trans {w : G} {W : Mod} (hw : D.Acts w W) (v₀ : V) (hv : act W.A v₀ = v₀)
    (hom : Om W.u v₀ ≠ 0) (j : ℤ) : ∃ y : G, y * w * y⁻¹ = w * D.t ^ j := by
  have hsolve : ∀ a : ZMod 3, a ≠ 0 → ∀ b : ZMod 3, ∃ c : ZMod 3, -(c * a) = b := by decide
  obtain ⟨c, hc⟩ := hsolve _ hom (j : ZMod 3)
  set x : Heis frmA := ⟨c • v₀, 0⟩ with hx
  refine ⟨D.φ x, ?_⟩
  have hwx := hw x⁻¹
  have e1 : D.φ x * w * (D.φ x)⁻¹ = D.φ (x * iota W x⁻¹) * w := by
    rw [map_mul, ← hwx, map_inv]; group
  have e2 : x * iota W x⁻¹ = Heis.cen (j : ZMod 3) := by
    refine Heis.ext ?_ ?_
    · simp [hx, Heis.mul_def, Heis.inv_def, iota_apply, Heis.cen, act_neg, act_smul, hv]
    · simp [hx, Heis.mul_def, Heis.inv_def, iota_apply, Heis.cen, act_neg, act_smul, hv, frmA_B,
        Om_smul_left, Om_smul_right, Om_neg_right, Om_self, ← hc]
  have hwA : w ∈ D.Act := ⟨W, hw⟩
  rw [e1, e2, D.phi_cen, ← ConjData.t_zpow_eq]
  exact (Commute.zpow_right (hD.t_central hwA) j).symm.eq

theorem L4_W (W9 : W9Data D) {g : G} (hg : g ∈ D.Act) {m : Mod}
    (hm : m * D.psi g * m⁻¹ ∈ Wset) : g ∈ commutatorSet G := by
  obtain ⟨c1, hc1, hpc1⟩ := hD.psi_surj m
  have hg'A : c1 * g * c1⁻¹ ∈ D.Act := D.Act.mul_mem (D.Act.mul_mem hc1 hg) (D.Act.inv_mem hc1)
  have hpg' : D.psi (c1 * g * c1⁻¹) ∈ Wset := by rw [D.psi_conj hg hc1, hpc1]; exact hm
  obtain ⟨w, hwc, hwa⟩ := W9.wit _ hpg'
  have hwA : w ∈ D.Act := ⟨_, hwa⟩
  have hpw : D.psi w = D.psi (c1 * g * c1⁻¹) := D.psi_eq hwa
  obtain ⟨j, hj⟩ := hD.lift_unique hwA hg'A hpw
  obtain ⟨v₀, hv, hom⟩ := Wset_fix _ hpg'
  obtain ⟨y, hy⟩ := hD.R_trans hwa v₀ hv hom j
  have : c1 * g * c1⁻¹ ∈ commutatorSet G := by
    rw [hj, ← hy]; exact commutatorSet_conj y hwc
  have := commutatorSet_conj c1⁻¹ this
  simpa [mul_assoc] using this

theorem L4_Winv (W9 : W9Data D) {g : G} (hg : g ∈ D.Act) {m : Mod}
    (hm : m * (D.psi g)⁻¹ * m⁻¹ ∈ Wset) : g ∈ commutatorSet G := by
  have h1 : g⁻¹ ∈ commutatorSet G :=
    hD.L4_W W9 (D.Act.inv_mem hg) (by rw [D.psi_inv hg]; exact hm)
  simpa using commutatorSet_inv h1

end Setup

end CFSG.LeanEval.Ore.B3B
