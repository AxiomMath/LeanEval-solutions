module

public import LeanEval.Ore.Lie.TrialityD4.RoutePTwBridge
public import LeanEval.Ore.Lie.TrialityD4.RegTw
public import LeanEval.Ore.Lie.TrialityD4.FieldsA
public import LeanEval.Ore.Lie.TrialityD4.FieldsB
public import CFSG.LieType.Steinberg.CentralExt.TrialityTorus

/-!
# ³D₄ route P: the level torus element

`zL μ j = tt₀(μ^a) · tt₁(μ^b)` with `(a, b) = (3, 2)` for `j = 0` and `(2, 1)` for `j = 1`.  In the
adjoint `D₄` group it is `torE`, acting on `X_α` by `μ ^ (level of proj α)` (`zL_char`); it
centralises `Levi j` (level `0`).
-/

public noncomputable section

namespace CFSG.LeanEval.Ore.TrialityD4Core.TorusZ

open CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley CFSG.LieType.Steinberg
  CFSG.LieType.Steinberg.Adjoint CFSG.LieType.Steinberg.TwistedD4 CFSG.LieType.TitsSimplicity
  CFSG.LeanEval.Ore.TrialityD4Core.UW CFSG.LeanEval.Ore.TrialityD4Core.Bridge
  CFSG.LieType.Steinberg.CentralExt.TrialityClosed CFSG.ClassicalInvolution.G2D4Models

variable {K : Type} [Field K] [Finite K] {σ : K →+* K} (hσ : ∀ c, σ (σ (σ c)) = c)

local notation "𝕩" => xPar (rootOperatorFamily d4)

@[expose] def aE (j : Fin (Tag.rank .G2)) : ℕ := if j.val = 0 then 3 else 2
@[expose] def bE (j : Fin (Tag.rank .G2)) : ℕ := if j.val = 0 then 2 else 1

/-- the level torus element -/
@[expose] def zL (μ : (fixedField σ)ˣ) (j : Fin (Tag.rank .G2)) : twistedGroup σ :=
  tt hσ ⟨0, by decide⟩ (show (Apar σ ⟨0, by decide⟩)ˣ from μ ^ aE j) *
    tt hσ ⟨1, by decide⟩ (show (Apar σ ⟨1, by decide⟩)ˣ from sK μ ^ bE j)

theorem zL_mem (μ : (fixedField σ)ˣ) (j : Fin (Tag.rank .G2)) : zL hσ μ j ∈ Tor hσ :=
  (Tor hσ).mul_mem (tt_mem_tor hσ _ _) (tt_mem_tor hσ _ _)

theorem coe_zL (μ : (fixedField σ)ˣ) (j : Fin (Tag.rank .G2)) :
    ((zL hσ μ j : twistedGroup σ) : adjointGroup d4 K) = torE σ (sK μ ^ aE j) (sK μ ^ bE j) := by
  rw [zL, Subgroup.coe_mul, torE]
  congr 1
  · change (slLong σ hσ (HSL (μ ^ aE j)) : adjointGroup d4 K) = _
    rw [slLong_val, slLongE_HSL, map_pow]
    rfl
  · exact slShort_HSL hσ _

theorem om0 : orbitMap (nd 0) = ⟨1, by decide⟩ := rfl
theorem om1 : orbitMap (nd 1) = ⟨1, by decide⟩ := rfl
theorem om2 : orbitMap (nd 2) = ⟨0, by decide⟩ := rfl
theorem om3 : orbitMap (nd 3) = ⟨1, by decide⟩ := rfl

theorem proj_zero (α : Fin d4.rank → ℤ) : proj α ⟨0, by decide⟩ = α (nd 2) := by
  rw [proj_apply, orbitSum, Finset.sum_filter, sum_d4]
  rw [om0, om1, om2, om3]
  simp
  try ring

theorem proj_one (α : Fin d4.rank → ℤ) :
    proj α ⟨1, by decide⟩ = α (nd 0) + α (nd 1) + α (nd 3) := by
  rw [proj_apply, orbitSum, Finset.sum_filter, sum_d4]
  rw [om0, om1, om2, om3]
  simp
  try ring

theorem chi_zL (μ : (fixedField σ)ˣ) (j : Fin (Tag.rank .G2)) (α : Fin d4.rank → ℤ) :
    chi σ (sK μ ^ aE j) (sK μ ^ bE j) α = sK μ ^ (wt (lvlHom j) α) := by
  simp only [chi, map_sigma_sK_pow]
  simp only [← zpow_natCast, ← zpow_mul, ← zpow_add]
  congr 1
  obtain ⟨h0, h1, h2, h3⟩ := pr_eq α
  change _ = proj α (idx j)
  match j with
  | ⟨0, _⟩ =>
    simp only [aE, bE, idx, if_true, proj_one]
    rw [h0, h1, h2, h3]; push_cast; ring
  | ⟨1, _⟩ =>
    simp only [aE, bE, idx, show ¬ ((1 : ℕ) = 0) from by decide, if_false, proj_zero]
    rw [h0, h1, h2, h3]; push_cast; ring

/-- the character of the level torus element -/
@[expose] def chiL (μ : (fixedField σ)ˣ) (j : Fin (Tag.rank .G2)) (α : Fin d4.rank → ℤ) : K :=
  ((sK μ ^ (wt (lvlHom j) α) : Kˣ) : K)

theorem zL_char (μ : (fixedField σ)ˣ) (j : Fin (Tag.rank .G2)) :
    IsTorusChar ((zL hσ μ j : twistedGroup σ) : adjointGroup d4 K) (chiL μ j) := by
  intro α hα c
  rw [coe_zL, torE_conj_xPar σ _ _ hα, chi_zL]
  rfl

theorem chiL_zero {μ : (fixedField σ)ˣ} {j : Fin (Tag.rank .G2)} {α : Fin d4.rank → ℤ}
    (h : wt (lvlHom j) α = 0) : chiL μ j α = 1 := by
  rw [chiL, h, zpow_zero, Units.val_one]

/-- `zL` centralises the twisted root groups of level `0` -/
theorem zL_commute_of_lvl_zero (μ : (fixedField σ)ˣ) (j : Fin (Tag.rank .G2))
    {β : Fin (Tag.rank .G2) → ℤ} (hβ : lvl j β = 0) {x : twistedGroup σ}
    (hx : x ∈ twistedRootGroup σ β) : zL hσ μ j * x = x * zL hσ μ j := by
  rw [mem_twistedRootGroup] at hx
  apply Subtype.ext
  rw [Subgroup.coe_mul, Subgroup.coe_mul]
  have hle : twistedRootSubgroupD4 σ β ≤
      Subgroup.centralizer {((zL hσ μ j : twistedGroup σ) : adjointGroup d4 K)} := by
    refine inf_le_left.trans (iSup₂_le fun α hα => iSup_le fun ⟨c, hc, he⟩ y hy => ?_)
    rw [Subgroup.mem_centralizer_singleton_iff]
    have h0 : wt (lvlHom j) α = 0 := by
      change lvlHom j (proj α) = 0
      rw [proj_apply, he, map_nsmul, lvlHom_apply, hβ, smul_zero]
    exact ((zL_char hσ μ j).commute hα (chiL_zero h0) hy).symm
  exact (Subgroup.mem_centralizer_singleton_iff.1 (hle hx)).symm

theorem lvl_single (j : Fin (Tag.rank .G2)) : lvl j (Pi.single j 1) = 0 := by
  match j with
  | ⟨0, _⟩ => rfl
  | ⟨1, _⟩ => rfl

theorem lvl_neg_single (j : Fin (Tag.rank .G2)) : lvl j (-Pi.single j 1) = 0 := by
  match j with
  | ⟨0, _⟩ => rfl
  | ⟨1, _⟩ => rfl

/-- `zL` centralises the Levi `Levi j` -/
theorem zL_commute_levi (μ : (fixedField σ)ˣ) (j : Fin (Tag.rank .G2)) {b : twistedGroup σ}
    (hb : b ∈ Levi hσ j) : zL hσ μ j * b = b * zL hσ μ j := by
  have hle : Levi hσ j ≤ Subgroup.centralizer {zL hσ μ j} := by
    refine sup_le (A.range_le_of_gen (rho hσ j) _ (fun a => ?_) (fun a => ?_)) fun t ht => ?_
    · exact Subgroup.mem_centralizer_singleton_iff.2
        (zL_commute_of_lvl_zero hσ μ j (lvl_single j) (A.xx_mem_root hσ j a)).symm
    · exact Subgroup.mem_centralizer_singleton_iff.2
        (zL_commute_of_lvl_zero hσ μ j (lvl_neg_single j) (A.yy_mem_root hσ j a)).symm
    · exact Subgroup.mem_centralizer_singleton_iff.2 (FieldsB.tor_comm hσ ht (zL_mem hσ μ j))
  exact (Subgroup.mem_centralizer_singleton_iff.1 (hle hb)).symm

end CFSG.LeanEval.Ore.TrialityD4Core.TorusZ
