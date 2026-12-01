module

public import CFSG.LieType.Chevalley.GraphFixedD4TorusWords
public import CFSG.LieType.Chevalley.RootCharacterConjugation
public import CFSG.Blueprint.ChevalleyRootArtifact

public section

namespace CFSG.Applications.LeanEval.FiveTransitive

open CFSG.Blueprint CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley
  CFSG.LocalAnalysis.ComponentInitial.FourGroupChevalley

/-- Highest root of `D4` in simple-root coordinates. -/
abbrev d4Theta : Fin 4 → ℤ := ![1, 1, 2, 1]

theorem isRoot_d4Theta : IsRoot TwistTag.D4.tag d4Theta :=
  (RootCertificate.isRoot_iff (Tag.rootCertificate_check _)).2 ⟨22, by decide, by
    funext i
    fin_cases i <;> decide⟩

theorem rootChar_cartanChar_d4Theta {K : Type} [Field K] (c : Fin TwistTag.D4.tag.rank → Kˣ) :
    rootChar (cartanChar c) d4Theta = c ⟨2, by decide⟩ := by
  have e1 : cartanChar c ⟨1, by decide⟩ = c ⟨1, by decide⟩ ^ 2 * (c ⟨2, by decide⟩)⁻¹ := by
    change ∏ j : Fin 4, c j ^ TwistTag.D4.tag.cartan j ⟨1, by decide⟩ = _
    rw [Fin.prod_univ_four]
    have a0 : TwistTag.D4.tag.cartan (0 : Fin 4) ⟨1, by decide⟩ = 0 := rfl
    have a1 : TwistTag.D4.tag.cartan (1 : Fin 4) ⟨1, by decide⟩ = 2 := rfl
    have a2 : TwistTag.D4.tag.cartan (2 : Fin 4) ⟨1, by decide⟩ = -1 := rfl
    have a3 : TwistTag.D4.tag.cartan (3 : Fin 4) ⟨1, by decide⟩ = 0 := rfl
    rw [a0, a1, a2, a3, zpow_zero, zpow_zero, one_mul, mul_one, zpow_neg_one]
    rfl
  have e3 : cartanChar c ⟨3, by decide⟩ = c ⟨3, by decide⟩ ^ 2 * (c ⟨2, by decide⟩)⁻¹ := by
    change ∏ j : Fin 4, c j ^ TwistTag.D4.tag.cartan j ⟨3, by decide⟩ = _
    rw [Fin.prod_univ_four]
    have a0 : TwistTag.D4.tag.cartan (0 : Fin 4) ⟨3, by decide⟩ = 0 := rfl
    have a1 : TwistTag.D4.tag.cartan (1 : Fin 4) ⟨3, by decide⟩ = 0 := rfl
    have a2 : TwistTag.D4.tag.cartan (2 : Fin 4) ⟨3, by decide⟩ = -1 := rfl
    have a3 : TwistTag.D4.tag.cartan (3 : Fin 4) ⟨3, by decide⟩ = 2 := rfl
    rw [a0, a1, a2, a3, zpow_zero, zpow_zero, one_mul, one_mul, zpow_neg_one]
    rw [mul_comm]
    rfl
  change ∏ i : Fin 4, cartanChar c i ^ d4Theta i = _
  rw [Fin.prod_univ_four]
  have h0 := cartanChar_D4_zero c
  have h2 := cartanChar_D4_two c
  change (cartanChar c ⟨0, by decide⟩) ^ (1 : ℤ) * (cartanChar c ⟨1, by decide⟩) ^ (1 : ℤ) *
    (cartanChar c ⟨2, by decide⟩) ^ (2 : ℤ) * (cartanChar c ⟨3, by decide⟩) ^ (1 : ℤ) = _
  rw [h0, e1, h2, e3]
  simp only [zpow_one]
  have : ∀ x y z w : Kˣ, (x ^ 2 * z⁻¹) * (y ^ 2 * z⁻¹) * (x⁻¹ * y⁻¹ * z ^ 2 * w⁻¹) ^ (2 : ℤ) *
      (w ^ 2 * z⁻¹) = z := by
    intro x y z w
    refine Units.ext ?_
    simp only [Units.val_mul, Units.val_pow_eq_pow_val, Units.val_inv_eq_inv_val, zpow_ofNat]
    field_simp
  exact this _ _ _ _

theorem d4tw_torus_scaling {K : Type} [Field K] [Finite K] (σ : K ≃+* K) {q : ℕ} (hq : 2 ≤ q)
    (hK : Nat.card K = q ^ 3) (hσ : ∀ c, σ c = c ^ q) (lam : K) (hlam0 : lam ≠ 0)
    (hlam : σ lam = lam) :
    ∃ g ∈ graphFixedRootGroup TwistTag.D4 K σ.toRingHom, ∀ c : K,
      g * pinnedX TwistTag.D4.tag K (![1, 1, 2, 1] : Fin 4 → ℤ) c * g⁻¹ =
        pinnedX TwistTag.D4.tag K (![1, 1, 2, 1] : Fin 4 → ℤ) (lam * c) := by
  classical
  have := Fintype.ofFinite K
  have hσ3 : ∀ c, σ (σ (σ c)) = c := by
    intro c
    rw [hσ, hσ, hσ, ← pow_mul, ← pow_mul]
    have hc : Fintype.card K = q ^ 3 := by rw [← Nat.card_eq_fintype_card]; exact hK
    have : q * (q * q) = Fintype.card K := by rw [hc]; ring
    rw [this, FiniteField.pow_card]
  have hlmem : lam ∈ orbitField TwistTag.D4 K σ.toRingHom ⟨1, by decide⟩ :=
    (mem_orbitField_D4_one σ).2 hlam
  let s : (orbitField TwistTag.D4 K σ.toRingHom ⟨1, by decide⟩)ˣ :=
    Units.mk0 ⟨lam, hlmem⟩ fun h => hlam0 (congrArg Subtype.val h)
  let w := d4Pair (1 : (orbitField TwistTag.D4 K σ.toRingHom ⟨0, by decide⟩)ˣ) s
  have hg : ((List.finRange TwistTag.D4.foldedTag.rank).map fun a =>
        (orbitH TwistTag.D4 K σ.toRingHom a (w a) : ModGL TwistTag.D4.tag K)).prod ∈
      graphFixedRootGroup TwistTag.D4 K σ.toRingHom := by
    rw [list_prod_orbitH_d4Pair]
    exact mul_mem (orbitH_mem_graphFixedRootGroup _ _ _ _)
      (orbitH_mem_graphFixedRootGroup _ _ _ _)
  refine ⟨_, hg, fun c => ?_⟩
  rw [list_prod_orbitH_eq_rootDiagUnit]
  have h := rootDiagUnit_conj_pinnedX (cartanChar (compatDiag TwistTag.D4 σ.toRingHom w))
    isRoot_d4Theta c
  rw [rootChar_cartanChar_d4Theta] at h
  rw [h, compatDiag_D4]
  rfl

end CFSG.Applications.LeanEval.FiveTransitive
