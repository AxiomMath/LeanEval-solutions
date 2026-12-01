module

public import LeanEval.Ore.Lie.ReeF4.Gauss.H2LeviS

/-!
# Torus normalises the radicals, negative radicals and `Y_S` (L4); S-block torus action
-/

public noncomputable section

namespace CFSG.LeanEval.Ore.Ree4

open CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley CFSG.LieType.Ree CFSG.LieType.Simplicity
  CFSG.LieType.Ree.LargeReeInvolution CFSG.SectionRank.LargeRee CFSG.LeanEval.Ore

variable {m : ℕ} {K : Type} [Field K] [Finite K] [CharP K ReeTag.F4.prime]
variable (hK : Nat.card K = 2 ^ (2 * m + 1))
include hK

/-- Torus action on the `S`-block (`X_S`). -/
theorem torus_conj_XS {t : reeFixed ReeTag.F4 K m} (ht : t ∈ reeTorusPart ReeTag.F4 K m) :
    ∃ ε₁ ε₂ : Kˣ, ∀ a b : K,
      t * reeXS hK a b * t⁻¹ = reeXS hK ((ε₁ : K) * a) ((ε₂ : K) * b) := by
  obtain ⟨e, he, -⟩ := uc_conj_torus hK (m := m)
  obtain ⟨u, v, h⟩ := he t ht
  refine ⟨u ^ (e 1).1 * v ^ (e 1).2, u ^ (e 2).1 * v ^ (e 2).2, fun a b => ?_⟩
  rw [reeXS, h]
  unfold reeXS
  congr 1
  funext k
  by_cases h1 : k = 1
  · subst h1; simp
  · by_cases h2 : k = 2
    · subst h2; simp
    · simp [Pi.single_apply, h1, h2]

/-- **(L4)** the torus normalises `radA`. -/
theorem radA_conj_torus {t q : reeFixed ReeTag.F4 K m} (ht : t ∈ reeTorusPart ReeTag.F4 K m)
    (hq : q ∈ radA hK) : t * q * t⁻¹ ∈ radA hK := by
  obtain ⟨e, he, -⟩ := uc_conj_torus hK (m := m)
  obtain ⟨u, v, h⟩ := he t ht
  obtain ⟨x, rfl, hx⟩ := hq
  exact ⟨_, h x, by simp [hx]⟩

/-- **(L4)** the torus normalises `radS`. -/
theorem radS_conj_torus {t q : reeFixed ReeTag.F4 K m} (ht : t ∈ reeTorusPart ReeTag.F4 K m)
    (hq : q ∈ radS hK) : t * q * t⁻¹ ∈ radS hK := by
  obtain ⟨e, he, -⟩ := uc_conj_torus hK (m := m)
  obtain ⟨u, v, h⟩ := he t ht
  obtain ⟨x, rfl, hx1, hx2⟩ := hq
  exact ⟨_, h x, by simp [hx1], by simp [hx2]⟩


theorem w0_conj_torus {t : reeFixed ReeTag.F4 K m} (ht : t ∈ reeTorusPart ReeTag.F4 K m) :
    (reeLongRep ReeTag.F4 K m)⁻¹ * t * reeLongRep ReeTag.F4 K m ∈ reeTorusPart ReeTag.F4 K m := by
  have hw0 : ∀ α : Root ReeTag.F4.tag,
      (((coxeterSystem ReeTag.F4.tag).wordProd ReeTag.F4.longWord) • α).1 = -α.1 := fun α =>
    congrArg Subtype.val (wordProd_longWord_smul ReeTag.F4 α)
  have h := nrep_conj_of_mem_H (K := K) hw0 (inv_mem (show (t : adjointGroup ReeTag.F4.tag K) ∈
    (nativeData ReeTag.F4.tag K).H from ht))
  change (((reeLongRep ReeTag.F4 K m)⁻¹ * t * reeLongRep ReeTag.F4 K m :
    reeFixed ReeTag.F4 K m) : adjointGroup ReeTag.F4.tag K) ∈ (nativeData ReeTag.F4.tag K).H
  have e : ((reeLongRep ReeTag.F4 K m)⁻¹ * t * reeLongRep ReeTag.F4 K m :
      reeFixed ReeTag.F4 K m) = ((reeLongRep ReeTag.F4 K m)⁻¹ : reeFixed ReeTag.F4 K m) *
        t * reeLongRep ReeTag.F4 K m := rfl
  have e2 : (((reeLongRep ReeTag.F4 K m)⁻¹ * t * reeLongRep ReeTag.F4 K m :
      reeFixed ReeTag.F4 K m) : adjointGroup ReeTag.F4.tag K) =
      (t : adjointGroup ReeTag.F4.tag K)⁻¹ := by
    have h' : (nrep ReeTag.F4.tag K ((coxeterSystem ReeTag.F4.tag).wordProd ReeTag.F4.longWord)) *
        (t : adjointGroup ReeTag.F4.tag K)⁻¹ *
        (nrep ReeTag.F4.tag K ((coxeterSystem ReeTag.F4.tag).wordProd ReeTag.F4.longWord))⁻¹ =
        (t : adjointGroup ReeTag.F4.tag K) := by
      rw [h, inv_inv]
    change (nrep ReeTag.F4.tag K ((coxeterSystem ReeTag.F4.tag).wordProd ReeTag.F4.longWord))⁻¹ *
      (t : adjointGroup ReeTag.F4.tag K) *
      nrep ReeTag.F4.tag K ((coxeterSystem ReeTag.F4.tag).wordProd ReeTag.F4.longWord) = _
    generalize (nrep ReeTag.F4.tag K ((coxeterSystem ReeTag.F4.tag).wordProd
      ReeTag.F4.longWord)) = n at h' ⊢
    generalize (t : adjointGroup ReeTag.F4.tag K) = g at h' ⊢
    calc n⁻¹ * g * n = n⁻¹ * (n * g⁻¹ * n⁻¹) * n := by rw [h']
      _ = g⁻¹ := by group
  rw [e2]
  exact inv_mem (show (t : adjointGroup ReeTag.F4.tag K) ∈ (nativeData ReeTag.F4.tag K).H from ht)

/-- `negS = w₀ radS w₀⁻¹`. -/
@[expose] def negS : Subgroup (reeFixed ReeTag.F4 K m) :=
  (radS hK).map (MulAut.conj (reeLongRep ReeTag.F4 K m)).toMonoidHom

theorem negA_conj_torus {t n : reeFixed ReeTag.F4 K m} (ht : t ∈ reeTorusPart ReeTag.F4 K m)
    (hn : n ∈ negA hK (m := m)) : t * n * t⁻¹ ∈ negA hK (m := m) := by
  obtain ⟨q, hq, rfl⟩ := Subgroup.mem_map.1 hn
  refine Subgroup.mem_map.2 ⟨_, radA_conj_torus hK (w0_conj_torus hK ht) hq, ?_⟩
  simp only [MulEquiv.toMonoidHom_eq_coe, MonoidHom.coe_coe, MulAut.conj_apply]
  group

theorem negS_conj_torus {t n : reeFixed ReeTag.F4 K m} (ht : t ∈ reeTorusPart ReeTag.F4 K m)
    (hn : n ∈ negS hK (m := m)) : t * n * t⁻¹ ∈ negS hK (m := m) := by
  obtain ⟨q, hq, rfl⟩ := Subgroup.mem_map.1 hn
  refine Subgroup.mem_map.2 ⟨_, radS_conj_torus hK (w0_conj_torus hK ht) hq, ?_⟩
  simp only [MulEquiv.toMonoidHom_eq_coe, MonoidHom.coe_coe, MulAut.conj_apply]
  group


theorem reeYS_conj_torus {t y : reeFixed ReeTag.F4 K m} (ht : t ∈ reeTorusPart ReeTag.F4 K m)
    (hy : y ∈ reeYS m K) : t * y * t⁻¹ ∈ reeYS m K := by
  have hK' : Nat.card K = ReeTag.F4.prime ^ (2 * m + 1) := hK
  set n : reeFixed ReeTag.F4 K m := relNrepHom K m (blockGen 1) with hndef
  have hnn : n * n = 1 := relNrepHom_blockGen_mul_self 1
  have hn : n⁻¹ = n := inv_eq_of_mul_eq_one_right hnn
  have hnc : (n : adjointGroup ReeTag.F4.tag K) =
      nrep ReeTag.F4.tag K (ReeTag.F4.blockElt (fi 1)) := coe_relNrepHom_blockGen_one
  have hnT : n * t * n ∈ reeTorusPart ReeTag.F4 K m := by
    have e : n * t * n = n * t * n⁻¹ := by rw [hn]
    rw [e]
    show ((n : adjointGroup ReeTag.F4.tag K) * (t : adjointGroup ReeTag.F4.tag K) *
      (n : adjointGroup ReeTag.F4.tag K)⁻¹) ∈ (nativeData ReeTag.F4.tag K).H
    rw [hnc]
    exact nrep_conj_mem_H (K := K) (t := ReeTag.F4) (ReeTag.F4.blockElt (fi 1)) ht
  obtain ⟨x, hx, rfl⟩ := Subgroup.mem_map.1 hy
  refine Subgroup.mem_map.2 ⟨(n * t * n) * x * (n * t * n)⁻¹, ?_, ?_⟩
  · exact conj_mem_Uminus_of_mem_H hnT hx
  · simp only [MulEquiv.toMonoidHom_eq_coe, MonoidHom.coe_coe, MulAut.conj_apply]
    have e1 : (n * t * n)⁻¹ = n * t⁻¹ * n := by simp [mul_inv_rev, hn, mul_assoc]
    rw [e1, hn]
    calc n * (n * t * n * x * (n * t⁻¹ * n)) * n =
        (n * n) * t * (n * x * n) * t⁻¹ * (n * n) := by group
      _ = t * (n * x * n) * t⁻¹ := by rw [hnn]; group

end CFSG.LeanEval.Ore.Ree4
