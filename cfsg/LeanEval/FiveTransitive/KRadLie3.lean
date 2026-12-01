module

public import LeanEval.FiveTransitive.KRadLie2
public import LeanEval.FiveTransitive.KRadAbs

public section

namespace CFSG.Applications.LeanEval.FiveTransitive

open CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley CFSG.LieType.Chevalley.RootOps

attribute [local instance] commutatorElement

namespace KRadData

variable {τ : Tag} {KD : KRadData τ} {F : Type} [Field F]

theorem conj_rpx_cases {β : Fin τ.rank → ℤ} (hβ : IsRoot τ β) (hk : β KD.D.k = 0) (s : F)
    {α : Fin τ.rank → ℤ} (hα : α ∈ KD.D.radSet) (c : F) :
    (IsRoot τ (β + α) ∧ (commConst τ β α (1, 1) = 1 ∨ commConst τ β α (1, 1) = -1) ∧
      rpx τ F β s * rpx τ F α c * (rpx τ F β s)⁻¹ =
        rpx τ F (β + α) ((commConst τ β α (1, 1) : F) * s * c) * rpx τ F α c) ∨
    (¬ IsRoot τ (β + α) ∧ rpx τ F β s * rpx τ F α c * (rpx τ F β s)⁻¹ = rpx τ F α c) := by
  have hαr := isRoot_of_radSet hα
  have hkα := rad_k_pos hα
  have hne : β ≠ α := fun h => by rw [h] at hk; omega
  have hne' : β ≠ -α := fun h => by
    have := congrFun h KD.D.k
    simp at this; omega
  obtain ⟨h1, h2⟩ := simply_laced_root_commutator_unit.{0} τ KD.hτ' hβ hαr hne hne'
  by_cases hr : IsRoot τ (β + α)
  · obtain ⟨hu, hform⟩ := h1 hr
    have hG : ⁅rpx τ F β s, rpx τ F α c⁆ =
        rpx τ F (β + α) ((commConst τ β α (1, 1) : F) * s * c) :=
      Subtype.ext (hform F s c)
    refine Or.inl ⟨hr, hu, ?_⟩
    rw [← hG, commutatorElement_def]; group
  · have hc : Commute (rpx τ F β s) (rpx τ F α c) :=
      Subtype.ext (h2 hr F _ (mem_rootSubgroup.2 ⟨s, rfl⟩) _ (mem_rootSubgroup.2 ⟨c, rfl⟩))
    refine Or.inr ⟨hr, ?_⟩
    rw [hc.eq, mul_assoc, mul_inv_cancel, mul_one]

theorem rpx_comm_rho {β : Fin τ.rank → ℤ} (hβ : IsRoot τ β) (hk : β KD.D.k = 0) (s c : F) :
    Commute (rpx τ F β s) (rpx τ F KD.D.rho c) := by
  have hne : β ≠ KD.D.rho := fun h => by rw [h, KD.D.rho_k] at hk; omega
  have hne' : β ≠ -KD.D.rho := fun h => by
    have := congrFun h KD.D.k
    simp [KD.D.rho_k] at this; omega
  refine rpx_comm_of_nil hβ KD.D.isRoot_rho hne hne' ?_ s c
  exact (commPairs_eq_of_simplyLaced KD.hτ' hβ KD.D.isRoot_rho hne hne').2 (not_root_add_rho hβ hk)

theorem E0_comm_rho {e : adjointGroup τ F} (he : e ∈ KD.E0 F) (c : F) :
    Commute e (rpx τ F KD.D.rho c) := by
  refine Subgroup.closure_induction (p := fun e _ => Commute e (rpx τ F KD.D.rho c)) ?_ ?_ ?_ ?_ he
  · rintro g ⟨α, hα | ⟨i, rfl⟩, d, rfl⟩
    · subst hα; exact rpx_comm_self _ _ _
    · exact KD.D.commute_slPin_rad_zG i (Multiplicative.ofAdd d) (Multiplicative.ofAdd c)
  · exact Commute.one_left _
  · intro a b _ _ ha hb; exact ha.mul_left hb
  · intro a _ ha; exact ha.inv_left

theorem L0_comm_rho {l : adjointGroup τ F} (hl : l ∈ KD.L0 F) (c : F) :
    Commute l (rpx τ F KD.D.rho c) := by
  rw [L0_eq_closure] at hl
  refine Subgroup.closure_induction (p := fun e _ => Commute e (rpx τ F KD.D.rho c)) ?_ ?_ ?_ ?_ hl
  · rintro g ⟨β, hβ, hk, d, rfl⟩
    exact rpx_comm_rho hβ (by rw [← KD.hk]; exact hk) d c
  · exact Commute.one_left _
  · intro a b _ _ ha hb; exact ha.mul_left hb
  · intro a _ ha; exact ha.inv_left

theorem K0_comm_rho {k : adjointGroup τ F} (hk : k ∈ KD.K0 F) (c : F) :
    Commute k (rpx τ F KD.D.rho c) := by
  have hle : KD.K0 F ≤ Subgroup.centralizer {rpx τ F KD.D.rho c} := by
    refine sup_le (fun e he => ?_) (fun l hl => ?_)
    · rw [Subgroup.mem_centralizer_iff]
      intro h hh
      rw [Set.mem_singleton_iff.1 hh]
      exact (E0_comm_rho he c).symm.eq
    · rw [Subgroup.mem_centralizer_iff]
      intro h hh
      rw [Set.mem_singleton_iff.1 hh]
      exact (L0_comm_rho hl c).symm.eq
  have := Subgroup.mem_centralizer_iff.1 (hle hk) _ (Set.mem_singleton _)
  exact this.symm

instance hrK_E_normal [Fintype F] : (KD.hrK (F := F)).E.Normal := by
  refine ⟨fun e he k => ?_⟩
  have h1 : (e : adjointGroup τ F) ∈ KD.E0 F := by
    rw [← hrK_E_map]; exact ⟨e, he, rfl⟩
  have h2 := (Subgroup.mem_normalizer_iff.1 (K0_le_normalizer k.2) _).1 h1
  rw [← hrK_E_map] at h2
  obtain ⟨e', he', he''⟩ := h2
  have : e' = k * e * k⁻¹ := Subtype.ext he''
  rw [← this]; exact he'

theorem hrK_Z_eq [Fintype F] :
    Subgroup.closure (Set.range (KD.hrK (F := F)).z) = (KD.hrK (F := F)).Z := by
  have : (((KD.hrK (F := F)).Z : Subgroup (KD.K0 F)) : Set (KD.K0 F)) =
      Set.range (KD.hrK (F := F)).z := MonoidHom.coe_range _
  rw [← this, Subgroup.closure_eq]

instance hrK_Z_normal [Fintype F] : (Subgroup.closure (Set.range (KD.hrK (F := F)).z)).Normal := by
  rw [hrK_Z_eq]
  refine ⟨fun n hn k => ?_⟩
  obtain ⟨c, rfl⟩ := hn
  have hc := K0_comm_rho (KD := KD) k.2 c.toAdd
  have : (k : adjointGroup τ F) * ((KD.hrK (F := F)).z c : adjointGroup τ F) * (k : adjointGroup τ F)⁻¹
      = ((KD.hrK (F := F)).z c : adjointGroup τ F) := by
    have := hc.eq
    change (k : adjointGroup τ F) * rpx τ F KD.D.rho c.toAdd = _ at this
    change (k : adjointGroup τ F) * rpx τ F KD.D.rho c.toAdd * (k : adjointGroup τ F)⁻¹ = rpx τ F KD.D.rho c.toAdd
    rw [this, mul_assoc, mul_inv_cancel, mul_one]
  exact ⟨c, Subtype.ext this.symm⟩

end KRadData

end CFSG.Applications.LeanEval.FiveTransitive
