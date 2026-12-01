module

public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.MS.LieModels.Semilinear
public import CFSG.Blueprint.ChevalleyRootGroupsTriangular
public import CFSG.Blueprint.ChevalleyRoots

/-!
# Linear model of `adjointGroup τ K` on the root module

If the automorphisms of `adjointGroup τ K` in a subgroup `Γ` of index `≤ 6` all have the corpus
normal form `h ↦ g · σ(h) · g⁻¹` (`σ` entrywise), then `adjointGroup τ K` has a linear model of
dimension `rank + rootCount` (`≤ 248`) over `K`.
-/

@[expose] public section

namespace NikolovSegal.MS

open CFSG.Blueprint CFSG.Blueprint.Chevalley LieC

/-- `rank + rootCount ≤ 248` for every tag. -/
theorem nat_card_label_le (τ : Tag) : Nat.card (Label τ) ≤ 248 := by
  have h := card_label τ
  have h2 : Nat.card {v : Fin τ.rank → ℤ // IsRoot τ v} = τ.rootCount := by
    rw [Nat.card_eq_fintype_card, card_isRoot]
  rw [Nat.card_eq_fintype_card] at h
  rw [Nat.card_eq_fintype_card, h, ← Nat.card_eq_fintype_card, h2]
  cases τ <;> decide

/-- The linear model of `adjointGroup τ K` on `RootModule τ K`. -/
theorem nonempty_linearModel_adjointGroup (τ : Tag) (K : Type) [Field K]
    (Γ : Subgroup (MulAut (adjointGroup τ K))) (hΓ : Γ.index ≤ 6)
    (h : ∀ α ∈ Γ, ∃ (g : ModGL τ K) (σ : K ≃+* K), ∀ x : adjointGroup τ K,
      (α x : ModGL τ K) = g * Units.map (entrywiseHom σ.toRingHom) (x : ModGL τ K) * g⁻¹) :
    Nonempty (LinearModel (adjointGroup τ K) (Nat.card (Label τ)) K) := by
  classical
  have : Finite (Label τ) := inferInstance
  let e : Label τ ≃ Fin (Nat.card (Label τ)) := Finite.equivFin _
  let c : RootModule τ K ≃ₗ[K] (Fin (Nat.card (Label τ)) → K) :=
    (Finsupp.linearEquivFunOnFinite K K (Label τ)).trans (LinearEquiv.funCongrLeft K K e.symm)
  refine nonempty_linearModel_of_semilinear c (adjointGroup τ K).subtype
    (Subgroup.subtype_injective _) Γ hΓ fun α hα => ?_
  obtain ⟨g, σ, hg⟩ := h α hα
  let m : RootModule τ K ≃+ RootModule τ K := Finsupp.mapRange.addEquiv σ.toAddEquiv
  let gl : RootModule τ K ≃ₗ[K] RootModule τ K := LinearMap.GeneralLinearGroup.toLinearEquiv g
  refine ⟨σ, m.trans gl.toAddEquiv, ?_, ?_⟩
  · intro a v
    have hm : m (a • v) = σ a • m v := by
      ext l; simp [m]
    show gl (m (a • v)) = σ a • gl (m v)
    rw [hm, map_smul]
  · intro s v
    have h1 := congrArg Units.val (hg s)
    simp only [Units.val_mul, Units.coe_map, MonoidHom.coe_coe] at h1
    show ((α s : adjointGroup τ K) : ModGL τ K).val (gl (m v)) =
      gl (m (((s : adjointGroup τ K) : ModGL τ K).val v))
    have hgl : ∀ w, gl w = (g : Module.End K (RootModule τ K)) w := fun w => rfl
    have hc : ∀ w, ((g⁻¹ : ModGL τ K) : Module.End K (RootModule τ K))
        ((g : Module.End K (RootModule τ K)) w) = w := fun w => by
      rw [← Module.End.mul_apply, ← Units.val_mul, inv_mul_cancel]; rfl
    rw [h1, Module.End.mul_apply, Module.End.mul_apply, hgl, hc, hgl]
    congr 1
    exact entrywise_apply_mapRange σ.toRingHom _ v

end NikolovSegal.MS
