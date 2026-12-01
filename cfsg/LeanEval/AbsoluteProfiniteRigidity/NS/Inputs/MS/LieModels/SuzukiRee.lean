module

public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.MS.LieModels.Defs
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.MS.LieModels.Semilinear
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.MS.LieModels.MatrixNormalForm
public import CFSG.RankThree.SteinbergR3ESuzukiFieldSplitting
public import CFSG.StronglyEmbedded.Catalog.Suzuki
public import CFSG.LieType.SeitzGeneration.ExcParabolicReeF4
public import CFSG.LieType.SeitzGeneration.ExcParabolicReeG2
public import CFSG.RankThree.PartTwo.KFacts.AutLargeRee
public import CFSG.SignalizerFunctorTheorem.CatalogBridge.SmallReeWard
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.MS.LieModels.AdjointModel
public import CFSG.LocalAnalysis.ShultStronglyClosedTI.SuzukiModelPointStructureTransport

/-!
# Linear models: suzuki, reeG2, reeF4

See `BLUEPRINT-MSLie.md` and the docstring of `HasLinearModel`.
-/

@[expose] public section

namespace NikolovSegal.MS

open TauCeti NikolovSegal.T1

universe u

/-- The Suzuki group `Sz(2^(2m+1))` (as a matrix group over `𝔽_{2^(2m+1)}`) has a `4`-dimensional
linear model: every automorphism is `conj g ∘ entrywise σ`. -/
theorem nonempty_linearModel_suzukiGroup (m : ℕ) (hm : 1 ≤ m) :
    Nonempty (LieC.LinearModel (CFSG.Blueprint.suzukiGroup m (GaloisField 2 (2 * m + 1))) 4
      (GaloisField 2 (2 * m + 1))) := by
  have hK : Nat.card (GaloisField 2 (2 * m + 1)) = 2 ^ (2 * m + 1) := by
    rw [GaloisField.card _ _ (by omega)]
  obtain ⟨hent, ⟨e, he⟩, -⟩ :=
    CFSG.RankThree.Automorphisms.Suzuki_full_field_automorphism_splitting m hm _ hK
  refine nonempty_linearModel_of_matrix_normalForm _ ⊤ (by simp) fun α _ => ?_
  obtain ⟨g, σ, hα⟩ : ∃ (g : CFSG.Blueprint.suzukiGroup m (GaloisField 2 (2 * m + 1)))
      (σ : GaloisField 2 (2 * m + 1) ≃+* GaloisField 2 (2 * m + 1)),
      α = MulAut.conj g * CFSG.SignalizerFunctorTheorem.NearModels.Suzuki.szFieldAut m _ σ := by
    obtain ⟨⟨g, σ⟩, hgσ⟩ := e.surjective α
    exact ⟨g, σ, by rw [← he, hgσ]⟩
  refine ⟨(g : GL (Fin 4) (GaloisField 2 (2 * m + 1))), σ, fun x => ?_⟩
  rw [hα]
  simp [MulAut.mul_apply, MulAut.conj_apply, hent]

theorem linearModel_suzuki (m : ℕ) (hv : (LieTypeIndex.suzuki m).Valid) :
    HasLinearModel.{u} 248 3 ⟨.suzuki m, hv⟩ := by
  have hm : 1 ≤ m := (LieTypeIndex.inStandardRange_iff _).1 ((LieTypeIndex.valid_iff _).1 hv).1
  have hK : Nat.card (GaloisField 2 (2 * m + 1)) = 2 ^ (2 * m + 1) := by
    rw [GaloisField.card _ _ (by omega)]
  haveI : Fintype (GaloisField 2 (2 * m + 1)) := Fintype.ofFinite _
  obtain ⟨D⟩ := nonempty_linearModel_suzukiGroup m hm
  let e₁ : ValidLieTypeIndex.Group ⟨.suzuki m, hv⟩ ≃*
      CFSG.Blueprint.suzukiGroup m (GaloisField 2 (2 * m + 1)) :=
    (CFSG.BenderSuzuki.Catalog.groupEquivSuzukiMatrixGroup hv).trans
      (CFSG.ShultStronglyClosedTI.SuzukiModel.suzukiGroupEquivSuzukiMatrixGroup hK).symm
  obtain ⟨D'⟩ := nonempty_linearModel_of_mulEquiv
    (e₁.symm.trans (MulEquiv.ulift : ULift.{u} (ValidLieTypeIndex.Group ⟨.suzuki m, hv⟩) ≃* _).symm) D
  obtain ⟨D''⟩ := LieC.LinearModel.pad (by norm_num : 4 ≤ 248) D'
  refine ⟨_, inferInstance, inferInstance, ⟨D''⟩, ?_⟩
  rw [Fintype.card_eq_nat_card, hK]
  rw [show ((⟨.suzuki m, hv⟩ : ValidLieTypeIndex).1.fieldOrder) = 2 ^ (2 * m + 1) from
    LieTypeIndex.fieldOrder_suzuki m]
  exact Nat.le_self_pow (by norm_num) _

section Ree

open CFSG.Blueprint CFSG.Blueprint.Chevalley CFSG.LieType.Ree

/-- The linear model of a subgroup `H ≤ GL(RootModule τ K)` on the root module, assuming the
automorphisms in a subgroup `Γ` of index `≤ 6` have the form `conj g ∘ entrywise σ`. -/
theorem nonempty_linearModel_of_subgroup_normalForm (τ : Tag) (K : Type) [Field K]
    (H : Subgroup (ModGL τ K)) (Γ : Subgroup (MulAut H)) (hΓ : Γ.index ≤ 6)
    (h : ∀ α ∈ Γ, ∃ (g : ModGL τ K) (σ : K ≃+* K), ∀ x : H,
      (α x : ModGL τ K) = g * Units.map (entrywiseHom σ.toRingHom) (x : ModGL τ K) * g⁻¹) :
    Nonempty (LieC.LinearModel H (Nat.card (Label τ)) K) := by
  classical
  have : Finite (Label τ) := inferInstance
  let e : Label τ ≃ Fin (Nat.card (Label τ)) := Finite.equivFin _
  let c : RootModule τ K ≃ₗ[K] (Fin (Nat.card (Label τ)) → K) :=
    (Finsupp.linearEquivFunOnFinite K K (Label τ)).trans (LinearEquiv.funCongrLeft K K e.symm)
  refine nonempty_linearModel_of_semilinear c H.subtype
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
    show ((α s : H) : ModGL τ K).val (gl (m v)) =
      gl (m (((s : H) : ModGL τ K).val v))
    have hgl : ∀ w, gl w = (g : Module.End K (RootModule τ K)) w := fun w => rfl
    have hc : ∀ w, ((g⁻¹ : ModGL τ K) : Module.End K (RootModule τ K))
        ((g : Module.End K (RootModule τ K)) w) = w := fun w => by
      rw [← Module.End.mul_apply, ← Units.val_mul, inv_mul_cancel]; rfl
    rw [h1, Module.End.mul_apply, Module.End.mul_apply, hgl, hc, hgl]
    congr 1
    exact entrywise_apply_mapRange σ.toRingHom _ v

/-- Ree-type linear model from the normal form `α = conj x * reeGammaFieldAut τ`. -/
theorem nonempty_linearModel_reeGamma (t : ReeTag) {K : Type} [Field K] [Finite K]
    [CharP K t.prime] {a : ℕ}
    (hex : ∀ α : MulAut (t.reeGamma K a), ∃ (x : t.reeGamma K a) (β : K ≃+* K),
      α = MulAut.conj x * t.reeGammaFieldAut K a β) :
    Nonempty (LieC.LinearModel (t.reeGamma K a) (Nat.card (Label t.tag)) K) :=
  nonempty_linearModel_of_subgroup_normalForm t.tag K _ ⊤ (by simp) fun α _ => by
    obtain ⟨x, β, hα⟩ := hex α
    refine ⟨(x : ModGL t.tag K), β, fun y => ?_⟩
    rw [hα]
    simp [MulAut.mul_apply, MulAut.conj_apply, ReeTag.coe_reeGammaFieldAut]

end Ree

theorem linearModel_reeG2 (m : ℕ) (hv : (LieTypeIndex.reeG2 m).Valid) :
    HasLinearModel.{u} 248 3 ⟨.reeG2 m, hv⟩ := by
  have hm : 1 ≤ m := (LieTypeIndex.inStandardRange_iff _).1 ((LieTypeIndex.valid_iff _).1 hv).1
  obtain ⟨X, _, _, _, hX, ⟨e⟩⟩ := CFSG.LieType.SeitzGeneration.exists_reeGamma_equiv_cat_G2 hv
  haveI : Fintype X := Fintype.ofFinite X
  obtain ⟨D⟩ := nonempty_linearModel_reeGamma CFSG.LieType.Ree.ReeTag.G2 (K := X) (a := m)
    (fun α => by
      obtain ⟨x, τ, h⟩ := CFSG.SignalizerFunctorTheorem.CatalogBridge.smallReeOuterIsField m hm X hX α
      exact ⟨x, τ, h⟩)
  obtain ⟨D'⟩ := nonempty_linearModel_of_mulEquiv
    (e.symm.trans (MulEquiv.ulift : ULift.{u} (ValidLieTypeIndex.Group ⟨.reeG2 m, hv⟩) ≃* _).symm) D
  obtain ⟨D''⟩ := LieC.LinearModel.pad (nat_card_label_le CFSG.LieType.Ree.ReeTag.G2.tag) D'
  refine ⟨X, inferInstance, inferInstance, ⟨D''⟩, ?_⟩
  rw [Fintype.card_eq_nat_card, hX]
  rw [show ((⟨.reeG2 m, hv⟩ : ValidLieTypeIndex).1.fieldOrder) = 3 ^ (2 * m + 1) from
    LieTypeIndex.fieldOrder_reeG2 m]
  exact Nat.le_self_pow (by norm_num) _

theorem linearModel_reeF4 (m : ℕ) (hv : (LieTypeIndex.reeF4 m).Valid) :
    HasLinearModel.{u} 248 3 ⟨.reeF4 m, hv⟩ := by
  obtain ⟨X, _, _, _, hm, hX, -, ⟨e⟩⟩ := CFSG.LieType.SeitzGeneration.exists_reeGamma_equiv_cat hv
  haveI : Fintype X := Fintype.ofFinite X
  obtain ⟨D⟩ := nonempty_linearModel_reeGamma CFSG.LieType.Ree.ReeTag.F4 (K := X) (a := m)
    (fun α => by
      obtain ⟨x, τ, h⟩ :=
        (CFSG.RankThree.PartTwo.KFacts.largeRee_automorphism_normal_form (a := m) (K := X) hm hX).1 α
      exact ⟨x, τ, h⟩)
  obtain ⟨D'⟩ := nonempty_linearModel_of_mulEquiv
    (e.symm.trans (MulEquiv.ulift : ULift.{u} (ValidLieTypeIndex.Group ⟨.reeF4 m, hv⟩) ≃* _).symm) D
  obtain ⟨D''⟩ := LieC.LinearModel.pad (nat_card_label_le CFSG.LieType.Ree.ReeTag.F4.tag) D'
  refine ⟨X, inferInstance, inferInstance, ⟨D''⟩, ?_⟩
  rw [Fintype.card_eq_nat_card, hX]
  rw [show ((⟨.reeF4 m, hv⟩ : ValidLieTypeIndex).1.fieldOrder) = 2 ^ (2 * m + 1) from
    LieTypeIndex.fieldOrder_reeF4 m]
  exact Nat.le_self_pow (by norm_num) _

end NikolovSegal.MS
