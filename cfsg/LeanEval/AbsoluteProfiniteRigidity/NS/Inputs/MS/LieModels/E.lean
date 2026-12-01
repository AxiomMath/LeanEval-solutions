module

public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.MS.LieModels.Defs
public import CFSG.Adapters.TauCetiExceptional.EvenAll
public import CFSG.LieType.SeitzGeneration.ExcPlaneModel
public import CFSG.LieType.Chevalley.OrdinaryEFieldGraphQuotient
public import CFSG.Blueprint.ChevalleyRootGroupsTriangular

/-!
# Linear models: E6, E7, E8

See `BLUEPRINT-MSLie.md` and the docstring of `HasLinearModel`.
-/

@[expose] public section

namespace NikolovSegal.MS

open TauCeti NikolovSegal.T1

universe u


/-- Abstract transport: a faithful action of `S` on a module `V ≅ K^N` by linear maps, together
with a subgroup `Γ` of index `≤ 6` of `MulAut S` acting semilinearly, is a `LinearModel`. -/
theorem nonempty_linearModel_of_semilinear_E {S : Type u} [Group S] {K : Type} [Field K]
    {V : Type} [AddCommGroup V] [Module K V] {N : ℕ} (e : V ≃ₗ[K] (Fin N → K))
    (φ : S →* (V →ₗ[K] V)ˣ) (hφ : Function.Injective φ) (Γ : Subgroup (MulAut S))
    (hΓ : Γ.index ≤ 6)
    (h : ∀ α ∈ Γ, ∃ σ : K ≃+* K, ∃ ψ : V ≃+ V, (∀ (a : K) v, ψ (a • v) = σ a • ψ v) ∧
      ∀ (s : S) (v : V), (φ (α s) : V →ₗ[K] V) (ψ v) = ψ ((φ s : V →ₗ[K] V) v)) :
    Nonempty (LieC.LinearModel S N K) := by
  let C : Module.End K V ≃ₐ[K] Module.End K (Fin N → K) :=
    AlgEquiv.ofLinearEquiv (LinearEquiv.conj e)
      (by ext; simp [LinearEquiv.conj_apply]) (fun f g => by ext; simp [LinearEquiv.conj_apply])
  let T : Module.End K V ≃ₐ[K] Matrix (Fin N) (Fin N) K := C.trans LinearMap.toMatrixAlgEquiv'
  let ρ : S →* GL (Fin N) K := (Units.map (T : Module.End K V →* Matrix (Fin N) (Fin N) K)).comp φ
  have hmul : ∀ (s : S) (w : Fin N → K), (ρ s : Matrix (Fin N) (Fin N) K).mulVec w =
      e ((φ s : V →ₗ[K] V) (e.symm w)) := by
    intro s w
    change (T (φ s : V →ₗ[K] V)).mulVec w = _
    simp [T, C, LinearMap.toMatrixAlgEquiv', LinearEquiv.conj_apply]
  refine ⟨⟨ρ, ?_, Γ, hΓ, fun α hα => ?_⟩⟩
  · intro a b hab
    apply hφ
    apply Units.ext
    apply T.injective
    simpa [ρ] using congrArg Units.val hab
  · obtain ⟨σ, ψ, hψ1, hψ2⟩ := h α hα
    refine ⟨σ, e.toAddEquiv.symm.trans (ψ.trans e.toAddEquiv), fun a v => ?_, fun s v => ?_⟩
    · simp [hψ1]
    · simp only [hmul, AddEquiv.trans_apply]
      simp [hψ2]

open CFSG.Blueprint CFSG.Blueprint.Chevalley in
theorem conj_entrywise_apply {τ : Tag} {K : Type} [Field K] (σ : K ≃+* K) (P M : ModGL τ K)
    (v : RootModule τ K) :
    ((P * Units.map (entrywiseHom σ.toRingHom) M * P⁻¹ : ModGL τ K) :
      Module.End K (RootModule τ K)) ((P : Module.End K (RootModule τ K))
        (Finsupp.mapRange σ σ.map_zero v)) =
      (P : Module.End K (RootModule τ K))
        (Finsupp.mapRange σ σ.map_zero ((M : Module.End K (RootModule τ K)) v)) := by
  have hv : ((P⁻¹ * P : ModGL τ K) : Module.End K (RootModule τ K)) = 1 := by
    rw [inv_mul_cancel]; rfl
  simp only [Units.val_mul, Module.End.mul_apply]
  have hv' : ∀ x, ((P⁻¹ : ModGL τ K) : Module.End K (RootModule τ K))
      ((P : Module.End K (RootModule τ K)) x) = x := by
    intro x
    have := congrArg (fun f : Module.End K (RootModule τ K) => f x) hv
    simp only [Units.val_mul, Module.End.mul_apply, Module.End.one_apply] at this
    exact this
  rw [hv']
  congr 1
  exact entrywise_apply_mapRange σ.toRingHom _ v

open CFSG.Blueprint CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley
  CFSG.LocalAnalysis.ComponentInitial.FourGroupChevalley in
/-- The adjoint-type group of type `E6`, `E7`, `E8` over a finite field has a linear model on its
adjoint module, with `Γ` the automorphisms with trivial graph part. -/
theorem linearModel_adjoint_E (τ : Tag) (hτ : τ = .E6 ∨ τ = .E7 ∨ τ = .E8) (K : Type) [Field K]
    [Finite K] {S : Type u} [Group S] (f : S ≃* adjointGroup τ K) :
    Nonempty (LieC.LinearModel S (Fintype.card (Label τ)) K) := by
  classical
  obtain ⟨Θ, -, hΘ, -, -, -⟩ := ordinary_E_field_graph_quotient_and_involutions τ hτ K
  haveI : NeZero (exactE τ) := ⟨(exactE_pos τ).ne'⟩
  let e : RootModule τ K ≃ₗ[K] (Fin (Fintype.card (Label τ)) → K) :=
    (Finsupp.linearEquivFunOnFinite K K (Label τ)).trans
      (LinearEquiv.funCongrLeft K K (Fintype.equivFin (Label τ)).symm)
  let φ : S →* (RootModule τ K →ₗ[K] RootModule τ K)ˣ :=
    (Subgroup.subtype (adjointGroup τ K)).comp f.toMonoidHom
  let Γ0 : Subgroup (MulAut (adjointGroup τ K)) := ((MonoidHom.snd _ _).comp Θ).ker
  have hidx : Γ0.index ≤ 6 := by
    change (((MonoidHom.snd _ _).comp Θ).ker).index ≤ 6
    rw [Subgroup.index_ker]
    calc Nat.card ((MonoidHom.snd (RingAut K) (Multiplicative (ZMod (exactE τ)))).comp Θ).range
        ≤ Nat.card (Multiplicative (ZMod (exactE τ))) := Nat.card_le_card_of_injective _ Subtype.val_injective
      _ = exactE τ := by simp
      _ ≤ 6 := by rcases hτ with rfl | rfl | rfl <;> simp [exactE]
  refine nonempty_linearModel_of_semilinear_E e φ ?_ (Γ0.comap (MulAut.congr f).toMonoidHom) ?_ ?_
  · intro a b hab
    exact f.injective (Subtype.ext (Units.ext (by simpa [φ] using congrArg Units.val hab)))
  · rw [Subgroup.index_comap_of_surjective _ (MulAut.congr f).surjective]
    exact hidx
  · intro α hα
    set α0 := MulAut.congr f α with hα0def
    have hα0 : α0 ∈ Γ0 := hα
    obtain ⟨g, a, σ, ε, hα0e⟩ := exists_conj_mul_exactNormalAut hτ α0
    have hform : ∀ h : adjointGroup τ K, (α0 h : ModGL τ K) = (g : ModGL τ K) * rootDiagUnit τ a *
        exactQ τ K ε * Units.map (entrywiseHom σ.toRingHom) (h : ModGL τ K) *
          (exactQ τ K ε)⁻¹ * (rootDiagUnit τ a)⁻¹ * (g : ModGL τ K)⁻¹ := by
      intro h
      rw [hα0e]
      simp only [MulAut.mul_apply, MulAut.conj_apply, Subgroup.coe_mul, Subgroup.coe_inv,
        coe_exactNormalAut]
      simp only [mul_assoc]
    have hΘα := hΘ α0 g a σ ε hform
    have hε : (ε : ℕ) = 0 := by
      have h1 : (Θ α0).2 = 1 := hα0
      rw [hΘα] at h1
      have h2 : (((ε : ℕ) : ZMod (exactE τ))) = 0 := by simpa using h1
      have := (ZMod.natCast_eq_zero_iff _ _).1 h2
      exact Nat.eq_zero_of_dvd_of_lt this ε.2
    set P : ModGL τ K := (g : ModGL τ K) * rootDiagUnit τ a with hP
    refine ⟨σ, (Finsupp.mapRange.addEquiv σ.toAddEquiv).trans
        (LinearMap.GeneralLinearGroup.toLinearEquiv P).toAddEquiv, ?_, ?_⟩
    · intro c v
      have h : (Finsupp.mapRange.addEquiv σ.toAddEquiv) (c • v) =
          σ c • (Finsupp.mapRange.addEquiv σ.toAddEquiv) v := by
        ext l; simp
      rw [AddEquiv.trans_apply, AddEquiv.trans_apply, h]
      exact map_smul (LinearMap.GeneralLinearGroup.toLinearEquiv P) _ _
    · intro s v
      have hfs : ((φ (α s) : (RootModule τ K →ₗ[K] RootModule τ K)ˣ) : ModGL τ K) =
          P * Units.map (entrywiseHom σ.toRingHom) ((f s : adjointGroup τ K) : ModGL τ K) *
            P⁻¹ := by
        have h1 : (α0 (f s) : adjointGroup τ K) = f (α s) := by
          simp [α0, MulAut.congr_apply]
        have h2 := hform (f s)
        rw [h1, hε, exactQ_zero] at h2
        change ((f (α s) : adjointGroup τ K) : ModGL τ K) = _
        rw [h2, hP]
        simp only [inv_one, mul_one, mul_inv_rev, mul_assoc]
      change (((φ (α s) : (RootModule τ K →ₗ[K] RootModule τ K)ˣ) : ModGL τ K) :
        Module.End K (RootModule τ K)) _ = _
      rw [hfs]
      exact conj_entrywise_apply σ P _ v

open CFSG.Blueprint CFSG.Blueprint.Chevalley in
theorem card_label_le_248 (τ : Tag) (hτ : τ = .E6 ∨ τ = .E7 ∨ τ = .E8) :
    Fintype.card (Label τ) ≤ 248 := by
  rw [card_label, Nat.card_eq_fintype_card, card_isRoot]
  rcases hτ with rfl | rfl | rfl <;> decide

open CFSG.Blueprint CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley in
theorem hasLinearModel_E_aux {τ : Tag} (hτ : τ = .E6 ∨ τ = .E7 ∨ τ = .E8)
    {c : PrimePower → LieTypeIndex} (hB : CFSG.TauCetiBridge.Even.UntwistedBridgeAll τ c)
    (hfo : ∀ q, (c q).fieldOrder = q.card) (q : PrimePower) (hv : (c q).Valid) :
    HasLinearModel.{u} 248 3 ⟨c q, hv⟩ := by
  obtain ⟨K, _, _, hK, -, ⟨e⟩⟩ := CFSG.LieType.SeitzGeneration.exists_catEquiv_adjointGroup hB q hv
  haveI : Fintype K := Fintype.ofFinite K
  obtain ⟨D⟩ := linearModel_adjoint_E τ hτ K
    (MulEquiv.ulift.trans e)
  obtain ⟨D'⟩ := LieC.LinearModel.pad (card_label_le_248 τ hτ) D
  refine ⟨K, inferInstance, inferInstance, ⟨D'⟩, ?_⟩
  rw [← Nat.card_eq_fintype_card, hK]
  show q.card ≤ (c q).fieldOrder ^ 3
  rw [hfo]
  exact Nat.le_self_pow (by norm_num) _

theorem linearModel_E6 (q : PrimePower) (hv : (LieTypeIndex.E6 q).Valid) :
    HasLinearModel.{u} 248 3 ⟨.E6 q, hv⟩ :=
  hasLinearModel_E_aux (Or.inl rfl) CFSG.TauCetiBridge.Even.chevalleyBridgesAll.e6
    LieTypeIndex.fieldOrder_E6 q hv

theorem linearModel_E7 (q : PrimePower) (hv : (LieTypeIndex.E7 q).Valid) :
    HasLinearModel.{u} 248 3 ⟨.E7 q, hv⟩ :=
  hasLinearModel_E_aux (Or.inr (Or.inl rfl)) CFSG.TauCetiBridge.Even.chevalleyBridgesAll.e7
    LieTypeIndex.fieldOrder_E7 q hv

theorem linearModel_E8 (q : PrimePower) (hv : (LieTypeIndex.E8 q).Valid) :
    HasLinearModel.{u} 248 3 ⟨.E8 q, hv⟩ :=
  hasLinearModel_E_aux (Or.inr (Or.inr rfl)) CFSG.TauCetiBridge.Even.chevalleyBridgesAll.e8
    LieTypeIndex.fieldOrder_E8 q hv

end NikolovSegal.MS
