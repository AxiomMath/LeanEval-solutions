module

public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.MS.LieModels.Defs
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.MS.LieModels.AdjointModel
public import CFSG.Adapters.TauCetiExceptional.EvenAll
public import CFSG.LieType.Chevalley.TwistedE6NormalForm
public import CFSG.LieType.Chevalley.OddTrialityAutomorphismNormalForm
public import CFSG.LieType.Chevalley.EvenTrialityAutomorphismNormalForm
public import CFSG.LieType.Chevalley.TwistedE6OddNormalForm

/-!
# Linear models: twistedE6, trialityD4

See `BLUEPRINT-MSLie.md` and the docstring of `HasLinearModel`.
-/

@[expose] public section

namespace NikolovSegal.MS

open TauCeti NikolovSegal.T1

universe u

section Corpus

open CFSG.Blueprint CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley LieC

/-- Linear model of a subgroup of `ModGL τ K` all of whose automorphisms are
`x ↦ P · σ(x) · P⁻¹`. -/
theorem nonempty_linearModel_of_conj {τ : Tag} {K : Type} [Field K] {S : Type*} [Group S]
    (f : S →* ModGL τ K) (hf : Function.Injective f)
    (h : ∀ α : MulAut S, ∃ (P : ModGL τ K) (σ : K ≃+* K), ∀ x : S,
      f (α x) = P * Units.map (entrywiseHom σ.toRingHom) (f x) * P⁻¹) :
    Nonempty (LinearModel S (Nat.card (Label τ)) K) := by
  classical
  have : Finite (Label τ) := inferInstance
  let e : Label τ ≃ Fin (Nat.card (Label τ)) := Finite.equivFin _
  let c : RootModule τ K ≃ₗ[K] (Fin (Nat.card (Label τ)) → K) :=
    (Finsupp.linearEquivFunOnFinite K K (Label τ)).trans (LinearEquiv.funCongrLeft K K e.symm)
  refine nonempty_linearModel_of_semilinear c f hf ⊤ (by simp) fun α _ => ?_
  obtain ⟨g, σ, hg⟩ := h α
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
    show ((f (α s) : ModGL τ K)).val (gl (m v)) = gl (m (((f s : ModGL τ K)).val v))
    have hgl : ∀ w, gl w = (g : Module.End K (RootModule τ K)) w := fun w => rfl
    have hc : ∀ w, ((g⁻¹ : ModGL τ K) : Module.End K (RootModule τ K))
        ((g : Module.End K (RootModule τ K)) w) = w := fun w => by
      rw [← Module.End.mul_apply, ← Units.val_mul, inv_mul_cancel]; rfl
    rw [h1, Module.End.mul_apply, Module.End.mul_apply, hgl, hc, hgl]
    congr 1
    exact entrywise_apply_mapRange σ.toRingHom _ v

/-- From the twisted bridge and a normal form for the automorphisms of the graph-fixed root group
to `HasLinearModel`. -/
theorem hasLinearModel_of_twisted (t : TwistTag) (c : PrimePower → LieTypeIndex)
    (hB : CFSG.TauCetiBridge.Even.TwistedBridgeAll t c)
    (q : PrimePower) (hv : (c q).Valid) (hc : (c q).fieldOrder = q.card)
    (ht : t.order ≤ 3)
    (hnf : ∀ (K : Type) [Field K] [Finite K] (σ : K ≃+* K), Nat.card K = q.card ^ t.order →
      (∀ x, σ x = x ^ q.card) →
      Nonempty (CFSG.Blueprint.DerivedCentralQuotient (twistedFixedGroup t K σ.toRingHom) ≃*
        graphFixedRootGroup t K σ.toRingHom) ∧
      ∀ α : MulAut (graphFixedRootGroup t K σ.toRingHom), ∃ (g : ModGL t.tag K) (δ : K ≃+* K),
        ∀ x : graphFixedRootGroup t K σ.toRingHom, ((α x : graphFixedRootGroup t K σ.toRingHom) :
          ModGL t.tag K) = g * Units.map (entrywiseHom δ.toRingHom) (x : ModGL t.tag K) * g⁻¹) :
    HasLinearModel.{u} 248 3 ⟨c q, hv⟩ := by
  haveI : Fact q.p.Prime := ⟨q.prime_p⟩
  obtain ⟨K, _, _, hK, -⟩ := CFSG.LieType.SeitzGeneration.exists_field_pow q t.order_pos
  obtain ⟨σ, hσ, -⟩ := finite_graph_field_parameter_fields t q.prime_p q.exponent_pos K
    (by rw [hK, PrimePower.card_def])
  have hσ' : ∀ x, σ x = x ^ q.card := fun x => by rw [hσ, PrimePower.card_def]
  haveI : Fintype K := Fintype.ofFinite K
  obtain ⟨⟨e1⟩, hα⟩ := hnf K σ hK hσ'
  obtain ⟨e2⟩ := hB q hv K hK σ.toRingHom (fun x => hσ' x)
  obtain ⟨D⟩ := nonempty_linearModel_of_mulEquiv
    (e1.symm.trans (e2.trans (MulEquiv.ulift : ULift.{u} (ValidLieTypeIndex.Group ⟨c q, hv⟩) ≃* _).symm))
    (Classical.choice (nonempty_linearModel_of_conj (τ := t.tag) (S := graphFixedRootGroup t K σ.toRingHom)
      (Subgroup.subtype (graphFixedRootGroup t K σ.toRingHom))
      (Subgroup.subtype_injective _) (fun α => by
        obtain ⟨g, δ, h⟩ := hα α
        exact ⟨g, δ, h⟩)))
  obtain ⟨D'⟩ := LieC.LinearModel.pad (nat_card_label_le t.tag) D
  refine ⟨K, inferInstance, inferInstance, ⟨D'⟩, ?_⟩
  rw [Fintype.card_eq_nat_card, hK, show ((⟨c q, hv⟩ : ValidLieTypeIndex).1.fieldOrder) = q.card from hc]
  exact Nat.pow_le_pow_right (by rw [PrimePower.card_def]; exact pow_pos q.prime_p.pos _) ht

end Corpus

open CFSG.Blueprint CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley
  CFSG.LocalAnalysis.ComponentInitial.FourGroupChevalley

theorem linearModel_twistedE6 (q : PrimePower) (hv : (LieTypeIndex.twistedE6 q).Valid) :
    HasLinearModel.{u} 248 3 ⟨.twistedE6 q, hv⟩ := by
  refine hasLinearModel_of_twisted .E6 LieTypeIndex.twistedE6
    CFSG.TauCetiBridge.Even.chevalleyBridgesAll.twistedE6 q hv (by simp) (by decide) ?_
  intro K _ _ σ hK hσ
  rw [PrimePower.card_def] at hK hσ
  obtain ⟨-, -, -, -, -, h6, h7, h8, -, -, -, -, h13, -⟩ :=
    twisted_E6_all_characteristic_exact_automorphism_normal_form q.prime_p q.exponent_pos K
      hK σ hσ
  refine ⟨h13, fun α => ?_⟩
  obtain ⟨g, u, δ, hα⟩ := h8 α
  refine ⟨(g : ModGL TwistTag.E6.tag K) *
    rootDiagUnit TwistTag.E6.tag (compatDiag TwistTag.E6 σ.toRingHom u), δ, fun x => ?_⟩
  rw [hα]
  simp only [MulAut.mul_apply, MulAut.conj_apply, Subgroup.coe_mul, Subgroup.coe_inv, h6, h7,
    mul_inv_rev, mul_assoc]

theorem linearModel_trialityD4 (q : PrimePower) (hv : (LieTypeIndex.trialityD4 q).Valid) :
    HasLinearModel.{u} 248 3 ⟨.trialityD4 q, hv⟩ := by
  refine hasLinearModel_of_twisted .D4 LieTypeIndex.trialityD4
    CFSG.TauCetiBridge.Even.chevalleyBridgesAll.trialityD4 q hv (by simp) (by decide) ?_
  intro K _ _ σ hK hσ
  rw [PrimePower.card_def] at hK hσ
  have hK' : Nat.card K = (q.p ^ q.exponent) ^ 3 := hK
  have key : ∀ (h1 : ∀ (δ : K ≃+* K) (g : graphFixedRootGroup TwistTag.D4 K σ.toRingHom),
      ((fieldActor σ δ g : graphFixedRootGroup TwistTag.D4 K σ.toRingHom) :
        ModGL TwistTag.D4.tag K) = Units.map (entrywiseHom δ.toRingHom) g)
      (h2 : ∀ α : MulAut (graphFixedRootGroup TwistTag.D4 K σ.toRingHom),
        ∃! gδ : graphFixedRootGroup TwistTag.D4 K σ.toRingHom × (K ≃+* K),
          α = MulAut.conj gδ.1 * fieldActor σ gδ.2),
      ∀ α : MulAut (graphFixedRootGroup TwistTag.D4 K σ.toRingHom), ∃ (g : ModGL TwistTag.D4.tag K)
        (δ : K ≃+* K), ∀ x : graphFixedRootGroup TwistTag.D4 K σ.toRingHom,
        ((α x : graphFixedRootGroup TwistTag.D4 K σ.toRingHom) : ModGL TwistTag.D4.tag K) =
          g * Units.map (entrywiseHom δ.toRingHom) (x : ModGL TwistTag.D4.tag K) * g⁻¹ := by
    intro h1 h2 α
    obtain ⟨⟨g, δ⟩, hα, -⟩ := h2 α
    refine ⟨g, δ, fun x => ?_⟩
    rw [hα]
    simp only [MulAut.mul_apply, MulAut.conj_apply, Subgroup.coe_mul, Subgroup.coe_inv, h1]
  by_cases h2 : q.p = 2
  · have hK2 : Nat.card K = (2 ^ q.exponent) ^ 3 := h2 ▸ hK'
    have hσ2 : ∀ c, σ c = c ^ (2 ^ q.exponent) := h2 ▸ hσ
    obtain ⟨h1, h2', -, -, -, -, -, h8⟩ :=
      even_triality_exact_automorphism_normal_form q.exponent_pos K hK2 σ hσ2
    exact ⟨h8, key h1 h2'⟩
  · obtain ⟨h1, h2', -, -, -, -, -, h8⟩ :=
      odd_triality_exact_automorphism_normal_form q.prime_p h2 q.exponent_pos K hK' σ hσ
    exact ⟨h8, key h1 h2'⟩

end NikolovSegal.MS
