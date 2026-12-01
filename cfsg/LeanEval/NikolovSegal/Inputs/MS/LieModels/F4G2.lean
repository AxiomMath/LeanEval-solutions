module

public import LeanEval.NikolovSegal.Inputs.MS.LieModels.Defs
public import LeanEval.NikolovSegal.Inputs.MS.LieModels.AdjointModel
public import CFSG.Adapters.CatalogueFieldBridges.Exceptional
public import CFSG.Adapters.TauCetiExceptional.EvenAll
public import CFSG.LieType.Chevalley.EvenF4AutomorphismNormalForm
public import CFSG.LieType.Chevalley.G2ThreeAutomorphismNormalForm
public import CFSG.LocalAnalysis.ComponentClassification.UnbalancedCatalogG2EvenAutomorphisms

/-!
# Linear models: F4, G2

See `BLUEPRINT-MSLie.md` and the docstring of `HasLinearModel`.
-/

@[expose] public section

namespace NikolovSegal.MS

open TauCeti NikolovSegal.T1

universe u

section Corpus

open CFSG.Blueprint CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley CFSG.LieType.Ree

variable {τ : Tag} {K : Type} [Field K]

theorem coe_conj_mul_exactNormalAut_one (g : adjointGroup τ K) (σ : K ≃+* K)
    (x : adjointGroup τ K) :
    ((MulAut.conj g * exactNormalAut τ K 1 σ 0) x : ModGL τ K) =
      (g : ModGL τ K) * Units.map (entrywiseHom σ.toRingHom) (x : ModGL τ K) * (g : ModGL τ K)⁻¹ :=
          by
  rw [MulAut.mul_apply, MulAut.conj_apply, Subgroup.coe_mul, Subgroup.coe_mul,
    coe_exactNormalAut_zero, rootDiagUnit_one, one_mul, inv_one, mul_one, Subgroup.coe_inv]

/-- Linear model when every automorphism has the normal form `conj g * entrywise σ`. -/
theorem nonempty_linearModel_of_normalForm
    (hall : ∀ α : MulAut (adjointGroup τ K), ∃ (g : adjointGroup τ K) (σ : K ≃+* K),
      ∀ x : adjointGroup τ K, (α x : ModGL τ K) = (g : ModGL τ K) *
        Units.map (entrywiseHom σ.toRingHom) (x : ModGL τ K) * (g : ModGL τ K)⁻¹) :
    Nonempty (LieC.LinearModel (adjointGroup τ K) (Nat.card (Label τ)) K) :=
  nonempty_linearModel_adjointGroup τ K ⊤ (by simp) fun α _ => by
    obtain ⟨g, σ, h⟩ := hall α
    exact ⟨g, σ, h⟩

/-- Linear model in the Ree-type cases (`F4` in characteristic 2, `G2` in characteristic 3):
every automorphism is `conj g * Exc ^ k`, and `Exc ^ 2` is the Frobenius. -/
theorem nonempty_linearModel_of_ree (t : ReeTag) (hp : t.prime.Prime) [Finite K] [CharP K t.prime]
    {f : ℕ}
    (hf : 1 ≤ f) (hK : Nat.card K = t.prime ^ f)
    (hex : ∀ α : MulAut (adjointGroup t.tag K), ∃ (g : adjointGroup t.tag K) (k : ℕ),
      α = MulAut.conj g * t.finiteExceptionalAut K ^ k)
    (Θ : MulAut (adjointGroup t.tag K) →* Multiplicative (ZMod (2 * f)))
    (hΘ : ∀ (α : MulAut (adjointGroup t.tag K)) (g : adjointGroup t.tag K) (k : ℕ),
      α = MulAut.conj g * t.finiteExceptionalAut K ^ k →
        Θ α = Multiplicative.ofAdd (k : ZMod (2 * f))) :
    Nonempty (LieC.LinearModel (adjointGroup t.tag K) (Nat.card (Label t.tag)) K) := by
  classical
  let red : Multiplicative (ZMod (2 * f)) →* Multiplicative (ZMod 2) :=
    AddMonoidHom.toMultiplicative (ZMod.castHom (dvd_mul_right 2 f) (ZMod 2)).toAddMonoidHom
  let Γ := (red.comp Θ).ker
  refine nonempty_linearModel_adjointGroup t.tag K Γ ?_ fun α hα => ?_
  · rw [Subgroup.index_ker]
    calc Nat.card (red.comp Θ).range ≤ Nat.card (Multiplicative (ZMod 2)) :=
          Nat.card_le_card_of_injective _ Subtype.val_injective
      _ = 2 := by simp [Nat.card_eq_fintype_card]
      _ ≤ 6 := by norm_num
  · obtain ⟨g, k, hk⟩ := hex α
    have h1 := hΘ α g k hk
    have h2 : (red (Θ α)) = 1 := hα
    rw [h1] at h2
    have h3 : ((k : ZMod 2) = 0) := by
      have : (Multiplicative.toAdd (red (Multiplicative.ofAdd (k : ZMod (2 * f))))) = 0 := by
        rw [h2]; rfl
      simpa [red] using this
    obtain ⟨m, rfl⟩ : 2 ∣ k := (ZMod.natCast_eq_zero_iff _ _).1 h3
    have : Fact t.prime.Prime := ⟨hp⟩
    let σ : K ≃+* K := iterateFrobeniusEquiv K t.prime m
    have hσ : ∀ c, σ c = c ^ t.prime ^ m := fun c => rfl
    have hE : exactNormalAut t.tag K 1 σ 0 = t.finiteFrobeniusAut K ^ m :=
      exactNormalAut_one_eq_finiteFrobeniusAut_pow t hσ
    refine ⟨g, σ, fun x => ?_⟩
    rw [← coe_conj_mul_exactNormalAut_one, hE, hk, finiteExceptionalAut_pow_two_mul]

/-- From a linear model of `adjointGroup τ K` (for every field of order `q.card`) to
`HasLinearModel`, via the corpus bridge to the TauCeti group. -/
theorem hasLinearModel_of_adjoint (τ : Tag) (c : PrimePower → LieTypeIndex)
    (hB : CFSG.TauCetiBridge.Even.UntwistedBridgeAll τ c) (q : PrimePower) (hv : (c q).Valid)
    (hc : (c q).fieldOrder = q.card)
    (hmod : ∀ (K : Type) [Field K] [Finite K], Nat.card K = q.card →
      Nonempty (LieC.LinearModel (adjointGroup τ K) (Nat.card (Label τ)) K)) :
    HasLinearModel.{u} 248 3 ⟨c q, hv⟩ := by
  haveI : Fact q.p.Prime := ⟨q.prime_p⟩
  let K := GaloisField q.p q.exponent
  have hK : Nat.card K = q.card := by
    rw [GaloisField.card _ _ q.exponent_pos.ne', PrimePower.card_def]
  haveI : Fintype K := Fintype.ofFinite K
  obtain ⟨D⟩ := hmod K hK
  obtain ⟨e⟩ := CFSG.Adapters.CatalogueFieldBridges.nonempty_adjointGroup_catEquiv hB hv hK
  obtain ⟨D'⟩ := nonempty_linearModel_of_mulEquiv
    (e.trans (MulEquiv.ulift : ULift.{u} (ValidLieTypeIndex.Group ⟨c q, hv⟩) ≃* _).symm) D
  obtain ⟨D''⟩ := LieC.LinearModel.pad (nat_card_label_le τ) D'
  refine ⟨K, inferInstance, inferInstance, ⟨D''⟩, ?_⟩
  rw [Fintype.card_eq_nat_card, hK, show ((⟨c q, hv⟩ : ValidLieTypeIndex).1.fieldOrder) =
      q.card from hc]
  calc q.card = q.card ^ 1 := (pow_one _).symm
    _ ≤ q.card ^ 3 := Nat.pow_le_pow_right
        (by rw [PrimePower.card_def]; exact pow_pos q.prime_p.pos _) (by norm_num)

end Corpus

open CFSG.Blueprint CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley CFSG.LieType.Ree
  CFSG.LocalAnalysis.ComponentInitial CFSG.ComponentClassification.UnbalancedCatalog

theorem linearModel_F4 (q : PrimePower) (hv : (LieTypeIndex.F4 q).Valid) :
    HasLinearModel.{u} 248 3 ⟨.F4 q, hv⟩ := by
  refine hasLinearModel_of_adjoint .F4 LieTypeIndex.F4
      CFSG.TauCetiBridge.Even.chevalleyBridgesAll.f4
    q hv (by simp) ?_
  intro K _ _ hK
  rw [PrimePower.card_def] at hK
  have hf := q.exponent_pos
  have hp := q.prime_p
  by_cases h2 : q.p = 2
  · have hK2 : Nat.card K = 2 ^ q.exponent := by rw [hK, h2]
    haveI : CharP K ReeTag.F4.prime := finite_field_prime_power_characteristic Nat.prime_two hf hK2
    obtain ⟨-, hNF, ⟨Θ, hΘ, -⟩, -⟩ := even_F4_exact_automorphism_normal_form hf K hK2
    exact nonempty_linearModel_of_ree ReeTag.F4 Nat.prime_two hf hK2
      (fun α => by obtain ⟨⟨g, k⟩, h, -⟩ := hNF α; exact ⟨g, k, h⟩) Θ hΘ
  · obtain ⟨hNF, -⟩ := odd_F4_and_nonexceptional_G2_automorphism_normal_form hp h2 hf K hK .F4
      (Or.inl rfl)
    exact nonempty_linearModel_of_normalForm fun α => by
      obtain ⟨⟨g, σ⟩, h, -⟩ := hNF α; exact ⟨g, σ, h⟩

theorem linearModel_G2 (q : PrimePower) (hv : (LieTypeIndex.G2 q).Valid) :
    HasLinearModel.{u} 248 3 ⟨.G2 q, hv⟩ := by
  refine hasLinearModel_of_adjoint .G2 LieTypeIndex.G2
      CFSG.TauCetiBridge.Even.chevalleyBridgesAll.g2
    q hv (by simp) ?_
  intro K _ _ hK
  have hq3 : 3 ≤ q.card :=
    (LieTypeIndex.inStandardRange_iff _).1 ((LieTypeIndex.valid_iff _).1 hv).1
  rw [PrimePower.card_def] at hK hq3
  have hf := q.exponent_pos
  have hp := q.prime_p
  by_cases h2 : q.p = 2
  · have hK2 : Nat.card K = 2 ^ q.exponent := by rw [hK, h2]
    have hf2 : 2 ≤ q.exponent := by
      rw [h2] at hq3
      by_contra hlt
      have : q.exponent = 1 := by omega
      rw [this] at hq3; omega
    obtain ⟨hNF, -⟩ := even_G2_exact_automorphism_normal_form hf2 K hK2
    exact nonempty_linearModel_of_normalForm fun α => by
      obtain ⟨⟨g, σ⟩, h, -⟩ := hNF α; exact ⟨g, σ, h⟩
  · by_cases h3 : q.p = 3
    · have hK3 : Nat.card K = 3 ^ q.exponent := by rw [hK, h3]
      haveI : CharP K ReeTag.G2.prime :=
          finite_field_prime_power_characteristic Nat.prime_three hf hK3
      obtain ⟨-, hNF, ⟨Θ, hΘ, -⟩, -⟩ := G2_three_exact_automorphism_normal_form hf K hK3
      exact nonempty_linearModel_of_ree ReeTag.G2 Nat.prime_three hf hK3
        (fun α => by obtain ⟨⟨g, k⟩, h, -⟩ := hNF α; exact ⟨g, k, h⟩) Θ hΘ
    · obtain ⟨hNF, -⟩ := odd_F4_and_nonexceptional_G2_automorphism_normal_form hp h2 hf K hK .G2
        (Or.inr ⟨rfl, h3⟩)
      exact nonempty_linearModel_of_normalForm fun α => by
        obtain ⟨⟨g, σ⟩, h, -⟩ := hNF α; exact ⟨g, σ, h⟩

end NikolovSegal.MS
