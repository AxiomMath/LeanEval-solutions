module

public import CFSG.LieType.Chevalley.TwistedE6OddNormalForm
public import CFSG.LieType.Chevalley.OddTrialityAutomorphismNormalForm
public import CFSG.LieType.Chevalley.EvenTrialityAutomorphismNormalForm
public import CFSG.LocalAnalysis.ComponentClassification.UnbalancedCatalogLargeReeNormalForm

/-!
# Aut-forms for `²E6(q)`, `³D4(q)`, `²F4(q)` (node `lf-autform`)

All three are in the corpus (found late: the survey grep for `MulAut` misses them because the
carriers are `graphFixedRootGroup`/`reeGamma`, not `twistedFixedGroup`):

* `²E6(q)` (`K = F_{q²}`, `σ = Frob_q`):
  `twisted_E6_all_characteristic_exact_automorphism_normal_form`,
  carrier `graphFixedRootGroup TwistTag.E6 K σ`
  (`≃* DerivedCentralQuotient (twistedFixedGroup ..)`),
  `α = conj g * compatDiagAutHom u * fieldActor σ δ`.
* `³D4(q)` (`K = F_{q³}`): `odd_triality_exact_automorphism_normal_form` (`p ≠ 2`) and
  `even_triality_exact_automorphism_normal_form` (`p = 2`), `α = conj g * fieldActor σ δ`.
* `²F4(2^{2a+1})`, `a ≥ 1`: `large_Ree_full_inner_field_automorphism_normal_form`,
  carrier `ReeTag.F4.reeGamma K a`, `α = conj g * reeGammaFieldAut β`.
-/

public section

namespace NikolovSegal.Quasisimple.LargeField.AutForm

open CFSG.Blueprint CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley CFSG.LieType.Ree
  CFSG.LocalAnalysis.ComponentInitial.FourGroupChevalley
  CFSG.ComponentClassification.UnbalancedCatalog

/-- Standard automorphisms of `²E6(q)`: diagonal (compatible with the twist) · field. -/
@[expose] def twistedE6Std (K : Type) [Field K] [Finite K] (σ : K ≃+* K) :
    Set (MulAut (graphFixedRootGroup TwistTag.E6 K σ.toRingHom)) :=
  {γ | ∃ (u : _) (δ : K ≃+* K),
    γ = compatDiagAutHom TwistTag.E6 K σ.toRingHom u * fieldActor σ δ}

theorem af_twistedE6_std_form {p f : ℕ} (hp : p.Prime) (hf : 1 ≤ f) (K : Type) [Field K]
    [Finite K] (hK : Nat.card K = (p ^ f) ^ 2) (σ : K ≃+* K) (hσ : ∀ c, σ c = c ^ (p ^ f))
    (α : MulAut (graphFixedRootGroup TwistTag.E6 K σ.toRingHom)) :
    ∃ γ ∈ twistedE6Std K σ, ∃ g : graphFixedRootGroup TwistTag.E6 K σ.toRingHom,
      α = MulAut.conj g * γ := by
  obtain ⟨-, -, -, -, -, -, -, hex, -⟩ :=
    twisted_E6_all_characteristic_exact_automorphism_normal_form hp hf K hK σ hσ
  obtain ⟨g, u, δ, h⟩ := hex α
  refine ⟨_, ⟨u, δ, rfl⟩, g, ?_⟩
  rw [h, mul_assoc]

/-- Standard automorphisms of `³D4(q)`: field automorphisms of `K = F_{q³}`. -/
@[expose] def triD4Std (K : Type) [Field K] [Finite K] (σ : K ≃+* K) :
    Set (MulAut (graphFixedRootGroup TwistTag.D4 K σ.toRingHom)) :=
  {γ | ∃ δ : K ≃+* K, γ = fieldActor σ δ}

theorem af_triD4_std_form {p f : ℕ} (hp : p.Prime) (hf : 1 ≤ f) (K : Type) [Field K]
    [Finite K] (hK : Nat.card K = (p ^ f) ^ 3) (σ : K ≃+* K) (hσ : ∀ c, σ c = c ^ (p ^ f))
    (α : MulAut (graphFixedRootGroup TwistTag.D4 K σ.toRingHom)) :
    ∃ γ ∈ triD4Std K σ, ∃ g : graphFixedRootGroup TwistTag.D4 K σ.toRingHom,
      α = MulAut.conj g * γ := by
  by_cases hp2 : p = 2
  · subst hp2
    obtain ⟨-, hex, -⟩ := even_triality_exact_automorphism_normal_form hf K hK σ hσ
    obtain ⟨⟨g, δ⟩, hgδ, -⟩ := hex α
    exact ⟨_, ⟨δ, rfl⟩, g, hgδ⟩
  · obtain ⟨-, hex, -⟩ := odd_triality_exact_automorphism_normal_form hp hp2 hf K hK σ hσ
    obtain ⟨⟨g, δ⟩, hgδ, -⟩ := hex α
    exact ⟨_, ⟨δ, rfl⟩, g, hgδ⟩

/-- Standard automorphisms of `²F4(2^{2a+1})`: field automorphisms. -/
@[expose] noncomputable def reeF4Std (K : Type) [Field K] [Finite K] [CharP K ReeTag.F4.prime] (a : ℕ) :
    Set (MulAut (ReeTag.F4.reeGamma K a)) :=
  Set.range (ReeTag.F4.reeGammaFieldAut K a)

theorem af_reeF4_std_form (a : ℕ) (ha : 1 ≤ a) (K : Type) [Field K] [Finite K]
    [CharP K ReeTag.F4.prime] (hK : Nat.card K = 2 ^ (2 * a + 1))
    (α : MulAut (ReeTag.F4.reeGamma K a)) :
    ∃ γ ∈ reeF4Std K a, ∃ g : ReeTag.F4.reeGamma K a, α = MulAut.conj g * γ := by
  obtain ⟨-, hex, -⟩ := large_Ree_full_inner_field_automorphism_normal_form a ha K hK
  obtain ⟨⟨g, β⟩, hgβ, -⟩ := hex α
  exact ⟨_, ⟨β, rfl⟩, g, hgβ⟩

end NikolovSegal.Quasisimple.LargeField.AutForm
