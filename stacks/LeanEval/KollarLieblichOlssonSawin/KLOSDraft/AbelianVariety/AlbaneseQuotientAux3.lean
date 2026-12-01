module

public import StacksFrontier.AlgebraicGeometry.Properties.Normal
public import StacksFrontier.AlgebraicGeometry.FiniteLocallyFree.Finrank
public import StacksFrontier.AlgebraicGeometry.FiniteLocallyFree.FiniteFlat
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.AbelianVariety.AlbaneseQuotientAux2

set_option maxSynthPendingDepth 3

/-!
# Local data for the Galois quotient (node AV-E1)

Restriction of the action of `G` to the preimage `π⁻¹ V` of an affine open `V`, and the local
descent / transitivity statements obtained from `KLOS.AV.affine_galois_factor` and
`KLOS.AV.affine_galois_transitive`.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite

universe u

namespace KLOS.AV

section Restrict

variable {X : Scheme.{u}} {G : Type u} [Group G] (ρ : G →* End X) (U : X.Opens)
  (hU : ∀ γ, U ≤ ((ρ γ).asHom) ⁻¹ᵁ U)

/-- Restriction of an action of `G` on `X` to a stable open subscheme. -/
def restrictEnd : G →* End (U : Scheme) where
  toFun γ := End.of (((ρ γ).asHom).resLE U U (hU γ))
  map_one' := by
    ext1
    dsimp only
    rw [← cancel_mono U.ι]
    rw [Scheme.Hom.resLE_comp_ι]
    simp [End.one_asHom]
  map_mul' γ δ := by
    ext1
    dsimp only
    rw [← cancel_mono U.ι]
    simp only [End.mul_asHom, Category.assoc, Scheme.Hom.resLE_comp_ι,
      Scheme.Hom.resLE_comp_ι_assoc, map_mul]

theorem restrictEnd_ι (γ : G) : (restrictEnd ρ U hU γ).asHom ≫ U.ι = U.ι ≫ (ρ γ).asHom :=
  Scheme.Hom.resLE_comp_ι _ _

end Restrict

section Local

variable {X Y : Scheme.{u}} (π : X ⟶ Y) {G : Type u} [Group G] (ρ : G →* End X)

theorem preimage_stable (hρπ : ∀ g, (ρ g).asHom ≫ π = π) (V : Y.Opens) (γ : G) :
    π ⁻¹ᵁ V ≤ ((ρ γ).asHom) ⁻¹ᵁ (π ⁻¹ᵁ V) := by
  intro x hx
  change π ((ρ γ).asHom x) ∈ V
  have : π ((ρ γ).asHom x) = π x := by
    rw [← Scheme.Hom.comp_apply]
    exact congrArg (fun φ => φ x) (hρπ γ)
  rw [this]
  exact hx

variable [IsIntegral X] [IsIntegral Y] [IsNormal Y] [X.IsSeparated]
  (N : ℕ) [Stacks.Morphisms.IsFiniteLocallyFreeOfRank π N] [Finite G]
  (hρπ : ∀ g, (ρ g).asHom ≫ π = π) (hfaith : ∀ g, (ρ g).asHom = 𝟙 X → g = 1) (hcard : Nat.card G = N)

include hρπ hfaith hcard

theorem local_data (V : Y.Opens) (hV : IsAffineOpen V) [Nonempty V] :
    (∀ {W : Scheme.{u}} [IsAffine W] (f : (π ⁻¹ᵁ V : Scheme) ⟶ W),
      (∀ γ, (restrictEnd ρ (π ⁻¹ᵁ V) (preimage_stable π ρ hρπ V) γ).asHom ≫ f = f) →
        ∃ k : (V : Scheme) ⟶ W, (π ∣_ V) ≫ k = f) ∧
    (∀ x x' : (π ⁻¹ᵁ V : Scheme), (π ∣_ V) x = (π ∣_ V) x' →
      ∃ γ, (restrictEnd ρ (π ⁻¹ᵁ V) (preimage_stable π ρ hρπ V) γ).asHom x = x') := by
  have hfl := Stacks.Morphisms.IsFiniteLocallyFreeOfRank.isFiniteLocallyFree π N
  obtain ⟨hfin, hflat, -⟩ :=
    (Stacks.Morphisms.isFiniteLocallyFree_iff_isFinite_flat_locallyOfFinitePresentation π).mp hfl
  have hrank : ∀ y, π.finrank y = N :=
    (Stacks.Morphisms.isFiniteLocallyFreeOfRank_iff_forall_finrank_eq π N).mp inferInstance
  have hsurj : Surjective π := by
    rw [← Scheme.Hom.one_le_finrank_iff_surjective]
    intro y
    rw [hrank, ← hcard]
    exact Nat.card_pos
  obtain ⟨v⟩ := ‹Nonempty V›
  obtain ⟨x₀, hx₀⟩ := hsurj.surj v.1
  have hx₀' : x₀ ∈ π ⁻¹ᵁ V := by
    change π x₀ ∈ V
    rw [hx₀]; exact v.2
  haveI : Nonempty (π ⁻¹ᵁ V) := ⟨⟨x₀, hx₀'⟩⟩
  haveI : IsAffine (V : Scheme) := hV
  haveI : IsAffine (π ⁻¹ᵁ V : Scheme) := IsAffineHom.isAffine_preimage (f := π) V hV
  have hfaith' : ∀ γ, (restrictEnd ρ (π ⁻¹ᵁ V) (preimage_stable π ρ hρπ V) γ).asHom = 𝟙 _ → γ = 1 := by
    intro γ hγ
    apply hfaith
    haveI : IsDominant (π ⁻¹ᵁ V).ι :=
      Opens.isDominant_ι ((π ⁻¹ᵁ V).isOpen.dense ⟨x₀, hx₀'⟩)
    refine ext_of_isDominant (π ⁻¹ᵁ V).ι ?_
    rw [← restrictEnd_ι ρ (π ⁻¹ᵁ V) (preimage_stable π ρ hρπ V) γ, hγ]
    simp
  have hρ' : ∀ γ, (restrictEnd ρ (π ⁻¹ᵁ V) (preimage_stable π ρ hρπ V) γ).asHom ≫ (π ∣_ V) = π ∣_ V := by
    intro γ
    rw [← cancel_mono V.ι]
    simp only [Category.assoc, morphismRestrict_ι]
    rw [reassoc_of% restrictEnd_ι, hρπ]
  have hcard' : Nat.card G = (π ∣_ V).finrank v := by
    rw [Scheme.Hom.finrank_of_isPullback _ _ _ _ (isPullback_morphismRestrict π V).flip v, hrank,
      hcard]
  exact ⟨fun f hf => affine_galois_factor (π ∣_ V) G _ hρ' hfaith' v hcard' f hf,
    fun x x' hx => affine_galois_transitive (π ∣_ V) G _ hρ' hfaith' v hcard' x x' hx⟩

end Local

end KLOS.AV

end
