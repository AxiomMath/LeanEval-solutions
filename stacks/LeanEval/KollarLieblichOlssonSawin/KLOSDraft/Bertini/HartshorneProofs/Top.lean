module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.HartshorneProofs.Defs
public import Mathlib.Topology.Homeomorph.Defs
public import Mathlib.Topology.KrullDimension
public import Mathlib.Topology.NoetherianSpace
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.HartshorneProofs.Top.Dim
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.HartshorneProofs.Top.ChainBack
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.HartshorneProofs.Top.ChainFwd

set_option maxSynthPendingDepth 3

/-!
# Connectedness in dimension `c` for topological spaces, and Hartshorne's chain characterisation

`TopConnDim X c` is the notion of `IsConnectedInDim` for an arbitrary topological space.
It is invariant under homeomorphism (`TopConnDim.homeomorph`) and, for Noetherian spaces,
characterised by chains of irreducible components with large pairwise intersections
([Har62, Prop. 1.1]): `topConnDim_iff_chain`.
-/

@[expose] public noncomputable section

open Order TopologicalSpace

universe u v

namespace KLOS.Bertini

/-- `X` is connected in dimension `c`: `X ∖ T` is connected for every closed `T` of dimension `< c`. -/
def TopConnDim (X : Type u) [TopologicalSpace X] (c : ℕ) : Prop :=
  ∀ T : Set X, IsClosed T → topologicalKrullDim T < (c : WithBot ℕ∞) → ConnectedSpace ((Tᶜ : Set X))

theorem isConnectedInDim_iff_topConnDim {Y : AlgebraicGeometry.Scheme.{u}} {c : ℕ} :
    IsConnectedInDim Y c ↔ TopConnDim Y c := Iff.rfl

/-- Homeomorphism invariance of `TopConnDim`. -/
theorem TopConnDim.homeomorph {X : Type u} {X' : Type v} [TopologicalSpace X] [TopologicalSpace X']
    (e : X ≃ₜ X') {c : ℕ} (h : TopConnDim X c) : TopConnDim X' c := by
  intro T' hT' hdim
  have hT : IsClosed (e ⁻¹' T') := hT'.preimage e.continuous
  have himg : e '' (e ⁻¹' T') = T' := e.surjective.image_preimage T'
  have e1 : ((e ⁻¹' T' : Set X)) ≃ₜ T' :=
    (e.image (e ⁻¹' T')).trans (Homeomorph.setCongr (e.surjective.image_preimage T'))
  have hd : topologicalKrullDim (e ⁻¹' T') = topologicalKrullDim T' :=
    e1.isHomeomorph.topologicalKrullDim_eq
  have := h _ hT (hd ▸ hdim)
  have e2 : ((e ⁻¹' T')ᶜ : Set X) ≃ₜ ((T'ᶜ : Set X')) :=
    (e.image _).trans (Homeomorph.setCongr (by
      rw [Set.image_compl_eq e.bijective, e.surjective.image_preimage]))
  haveI := this
  exact e2.connectedSpace_iff.mp this

/-- **Hartshorne's chain characterisation** ([Har62, Prop. 1.1]).  For a Noetherian space `X`,
`X` is connected in dimension `c` iff `X` is nonempty, of dimension `≥ c`, and any two irreducible
components are joined by a chain of irreducible components in which consecutive members meet in a
closed set of dimension `≥ c`.

(⇒) Given components `C₁, C₂`, let `S` be the set of components reachable from `C₁`, `U₁ = ⋃ S`,
`U₂ = ⋃ (other components)`; `T = U₁ ∩ U₂` is closed of dimension `< c` and `X ∖ T` is the disjoint
union of the closed subsets `U₁ ∖ T`, `U₂ ∖ T`, so one is empty; and `U₂ ∖ T = ∅` forces `U₂ = ∅`
as every component outside `S` is not contained in `U₁`.  Also `T = X` shows `c ≤ dim X`.
(⇐) A disconnection `X ∖ T = U ⊔ V` splits the components not contained in `T` (each `C ∖ T` is
irreducible, hence connected) into two nonempty classes; a chain between them has consecutive
members `A, B` with `dim (A ∩ B) ≥ c > dim T`, so `A ∩ B ⊄ T` and `A ∖ T`, `B ∖ T` meet — they lie
in the same class, contradiction. -/
theorem topConnDim_iff_chain {X : Type u} [TopologicalSpace X] [NoetherianSpace X] (c : ℕ) :
    TopConnDim X c ↔
      Nonempty X ∧ (c : WithBot ℕ∞) ≤ topologicalKrullDim X ∧
        ∀ C₁ ∈ irreducibleComponents X, ∀ C₂ ∈ irreducibleComponents X,
          Relation.ReflTransGen
            (fun A B : Set X => A ∈ irreducibleComponents X ∧ B ∈ irreducibleComponents X ∧
              (c : WithBot ℕ∞) ≤ topologicalKrullDim (A ∩ B : Set X)) C₁ C₂ := by
  constructor
  · intro h
    exact ⟨(nonempty_and_dim_of_connected c h).1, (nonempty_and_dim_of_connected c h).2,
      fun C₁ h₁ C₂ h₂ => chain_of_connected c h C₁ h₁ C₂ h₂⟩
  · rintro ⟨-, hdim, hch⟩ T hT hTd
    exact connectedSpace_compl_of_chain c hdim hch T hT hTd

end KLOS.Bertini

end
