module

public import Mathlib.AlgebraicGeometry.Noetherian
public import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.AlgebraicGeometry.Pullbacks

set_option maxSynthPendingDepth 3

/-!
# A flat base change of a locally noetherian scheme over a field pulls back dense opens to dense opens

Minimal (generic) points: in a scheme every point generalizes to a point with no proper
generization; a flat morphism is generalizing, so maps such points to such points; and in a locally
noetherian scheme a point with no proper generization lies in every dense open set.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

namespace KLOS.Ji.GC

/-- Every nonempty open set of a scheme contains a point with no proper generization. -/
theorem exists_minimal_mem {Q : Scheme.{u}} {U : Set Q} (hU : IsOpen U) (hne : U.Nonempty) :
    ∃ q ∈ U, ∀ p : Q, p ⤳ q → q ⤳ p := by
  obtain ⟨q₀, hq₀⟩ := hne
  obtain ⟨η, hη⟩ := QuasiSober.sober (α := Q) isIrreducible_irreducibleComponent
    isClosed_irreducibleComponent
  have hq₀c : q₀ ∈ irreducibleComponent q₀ := (irreducibleComponent_property q₀).2.1 rfl
  have hηq : η ⤳ q₀ := by
    rw [specializes_iff_mem_closure]
    have : closure ({η} : Set Q) = irreducibleComponent q₀ := hη
    rw [this]; exact hq₀c
  refine ⟨η, hU.stableUnderGeneralization hηq hq₀, fun p hp => ?_⟩
  have h2 : irreducibleComponent q₀ ⊆ closure {p} := by
    have : closure ({η} : Set Q) = irreducibleComponent q₀ := hη
    rw [← this]
    exact closure_minimal (by simpa using (specializes_iff_mem_closure.1 hp)) isClosed_closure
  have h3 : closure {p} = irreducibleComponent q₀ :=
    (irreducibleComponent_property q₀).2.2 _ isIrreducible_singleton.closure.isPreirreducible h2
  have h4 : closure ({η} : Set Q) = closure {p} := hη.trans h3.symm
  exact specializes_iff_mem_closure.2 (h4 ▸ subset_closure rfl)

/-- In a locally noetherian scheme a point with no proper generization lies in every dense open
set. -/
theorem mem_of_minimal {F : Scheme.{u}} [IsLocallyNoetherian F] {D : Set F} (hD : IsOpen D)
    (hdense : Dense D) {x : F} (hx : ∀ p : F, p ⤳ x → x ⤳ p) : x ∈ D := by
  obtain ⟨U, hUaff, hxU⟩ : ∃ U : F.Opens, IsAffineOpen U ∧ x ∈ U := by
    obtain ⟨U, hU, hxU, -⟩ := exists_isAffineOpen_mem_and_subset (X := F) (U := ⊤)
      (x := x) trivial
    exact ⟨U, hU, hxU⟩
  haveI : IsNoetherianRing Γ(F, U) := IsLocallyNoetherian.component_noetherian ⟨U, hUaff⟩
  haveI : TopologicalSpace.NoetherianSpace ↥(U : Set F) := noetherianSpace_of_isAffineOpen U hUaff
  haveI : QuasiSober ↥(U : Set F) := inferInstanceAs (QuasiSober U.toScheme)
  let x' : ↥(U : Set F) := ⟨x, hxU⟩
  have hZ : irreducibleComponent x' ∈ irreducibleComponents ↥(U : Set F) :=
    ⟨isIrreducible_irreducibleComponent, fun t ht hle =>
      ((irreducibleComponent_property x').2.2 t ht.isPreirreducible hle).le⟩
  obtain ⟨o, ho, hone, hoZ⟩ :=
    TopologicalSpace.NoetherianSpace.exists_isOpen_nonempty_subset_irreducibleComponent _ hZ
  have hind : Topology.IsInducing ((↑) : ↥(U : Set F) → F) := Topology.IsInducing.subtypeVal
  have hZsub : irreducibleComponent x' ⊆ closure {x'} := by
    obtain ⟨g, hg⟩ := QuasiSober.sober (α := ↥(U : Set F)) isIrreducible_irreducibleComponent
      isClosed_irreducibleComponent
    have hg' : closure ({g} : Set ↥(U : Set F)) = irreducibleComponent x' := hg
    intro z hz
    have hx'g : g ⤳ x' := by
      rw [specializes_iff_mem_closure, hg']; exact (irreducibleComponent_property x').2.1 rfl
    have h1 : (g : F) ⤳ x := hind.specializes_iff.2 hx'g
    have h2 : x ⤳ (g : F) := hx _ h1
    have h3 : x' ⤳ g := hind.specializes_iff.1 h2
    rw [← hg'] at hz
    have h4 : closure ({g} : Set ↥(U : Set F)) ⊆ closure {x'} :=
      closure_minimal (by simpa using (specializes_iff_mem_closure.1 h3)) isClosed_closure
    exact h4 hz
  have hV : IsOpen (((↑) : ↥(U : Set F) → F) '' o) := U.isOpenEmbedding.isOpenMap _ ho
  obtain ⟨v, hvo, hvD⟩ := hdense.inter_open_nonempty _ hV (hone.image _)
  obtain ⟨w, hwo, rfl⟩ := hvo
  have hxw : x' ⤳ w := specializes_iff_mem_closure.2 (hZsub (hoZ hwo))
  exact hD.stableUnderGeneralization (hind.specializes_iff.2 hxw) hvD

/-- **Density of the complement of the base locus is stable under field extension.** -/
theorem dense_preimage_of_flat {F Q : Scheme.{u}} [IsLocallyNoetherian F] (fst : Q ⟶ F) [Flat fst]
    {D : Set F} (hD : IsOpen D) (hdense : Dense D) : Dense ((fun x => fst x) ⁻¹' D) := by
  rw [dense_iff_inter_open]
  intro U hU hne
  obtain ⟨q, hqU, hq⟩ := exists_minimal_mem hU hne
  have hgen := Flat.generalizingMap fst
  have hmin : ∀ p : F, p ⤳ fst q → fst q ⤳ p := by
    intro p hp
    obtain ⟨q', hq', rfl⟩ := hgen hp
    exact (hq q' hq').map fst.continuous
  exact ⟨q, hqU, mem_of_minimal hD hdense hmin⟩

end KLOS.Ji.GC
end
