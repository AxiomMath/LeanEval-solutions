module

public import StacksFrontier.AlgebraicGeometry.F6Rank89.ExtendRationalMap

set_option maxSynthPendingDepth 3

/-!
# Weil extension, step (i): rational maps from regular schemes to proper schemes are defined in
codimension one

This generalises `Scheme.PartialMap.exists_extension_codimension_two` (regular surfaces) to
arbitrary regular Noetherian schemes: a partial map over `S` into a scheme proper over `S` extends
to a partial map whose complement contains only points whose local ring has Krull dimension `≥ 2`.
-/

@[expose] public section

open CategoryTheory TopologicalSpace

universe u

namespace KLOS.AV

open AlgebraicGeometry AlgebraicGeometry.Scheme

/-- A point outside a dense open of a Noetherian scheme has positive coheight. -/
theorem coheight_ne_zero_of_notMem_dense {X : Scheme.{u}} [IsNoetherian X] {U : X.Opens}
    (hU : Dense (U : Set X)) {x : X} (hxU : x ∉ U) : Order.coheight x ≠ 0 := by
  intro hx0
  have hxGen : x ∈ genericPoints X :=
    Stacks.Chow.mem_genericPoints_of_isMax (Order.coheight_eq_zero.mp hx0)
  obtain ⟨V, hVopen, hVne, hVsub⟩ :=
    TopologicalSpace.NoetherianSpace.exists_isOpen_nonempty_subset_irreducibleComponent
      (closure ({x} : Set X)) hxGen
  obtain ⟨y, hyV, hyU⟩ := (dense_iff_inter_open.mp hU) V hVopen hVne
  exact hxU ((isGenericPoint_closure (x := x)).mem_open_set_iff U.2 |>.2
    ⟨y, hVsub hyV, hyU⟩)

/-- On a regular Noetherian scheme, a partial map over `S` into a scheme proper over `S` extends to
a domain whose complement contains only points whose local ring has Krull dimension at least two. -/
theorem exists_extension_codim_two {S X Y : Scheme.{u}} [X.Over S] [Y.Over S]
    [IsNoetherian X] [IsProper (Y ↘ S)] (hregular : IsRegular X)
    (f : X.PartialMap Y) [f.IsOver S] :
    ∃ g : X.PartialMap Y, ∃ hfg : f.domain ≤ g.domain,
      g.hom ≫ (Y ↘ S) = g.domain.ι ≫ (X ↘ S) ∧ X.homOfLE hfg ≫ g.hom = f.hom ∧
      ∀ x : X, x ∉ (g.domain : Set X) → 2 ≤ ringKrullDim (X.presheaf.stalk x) := by
  classical
  have hregularAt : ∀ x : X, IsRegularLocalRing (X.presheaf.stalk x) :=
    (((isRegular_tfae X).out 1 2 rfl rfl).mp hregular).2
  have hfbase : f.hom ≫ (Y ↘ S) = f.domain.ι ≫ (X ↘ S) := PartialMap.isOver_iff.mp ‹f.IsOver S›
  have hCclosed : IsClosed ((f.domain : Set X)ᶜ) := f.domain.2.isClosed_compl
  obtain ⟨T, hTfin, hTclosed, hTirr, hTC⟩ :=
    TopologicalSpace.NoetherianSpace.exists_finite_set_isClosed_irreducible hCclosed
  let : Finite {D : Set X // D ∈ T} := hTfin.to_subtype
  let η : {D : Set X // D ∈ T} → X := fun D => (hTirr D.1 D.2).genericPoint
  have hFfinite : {x : X | x ∈ Set.range η ∧ ringKrullDim (X.presheaf.stalk x) = 1}.Finite :=
    (Set.finite_range η).subset fun _ hx => hx.1
  obtain ⟨f₁, hff₁, hf₁base, hfrestrict, hFdomain⟩ :=
    PartialMap.exists_extension_of_finset_ringKrullDim_eq_one f hfbase hregularAt
      hFfinite.toFinset fun _ hx => (hFfinite.mem_toFinset.mp hx).2
  refine ⟨f₁, hff₁, hf₁base, hfrestrict, fun x hxC₁ => ?_⟩
  have hxC : x ∈ (f.domain : Set X)ᶜ := fun hxU => hxC₁ (hff₁ hxU)
  rw [hTC] at hxC
  obtain ⟨D, hDT, hxD⟩ := Set.mem_sUnion.mp hxC
  have hyD : IsGenericPoint (η ⟨D, hDT⟩) D :=
    (hTirr D hDT).isGenericPoint_genericPoint (hTclosed D hDT)
  have hyU : η ⟨D, hDT⟩ ∉ (f.domain : Set X) := by
    rw [← Set.mem_compl_iff, hTC]
    exact Set.mem_sUnion.mpr ⟨D, hDT, hyD.mem⟩
  have hxy : x ≤ η ⟨D, hDT⟩ := Scheme.le_iff_specializes.mpr (hyD.specializes hxD)
  have hco : 1 ≤ Order.coheight (η ⟨D, hDT⟩) := by
    have := coheight_ne_zero_of_notMem_dense f.dense_domain hyU
    exact ENat.one_le_iff_ne_zero.mpr this
  rw [ringKrullDim_stalk_eq_coheight]
  have h2 : (2 : ℕ∞) ≤ Order.coheight x := by
    by_cases h1 : Order.coheight (η ⟨D, hDT⟩) = 1
    · have hyF : η ⟨D, hDT⟩ ∈ hFfinite.toFinset := hFfinite.mem_toFinset.mpr
        ⟨⟨⟨D, hDT⟩, rfl⟩, by rw [ringKrullDim_stalk_eq_coheight, h1]; rfl⟩
      have hne : x ≠ η ⟨D, hDT⟩ := fun heq => hxC₁ (heq ▸ hFdomain _ hyF)
      have hyx : ¬ η ⟨D, hDT⟩ ≤ x := fun hyx => hne (inseparable_iff_specializes_and.mpr
        ⟨Scheme.le_iff_specializes.mp hxy, Scheme.le_iff_specializes.mp hyx⟩).eq.symm
      calc (2 : ℕ∞) = Order.coheight (η ⟨D, hDT⟩) + 1 := by rw [h1]; norm_num
        _ ≤ Order.coheight x := Order.coheight_add_one_le (lt_of_le_not_ge hxy hyx)
    · have : (2 : ℕ∞) ≤ Order.coheight (η ⟨D, hDT⟩) := by
        rcases eq_or_lt_of_le hco with h | h
        · exact absurd h.symm h1
        · exact Order.add_one_le_of_lt h
      exact this.trans (Order.coheight_anti hxy)
  exact (WithBot.coe_le_coe.mpr h2 : ((2 : ℕ∞) : WithBot ℕ∞) ≤ _)

end KLOS.AV

end
