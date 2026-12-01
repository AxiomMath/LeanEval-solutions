module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.Irreducible
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Link.LiftProofs.Bertini
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.Tuple.Proved.DimGe

set_option maxSynthPendingDepth 3

/-!
# One step of iterated Bertini irreducibility on an irreducible closed set (helper for `TupleIrred`)

For `W` an irreducible closed subset of dimension `≥ 2`, `L` ample and `V` a base point free
system on a proper `k`-scheme (`char k = 0`, `X` not necessarily integral or geometrically
irreducible): a general member `s ∈ V` does not contain `W` and cuts it in an irreducible set.
(`Link.Lift.isGeneral_inter_irreducible` is the same statement for `NPVar`s.)  Proof: `Y = W_red`
is integral, `V|_Y` is base point free for the ample `L|_Y`; apply `bertini_irreducible_of_ample`.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Stacks.Chow Stacks.Ample KLOS.Bertini
  KLOS.LeanEvalDefs KLOS.Link.Lift Opposite

universe u

namespace KLOS.Ji.TupleIrred

variable {k : Type u} [Field k] {X : Scheme.{u}} {f : X ⟶ Spec (.of k)}
  {L : X.Modules} [IsInvertibleModule X L]

/-- One step of Bertini irreducibility on an irreducible closed set `W` of dimension `≥ 2`. -/
theorem isGeneral_inter_irreducible [CharZero k] [IsProper f]
    (hM : Scheme.Modules.IsAmple X L) (V : KLOS.Bertini.LinSys f L) [FiniteDimensional k V]
    (hV : IsBaseFree V) (W : Set X)
    (hW : IsClosed W ∧ IsIrreducible W ∧ (2 : WithBot ℕ∞) ≤ topologicalKrullDim W) :
    IsGeneral (k := k) (V := V) (fun s => IsIrreducible (W ∩ locus s) ∧ ¬ W ⊆ locus s) := by
  obtain ⟨hWc, hWi, hWd⟩ := hW
  let I : X.IdealSheafData := Scheme.IdealSheafData.vanishingIdeal (X := X) ⟨W, hWc⟩
  let g : I.subscheme ⟶ X := I.subschemeι
  haveI : IsClosedImmersion g := inferInstance
  haveI hYint : AlgebraicGeometry.IsIntegral I.subscheme :=
    Tuple.Proved.isIntegral_subscheme_vanishingIdeal hWc hWi
  haveI : IsProper (g ≫ f) := inferInstance
  have hrange : Set.range g.base = W := by
    show Set.range I.subschemeι.base = W
    rw [Scheme.IdealSheafData.range_subschemeι]
    simp [I, Scheme.IdealSheafData.coe_support_vanishingIdeal]
  set M' : I.subscheme.Modules := (Scheme.Modules.pullback g).obj L with hM'
  haveI hinvM' : IsInvertibleModule I.subscheme M' :=
    Stacks.Chow.GenuineChern.isInvertible_pullback g _
  have hamp : Scheme.Modules.IsAmple I.subscheme M' :=
    Scheme.Modules.isAmple_pullback_of_isClosedImmersion g L hM
  let φ : Stacks.Bertini.globalSections k f L →ₗ[k]
      Stacks.Bertini.globalSections k (g ≫ f) M' :=
    { toFun := fun s => pullbackGlobalSections g L s
      map_add' := fun s t => map_add (ConcreteCategory.hom (pullbackGlobalSections g L)) s t
      map_smul' := fun _ s =>
        AlgebraicGeometry.SectionsEqualizer.pullbackGlobalSections_smul g L _ s }
  let V' : KLOS.Bertini.LinSys (g ≫ f) M' := Submodule.map φ V
  haveI : FiniteDimensional k V' := inferInstance
  have hzl : ∀ (a : Stacks.Bertini.globalSections k f L) (y : ↥I.subscheme),
      y ∈ KLOS.Bertini.zeroLocus M' (secA (φ a)) ↔ g.base y ∈ KLOS.Bertini.zeroLocus L (secA a) := by
    intro a y
    rw [Bertini.Red.mem_zeroLocus_iff_notMem, Bertini.Red.mem_zeroLocus_iff_notMem]
    have := nonvanishingLocus_pullbackGlobalSections g L (secA a)
    exact not_congr (by
      change y ∈ Stacks.Ample.nonvanishingLocus M' (pullbackGlobalSections g L (secA a)) ↔ _
      rw [this]; rfl)
  have hbpf : IsBaseFree V' := by
    intro y
    obtain ⟨s, hsV, hs⟩ := hV (g.base y)
    refine ⟨secA (φ s), ⟨s, hsV, rfl⟩, ?_⟩
    rw [hzl s y]
    exact hs
  have hdim : (2 : WithBot ℕ∞) ≤ topologicalKrullDim I.subscheme := by
    rw [Stacks.Divisors.topologicalKrullDim_eq_range_of_isClosedImmersion g, hrange]
    exact hWd
  have hgen := bertini_irreducible_of_ample (g ≫ f) hamp V' hbpf hdim
  haveI : Infinite k := Infinite.of_injective ((↑) : ℕ → k) Nat.cast_injective
  have hsurj : Function.Surjective (LinearMap.submoduleMap φ V) :=
    LinearMap.submoduleMap_surjective φ V
  have h1 := IsGeneral.comap_surj (k := k) (LinearMap.submoduleMap φ V) hsurj hgen
  obtain ⟨x, hx⟩ := hWi.1
  have h2 := Link.Lift.isGeneral_notMem_locus V hV x
  refine (h1.and h2).mono ?_
  rintro s ⟨hs, hxs⟩
  refine ⟨?_, fun hsub => hxs (hsub hx)⟩
  have heq : W ∩ locus s = g.base '' locus (LinearMap.submoduleMap φ V s) := by
    ext x
    constructor
    · rintro ⟨hxW, hx⟩
      rw [← hrange] at hxW
      obtain ⟨y, rfl⟩ := hxW
      exact ⟨y, (hzl s y).2 hx, rfl⟩
    · rintro ⟨y, hy, rfl⟩
      exact ⟨hrange ▸ ⟨y, rfl⟩, (hzl s y).1 hy⟩
  rw [heq]
  exact hs.image _ g.base.hom.continuous.continuousOn

end KLOS.Ji.TupleIrred

end
