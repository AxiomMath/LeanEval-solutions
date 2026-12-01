module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.Irreducible
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.Tuple.Fubini
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.Ji.BertiniDecomp.TupleIrredComp

set_option maxSynthPendingDepth 3

/-!
# Iterated Bertini irreducibility on an irreducible closed subset (helper for `BertiniDecomp`)
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Stacks.Chow Stacks.Ample KLOS.Bertini
  KLOS.Link.Lift Opposite

universe u

namespace KLOS.Ji.TupleIrred

variable {k : Type u} [Field k] {X : Scheme.{u}} {f : X ⟶ Spec (.of k)}
  {L : X.Modules} [IsInvertibleModule X L]

/-- **Iterated Bertini irreducibility on an irreducible closed subset** (not nec. geometrically
irreducible, not nec. normal).  `X` proper over a field `k` of characteristic `0`, `L` ample,
`V ⊆ Γ(X, L)` a finite-dimensional base point free system, `Z ⊆ X` an irreducible closed subset
with `dim Z ≥ c + 1`.  Then for a general `c`-tuple `τ ∈ V^c` the intersection
`Z ∩ Z(τ₀) ∩ ⋯ ∩ Z(τ_{c-1})` is irreducible.

Route (book 10.1.15 + 10.1.16, Jouanolou 6.3): let `Y = Z` with its reduced structure, an integral
proper `k`-scheme; `V|_Y` is mobile and (as `L` is ample and `V` is base point free, so `φ_V` is
finite) `ImageDimGE 2 (V|_Y)` when `dim Y ≥ 2` (`imageDimGE_of_ample`), so
`bertini_irreducible_of_ample` gives one step.  For tuples, induct on `c`: the set of good tuples is
the set where the `k̄`-fibre of the family `⋂ Z(τᵢ) ∩ Z → 𝔸^{Nc}` is irreducible of the expected
dimension, which contains a dense open by the spreading-out argument of
`Tuple.isGeneral_tuple_of_dense`/`GI` with `GI` replaced by "irreducible", using Fubini
(`Tuple.exists_good_cons`) for the density.  Each stage `Z ∩ Z(τ₀..τⱼ₋₁)` is irreducible of dimension
`dim Z - j` (`dim_inter_zeroLocus_ge` for `≥`, `general_inter_dim` for `≤`), hence `≥ 2` for `j < c`. -/
theorem isGeneral_irreducible_inter_tuple [CharZero k] [IsProper f]
    (hL : Scheme.Modules.IsAmple X L) (V : KLOS.Bertini.LinSys f L) [FiniteDimensional k V]
    (hV : IsBaseFree V) (Z : Set X) (hZ : IsClosed Z) (hZi : IsIrreducible Z) (c : ℕ)
    (hc : ((c + 1 : ℕ) : WithBot ℕ∞) ≤ topologicalKrullDim Z) :
    IsGeneral (k := k) (V := Fin c → V)
      (fun τ => IsIrreducible (Z ∩ ⋂ i, locus (τ i) : Set X)) := by
  classical
  haveI : Infinite k := CharZero.infinite k
  let I : X.IdealSheafData := Scheme.IdealSheafData.vanishingIdeal (X := X) ⟨Z, hZ⟩
  let g : I.subscheme ⟶ X := I.subschemeι
  haveI : IsClosedImmersion g := inferInstance
  haveI hYint : AlgebraicGeometry.IsIntegral I.subscheme :=
    Tuple.Proved.isIntegral_subscheme_vanishingIdeal hZ hZi
  haveI : IsProper (g ≫ f) := inferInstance
  have hrange : Set.range g.base = Z := by
    show Set.range I.subschemeι.base = Z
    rw [Scheme.IdealSheafData.range_subschemeι]
    simp [I, Scheme.IdealSheafData.coe_support_vanishingIdeal, hZ.closure_eq]
  set M' : I.subscheme.Modules := (Scheme.Modules.pullback g).obj L with hM'
  haveI hinvM' : IsInvertibleModule I.subscheme M' :=
    Stacks.Chow.GenuineChern.isInvertible_pullback g _
  have hamp : Scheme.Modules.IsAmple I.subscheme M' :=
    Scheme.Modules.isAmple_pullback_of_isClosedImmersion g L hL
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
  have hdim : ((c + 1 : ℕ) : WithBot ℕ∞) ≤ topologicalKrullDim I.subscheme := by
    rw [Stacks.Divisors.topologicalKrullDim_eq_range_of_isClosedImmersion g, hrange]
    exact hc
  have hgen := isGeneral_irreducible_tuple_integral (g ≫ f) hamp V' hbpf c hdim
  have hsurj : Function.Surjective (LinearMap.submoduleMap φ V) :=
    LinearMap.submoduleMap_surjective φ V
  let Φ : (Fin c → V) →ₗ[k] (Fin c → V') := LinearMap.compLeft (LinearMap.submoduleMap φ V) (Fin c)
  have hΦ : Function.Surjective Φ := fun τ =>
    ⟨fun i => Classical.choose (hsurj (τ i)), funext fun i => Classical.choose_spec (hsurj (τ i))⟩
  refine (IsGeneral.comap_surj (k := k) Φ hΦ hgen).mono ?_
  intro s hs
  have hmem : ∀ i (y : I.subscheme), y ∈ locus (LinearMap.submoduleMap φ V (s i)) ↔
      g.base y ∈ locus (s i) := fun i y => hzl (s i) y
  have heq : Z ∩ (⋂ i, locus (s i) : Set X) =
      g.base '' (⋂ i, locus (Φ s i) : Set I.subscheme) := by
    ext x
    constructor
    · rintro ⟨hxZ, hx⟩
      rw [← hrange] at hxZ
      obtain ⟨y, rfl⟩ := hxZ
      exact ⟨y, Set.mem_iInter.2 fun i => (hmem i y).2 (Set.mem_iInter.1 hx i), rfl⟩
    · rintro ⟨y, hy, rfl⟩
      exact ⟨hrange ▸ ⟨y, rfl⟩, Set.mem_iInter.2 fun i => (hmem i y).1 (Set.mem_iInter.1 hy i)⟩
  rw [heq]
  exact hs.image _ g.base.hom.continuous.continuousOn

end KLOS.Ji.TupleIrred

end
