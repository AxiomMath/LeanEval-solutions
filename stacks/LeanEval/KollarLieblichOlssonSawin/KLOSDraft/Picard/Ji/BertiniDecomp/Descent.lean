module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.Conn.BaseChange
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.Ji.BertiniDecomp.Hart
public import StacksFrontier.AlgebraicGeometry.Curves.GenusCurve.BaseChange
public import StacksFrontier.AlgebraicGeometry.Divisors.ClosedSubschemeDimensionDrop

set_option maxSynthPendingDepth 3

/-!
# Connectedness in codimension one of an ample divisor, over a non-closed field

Descent of `KLOS.Ji.Hart.connected_of_hartshorne` along the base change to the algebraic closure.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Limits Stacks.Chow Stacks.Ample KLOS.Bertini

universe u

namespace KLOS.Ji.Desc

/-- Dimension of a closed subset is unchanged under preimage in a field extension base change. -/
theorem dim_preimage_baseChange {k K : Type u} [Field k] [Field K] [Algebra k K]
    {X' X : Scheme.{u}} (g' : X' ⟶ X) (f' : X' ⟶ Spec (.of K)) (f : X ⟶ Spec (.of k))
    (h : IsPullback g' f' f (Spec.map (CommRingCat.ofHom (algebraMap k K))))
    [LocallyOfFiniteType f] {T : Set X} (hT : IsClosed T) :
    topologicalKrullDim (g' ⁻¹' T : Set X') = topologicalKrullDim T := by
  set I := Scheme.IdealSheafData.vanishingIdeal (X := X) ⟨T, hT⟩ with hI
  set ι := I.subschemeι with hι
  have hrange : Set.range ι = T := by
    rw [hι, Scheme.IdealSheafData.range_subschemeι, hI,
      Scheme.IdealSheafData.coe_support_vanishingIdeal]
    rfl
  have hsq : IsPullback (pullback.fst ι g') (pullback.snd ι g' ≫ f') (ι ≫ f)
      (Spec.map (CommRingCat.ofHom (algebraMap k K))) :=
    (IsPullback.of_hasPullback ι g').paste_vert h
  haveI : LocallyOfFiniteType (ι ≫ f) := inferInstance
  have h1 := AlgebraicGeometry.topologicalKrullDim_baseChange k K _ _ _ hsq
  have h2 := Stacks.Divisors.topologicalKrullDim_eq_range_of_isClosedImmersion (pullback.snd ι g')
  have h3 := Stacks.Divisors.topologicalKrullDim_eq_range_of_isClosedImmersion ι
  rw [Scheme.Pullback.range_snd, hrange] at h2
  rw [hrange] at h3
  rw [← h2, h1, h3]

/-- The range of the first projection of a pullback square. -/
theorem range_eq_preimage_of_isPullback {P X Y S : Scheme.{u}} {p : P ⟶ X} {q : P ⟶ Y}
    {a : X ⟶ S} {b : Y ⟶ S} (h : IsPullback p q a b) : Set.range p = a ⁻¹' Set.range b := by
  rw [← h.isoPullback_hom_fst, ← Scheme.Pullback.range_fst]
  simp only [Scheme.Hom.comp_base, TopCat.hom_comp, ContinuousMap.coe_comp, Set.range_comp]
  rw [(show Function.Surjective h.isoPullback.hom.base from
    (inferInstance : Surjective h.isoPullback.hom).surj) |>.range_eq]
  exact Set.image_univ

variable {k : Type u} [Field k] [CharZero k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k))

/-- **Connectedness in codimension one of an ample divisor** (over any field of characteristic
`0`, geometrically irreducible): `Z(s)` has dimension `n - 1`, and removing a closed `T ⊆ Z(s)` of
dimension `< n - 2` leaves a connected set.  Base change to `k̄`, `connected_of_hartshorne`, and
descent along the surjection `X_{k̄} → X`. -/
theorem connected_codim_one [IsProper f] [IsIntegral X] (hX : GeometricallyIrreducible f)
    {L : X.Modules} [IsInvertibleModule X L] (hL : Scheme.Modules.IsAmple X L) (s : Γ(L, ⊤))
    {n : ℕ} (hn : 2 ≤ n) (hdim : topologicalKrullDim X = (n : WithBot ℕ∞))
    (hZ : topologicalKrullDim (zeroLocus L s) = ((n - 1 : ℕ) : WithBot ℕ∞)) :
    ∀ T : Set X, IsClosed T → T ⊆ zeroLocus L s →
      topologicalKrullDim T < ((n - 2 : ℕ) : WithBot ℕ∞) → IsConnected (zeroLocus L s \ T) := by
  intro T hTcl hTZ hTdim
  have : AlgebraicGeometry.SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property L :=
    ‹Stacks.Ample.IsInvertibleModule X L›
  set π := pullback.fst f (Conn.gbar (k := k))
  set f' := pullback.snd f (Conn.gbar (k := k))
  have hpb : IsPullback π f' f (Conn.gbar (k := k)) := IsPullback.of_hasPullback _ _
  have hirr : IrreducibleSpace (pullback f (Conn.gbar (k := k)) : Scheme.{u}) :=
    hX.geometrically_irreducibleSpace _ _ _ hpb
  have hdim' : topologicalKrullDim (pullback f (Conn.gbar (k := k)) : Scheme.{u}) =
      (n : WithBot ℕ∞) := by
    rw [AlgebraicGeometry.topologicalKrullDim_baseChange k (AlgebraicClosure k) π f' f hpb]
    exact hdim
  haveI : IsProper f' := inferInstance
  haveI : IsAffineHom (Conn.gbar (k := k)) := inferInstance
  haveI : IsAffineHom π := by
    show IsAffineHom (pullback.fst f (Conn.gbar (k := k)))
    exact isAffineHom_isStableUnderBaseChange.of_isPullback hpb.flip inferInstance
  haveI hinv' : AlgebraicGeometry.SheafOfModules.IsInvertible
      (pullback f (Conn.gbar (k := k)) : Scheme.{u}).sheaf.obj
      (pullback f (Conn.gbar (k := k)) : Scheme.{u}).ringCatSheaf.property
      ((Scheme.Modules.pullback π).obj L) :=
    Stacks.AlgebraicGeometry.AmpleLimit.algebraicGeometryIsInvertible_pullback π L
  haveI : Stacks.Ample.IsInvertibleModule (pullback f (Conn.gbar (k := k)) : Scheme.{u})
      ((Scheme.Modules.pullback π).obj L) := hinv'
  have hamp : Scheme.Modules.IsAmple (pullback f (Conn.gbar (k := k)) : Scheme.{u})
      ((Scheme.Modules.pullback π).obj L) := by
    have h1 : Stacks.Ample.IsAmple X L :=
      (Stacks.PowerFamilyBridge.modulesIsAmple_iff_isAmple X L).1 hL
    have h2 := Stacks.AmplePullback.isAmple_modulePullback_of_isAffineHom π L h1
    exact (Stacks.PowerFamilyBridge.modulesIsAmple_iff_isAmple _ _).2 h2
  have hZ' : zeroLocus ((Scheme.Modules.pullback π).obj L)
      (AlgebraicGeometry.pullbackGlobalSections π L s) = π ⁻¹' zeroLocus L s := by
    have hsq := Stacks.Divisors.isPullback_zeroSchemePullbackMap π L s
    have := range_eq_preimage_of_isPullback hsq
    unfold zeroLocus
    rw [zeroSchemeOfSection_eq_zeroScheme, zeroSchemeOfSection_eq_zeroScheme,
      ← Scheme.IdealSheafData.range_subschemeι, ← Scheme.IdealSheafData.range_subschemeι]
    exact this
  haveI := hirr
  haveI : LocallyOfFiniteType f := inferInstance
  have hsurj : Surjective π := by
    haveI : Surjective (Conn.gbar (k := k)) := inferInstance
    exact MorphismProperty.of_isPullback (P := @Surjective) hpb.flip inferInstance
  have hZdim' : topologicalKrullDim (zeroLocus ((Scheme.Modules.pullback π).obj L)
      (AlgebraicGeometry.pullbackGlobalSections π L s)) = ((n - 1 : ℕ) : WithBot ℕ∞) := by
    rw [hZ', dim_preimage_baseChange π f' f hpb (Jouanolou.Ratio.isClosed_zeroLocus s)]
    exact hZ
  have hconn := Hart.connected_of_hartshorne (K := AlgebraicClosure k) f' hamp
    (AlgebraicGeometry.pullbackGlobalSections π L s) hn hdim' hZdim'
  have hT' := hconn (π ⁻¹' T) (hTcl.preimage π.continuous) (by rw [hZ']; exact Set.preimage_mono hTZ)
    (by rw [dim_preimage_baseChange π f' f hpb hTcl]; exact hTdim)
  rw [hZ'] at hT'
  have himg := hT'.image π.base π.continuous.continuousOn
  rw [← Set.preimage_diff, Set.image_preimage_eq _ hsurj.surj] at himg
  exact himg

end KLOS.Ji.Desc

end
