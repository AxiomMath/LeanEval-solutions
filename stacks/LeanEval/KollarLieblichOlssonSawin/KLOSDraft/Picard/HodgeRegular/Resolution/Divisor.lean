module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.HodgeRegular.Resolution.Intersect
public import StacksFrontier.AlgebraicGeometry.Variety.NumericalIntersections.DivisorIntersectionProper
public import StacksFrontier.AlgebraicGeometry.Variety.NumericalIntersections.ComponentsVanishing
public import StacksFrontier.AlgebraicGeometry.Variety.NumericalIntersections.Pullback
public import StacksFrontier.AlgebraicGeometry.Divisors.DivisorPicardClass

set_option maxSynthPendingDepth 3

/-!
# Node H1, step R3: an effective Cartier divisor contracted to closed points is orthogonal to
pull-backs
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Classical
  KLOS.LeanEvalDefs

universe u

namespace KLOS.HodgeRes

variable {k : Type u} [Field k]

/-- The scheme-theoretic image of a morphism with range inside a finite set of closed points has
dimension `0`. -/
theorem topologicalKrullDim_image_lt_one {Z X : Scheme.{u}} (g : Z ⟶ X) [QuasiCompact g]
    (T : Set X) (hT : T.Finite) (hTcl : ∀ t ∈ T, IsClosed ({t} : Set X))
    (h : Set.range g ⊆ T) : topologicalKrullDim g.image < 1 := by
  have hclosed : IsClosed T := by
    have := hT.isClosed_biUnion hTcl
    rwa [Set.biUnion_of_singleton] at this
  have hsub : Set.range g.imageι ⊆ T := by
    rw [range_imageι_eq_closure_range]
    exact closure_minimal h hclosed
  have hemb : Topology.IsEmbedding g.imageι := g.imageι.isEmbedding
  haveI : Finite T := hT.to_subtype
  haveI : T1Space T := ⟨fun t => by
    have := (hTcl t.1 t.2).preimage (continuous_subtype_val (p := (· ∈ T)))
    convert this using 1
    ext y
    exact ⟨fun h => congrArg Subtype.val h, fun h => Subtype.ext h⟩⟩
  have hind : Topology.IsInducing (Set.codRestrict g.imageι T (fun x => hsub ⟨x, rfl⟩)) :=
    (hemb.codRestrict T (fun x => hsub ⟨x, rfl⟩)).isInducing
  have hle := hind.topologicalKrullDim_le
  haveI hdisc : DiscreteTopology T := Finite.instDiscreteTopology
  have h0 : topologicalKrullDim T ≤ 0 := topologicalKrullDim_zero_of_discreteTopology T
  exact lt_of_le_of_lt (hle.trans h0) zero_lt_one

/-- Numerical vanishing on an effective Cartier divisor contracted to closed points. -/
theorem intersectionNumber_divisor_pullback_eq_zero {Y X : Scheme.{u}} (fX : X ⟶ Spec (.of k))
    [IsProper fX] (p : Y ⟶ X) [IsProper p] {Z : Scheme.{u}} (i : Z ⟶ Y) [IsClosedImmersion i]
    (hdD : topologicalKrullDim Z ≤ ((1 : ℕ) : WithBot ℕ∞))
    (T : Set X) (hT : T.Finite) (hTcl : ∀ t ∈ T, IsClosed ({t} : Set X))
    (hD : Set.range (i ≫ p) ⊆ T) (L : X.Modules)
    [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 L] :
    intersectionNumber k (p ≫ fX) i 1 hdD
      (fun _ => (Scheme.Modules.pullback p).obj L) = 0 := by
  rw [intersectionNumber_eq_sum_dimComponents]
  refine finsum_eq_zero_of_forall_eq_zero fun W => ?_
  haveI : IsIntegral W.1.subscheme := W.2.1
  have hz := intersectionNumber_pullback_eq_zero k (p ≫ fX) fX p rfl W.1.subschemeι 1
    W.topologicalKrullDim_le (fun _ => L) ?_
  · rw [hz, mul_zero]
  · refine topologicalKrullDim_image_lt_one _ T hT hTcl ?_
    rintro _ ⟨z, rfl⟩
    have h1 : W.1.subschemeι z ∈ (W.1.support : Set Y) := by
      have e := Scheme.IdealSheafData.range_subschemeι W.1
      exact e ▸ ⟨z, rfl⟩
    have h2 := W.2.2.1 h1
    have e2 := Stacks.Chow.supp_pushforwardStructureSheaf i
    have h3 : W.1.subschemeι z ∈ Set.range i := by rw [← e2]; exact h2
    obtain ⟨d, hd⟩ := h3
    exact hD ⟨d, by simp [← hd]⟩

theorem intersect2_invertibleSheaf_pullback_eq_zero {Y X : Scheme.{u}} (fX : X ⟶ Spec (.of k))
    [IsProper fX] (p : Y ⟶ X) [IsProper p] (hd : topologicalKrullDim Y ≤ 2)
    (D : Y.IdealSheafData) [Stacks.Divisors.IsEffectiveCartierDivisor D]
    [SheafOfModules.IsInvertible Y.presheaf Y.ringCatSheaf.2 (Stacks.Divisors.invertibleSheaf D)]
    (T : Set X) (hT : T.Finite) (hTcl : ∀ t ∈ T, IsClosed ({t} : Set X))
    (hD : Set.range (D.subschemeι ≫ p) ⊆ T) (L : X.Modules)
    [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 L] :
    intersect2 (p ≫ fX) hd (Stacks.Divisors.invertibleSheaf D) ((Scheme.Modules.pullback p).obj L)
      = 0 := by
  unfold intersect2
  have this : ∀ j : Fin (1 + 1), SheafOfModules.IsInvertible Y.presheaf Y.ringCatSheaf.2
      (![Stacks.Divisors.invertibleSheaf D, (Scheme.Modules.pullback p).obj L] j) :=
    fun j => by
      fin_cases j
      · show SheafOfModules.IsInvertible _ _ (Stacks.Divisors.invertibleSheaf D)
        infer_instance
      · exact Stacks.ProjectiveBundleQuotients.isInvertible_pullback_obj p L
  rw [@intersectionNumber_eq_of_isEffectiveCartierDivisor' k _ Y Y (p ≫ fX) _ (𝟙 Y) _ 1 hd
    ![Stacks.Divisors.invertibleSheaf D, (Scheme.Modules.pullback p).obj L] this D _ ?_]
  · have := intersectionNumber_divisor_pullback_eq_zero (k := k) fX p (D.subschemeι ≫ 𝟙 Y)
      (topologicalKrullDim_subscheme_le_of_isEffectiveCartierDivisor_of_isProper k (p ≫ fX)
        (𝟙 Y) 1 hd D) T hT hTcl (by simpa using hD) L
    refine Eq.trans ?_ this
    congr 1
    funext t
    fin_cases t
    rfl
  · exact ((Stacks.ProjectiveBundleQuotients.pullbackIso (𝟙 Y)).app _ ≪≫
      (RingedSpaceModuleAdjunction.modulePullbackId Y.toRingedSpace).app _)

end KLOS.HodgeRes

end
