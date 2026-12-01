module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.Step.Defs
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.Step.ImageDimVY
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.Descent
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.S16.Basic
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.Step.MobMain
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.Step.MobGeneral
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.Step.GeomBC
public import StacksFrontier.AlgebraicGeometry.IrreducibleComponentSubscheme.Basic

set_option maxSynthPendingDepth 3

/-!
# Leaves of the uniform Bertini step

Statements (all proved) from which `bertini_step_uniform` is assembled in `Step/Main.lean`.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Stacks.Chow Stacks.Ample
  Stacks.SectionsVanishingOnSubscheme KLOS.Bertini CategoryTheory.Limits

universe u

namespace KLOS.Bertini.Step

variable {k : Type u} [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k))
  (L : X.Modules) [IsInvertibleModule X L]

/-- The conclusion of [Stacks, Tag 0FD5] at degree `m` for the vanishing ideal of `closure P`. -/
def GoodDeg (P : Set X) (m : ℤ) : Prop :=
  ∃ h : GeneratesOffSupport k f
      (Scheme.IdealSheafData.vanishingIdeal ⟨closure P, isClosed_closure⟩) L m,
    ∀ (N : ℕ) (b : Module.Basis (Fin (N + 1)) k (vanishingSections k f
        (Scheme.IdealSheafData.vanishingIdeal ⟨closure P, isClosed_closure⟩) L m)),
      IsImmersion (toProjectiveSpaceOfVanishingSections k f b h)

theorem exists_goodDeg [IsProper f] (hL : IsAmple X L) (P : Set X) :
    ∃ n₀ : ℤ, ∀ n : ℤ, n₀ ≤ n → GoodDeg f L P n := by
  obtain ⟨n₀, hn₀⟩ := exists_bound_generatesOffSupport_and_isImmersion k f
    (Scheme.IdealSheafData.vanishingIdeal ⟨closure P, isClosed_closure⟩) hL
  refine ⟨n₀, fun n hn => ?_⟩
  obtain ⟨h, h2⟩ := hn₀ n hn
  exact ⟨h, fun N b => (h2 N b).1⟩

variable {f L}

/-- `Yof D` is integral when the support of `D` is irreducible. -/
theorem isIntegral_Yof (D : X.IdealSheafData) (hD : IsIrreducible (D.support : Set X)) :
    IsIntegral (Yof D) :=
  StacksTag09NX.isIntegral_subscheme_vanishingIdeal_of_isIrreducible _ hD

section Leaves

variable [IsProper f] (hL : IsAmple X L) (P : Set X) (hPf : P.Finite) (hPc : ∀ x ∈ P, IsClosed {x})
  (m : ℤ) (hm : GoodDeg f L P m) (D : X.IdealSheafData)
  (hirr : IsIrreducible (D.support : Set X))
  (hdim : (2 : WithBot ℕ∞) ≤ topologicalKrullDim (D.support : Set X)) (hP : P ⊆ D.support)

include hL hPf hPc hm hirr hdim hP

/-- **(T1)** The restriction of `V_m(P)` to `Y = D_red` has image of dimension `≥ 2`
(uses the immersion of `X ∖ P` of Stacks 0FD5). -/
theorem imageDimGE_VY [FiniteDimensional k (VS f L P m)] :
    haveI := isIntegral_Yof D hirr
    ImageDimGE 2 (VY f L D P m) := by
  obtain ⟨h, himm⟩ := hm
  exact imageDimGE_VY' f L P hPf hPc m h himm D hirr hdim

/-- **(T2)** The restricted system has no fixed component. -/
theorem isMobile_VY [FiniteDimensional k (VS f L P m)] :
    haveI := isIntegral_Yof D hirr
    IsMobile (VY f L D P m) := by
  haveI := isIntegral_Yof D hirr
  obtain ⟨h, -⟩ := hm
  exact isMobile_VY_aux P hPf hPc m h D hdim

/-- **(T3)** Some member of `V_m(P)` does not vanish identically on `D`. -/
theorem exists_not_subset_zeroLocus :
    ∃ t : VS f L P m, ¬ (D.support : Set X) ⊆ zeroLocus (tensorPowModule X L m) (sec t) := by
  obtain ⟨h, -⟩ := hm
  exact exists_not_subset_zeroLocus_aux P hPf hPc m h D hirr hdim

/-- **(T3')** A general member of `V_m(P)` does not vanish identically on `D`. -/
theorem isGeneral_not_subset_zeroLocus [FiniteDimensional k (VS f L P m)] :
    IsGeneral (k := k) (V := VS f L P m)
      (fun s => ¬ (D.support : Set X) ⊆ zeroLocus (tensorPowModule X L m) (sec s)) := by
  obtain ⟨t, ht⟩ := exists_not_subset_zeroLocus hL P hPf hPc m hm D hirr hdim hP
  exact isGeneral_not_subset_zeroLocus_aux P m D ⟨t, ht⟩

end Leaves

section Geometry

variable (K : Type u) [Field K] [Algebra k K] [IsAlgClosure k K]

/-- **(G-loc)** The zero locus of the restriction of a section to `Y` is the preimage of its zero
locus. -/
theorem locus_resY (D : X.IdealSheafData) (P : Set X) (m : ℤ) (s : VS f L P m)
    (hs : resY f L D P m s ∈ VY f L D P m) :
    locus (⟨resY f L D P m s, hs⟩ : VY f L D P m) =
      (ιY D) ⁻¹' zeroLocus (tensorPowModule X L m) (sec s) := by
  haveI : SheafOfModules.IsFiniteLocallyFreeOfRank.{u, u, u} (tensorPowModule X L m) 1 :=
    KLOS.Bertini.S16.flf_one _
  have h := Stacks.Chow.SectionZeroScheme.zeroSchemeOfSection_pullback (ιY D)
    (tensorPowModule X L m) 1 (sec s)
  unfold locus zeroLocus
  have e : sec (⟨resY f L D P m s, hs⟩ : VY f L D P m) =
      pullbackGlobalSections (ιY D) (tensorPowModule X L m) (sec s) := rfl
  rw [e, h, Scheme.IdealSheafData.support_comap]
  rfl

/-- **(G-top)** Irreducibility over `K` passes from `Y` to the corresponding subset of `X_K`. -/
theorem irreducible_baseChange_of_Y (D : X.IdealSheafData) (Z : Set X)
    (h : IsIrreducible ((baseChangeProj (gY f D) K) ⁻¹' ((ιY D) ⁻¹' Z))) :
    IsIrreducible ((baseChangeProj f K) ⁻¹' (D.support ∩ Z)) := by
  have := h.image (mapBC f K (ιY D)) (mapBC f K (ιY D)).continuous.continuousOn
  rw [image_mapBC, range_ιY] at this
  exact this

/-- **(G-GI)** A closed subscheme whose base change to `K = k̄` has irreducible underlying set is
geometrically irreducible. -/
theorem GI_of_irreducible_baseChange (J : X.IdealSheafData)
    (h : IsIrreducible ((baseChangeProj f K) ⁻¹' (J.support : Set X))) :
    Tuple.GI f J :=
  geometricallyIrreducible_of_irreducibleSpace_algClosure k (J.subschemeι ≫ f) K
    (irreducibleSpace_baseChange_of_irreducible f K J.subschemeι (by
      rw [Scheme.IdealSheafData.range_subschemeι]; exact h))

/-- **(G-GIirr)** For `D` geometrically irreducible, `Y_K` is irreducible. -/
theorem irreducibleSpace_baseChange_Yof (D : X.IdealSheafData) (hD : Tuple.GI f D) :
    IrreducibleSpace (baseChange (gY f D) K) := by
  haveI : GeometricallyIrreducible (D.subschemeι ≫ f) := hD
  haveI : IrreducibleSpace (baseChange (D.subschemeι ≫ f) K) :=
    ‹GeometricallyIrreducible (D.subschemeι ≫ f)›.geometrically_irreducibleSpace _ _ _
      (.of_hasPullback _ _)
  exact irreducibleSpace_baseChange_of_surjective K (incY D) (by rw [← Category.assoc, incY_ι])

end Geometry

end KLOS.Bertini.Step

end
