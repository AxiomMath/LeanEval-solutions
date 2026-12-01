module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Degree.Prop648.NM.Facts
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Numerical.External
public import StacksFrontier.AlgebraicGeometry.AmpleDegreeCriterion.ComponentCriterion
public import StacksFrontier.AlgebraicGeometry.Variety.NumericalIntersections.ClosedImmersionTransport

set_option maxSynthPendingDepth 3

/-!
# Nakai–Moishezon (book 6.4.8): `isAmple_of_cycleDegree_pos_aux`

Noetherian induction on the dimension of closed subschemes `V` of `X`, using the two integral-case
steps of `NM.Facts` (Lazarsfeld, Positivity I, Thm 1.3.1).
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Classical

universe u

namespace KLOS.P648.NM

variable {X : Scheme.{u}} {k : Type u} [Field k] {f : X ⟶ Spec (.of k)}

section

variable [IsProper f]

/-- An integral closed subscheme `h : W ⟶ X` of dimension `d` is `integralComponentAt c` for the
image `c` of its generic point, and its intersection numbers are `cycleDegree`. -/
theorem exists_cycleDegree_eq (L : X.Modules)
    [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 L]
    {W : Scheme.{u}} (h : W ⟶ X) [IsClosedImmersion h] [IsIntegral W] (d : ℕ)
    (hd : topologicalKrullDim W = (d : WithBot ℕ∞)) :
    ∃ (c : X) (hker : topologicalKrullDim h.ker.subscheme = (d : WithBot ℕ∞)),
      height c = (d : ℕ∞) ∧
      cycleDegree k f L c = intersectionNumber k f h.ker.subschemeι d hker.le (fun _ => L) := by
  have hker0 : h.ker = Stacks.Chow.integralComponentAt (h.base (genericPoint W)) := by
    rw [Scheme.Hom.ker_eq_vanishingIdeal_closure_range]
    unfold Stacks.Chow.integralComponentAt
    congr 1
    refine TopologicalSpace.Closeds.ext ?_
    show closure (Set.range h.base) = closure {h.base (genericPoint W)}
    have : Set.range h.base = h.base '' closure {genericPoint W} := by
      rw [(genericPoint_spec W).def]; simp
    rw [this, closure_image_closure h.continuous, Set.image_singleton]
  set c := h.base (genericPoint W) with hc
  have hdimc : topologicalKrullDim (Stacks.Chow.integralComponentAt c).subscheme =
      (d : WithBot ℕ∞) := by
    rw [← topologicalKrullDim_support_eq (Stacks.Chow.integralComponentAt c),
      Stacks.Chow.coe_support_integralComponentAt]
    have hcl : closure ({c} : Set X) = Set.range h.base := by
      have hr : Set.range h.base = h.base '' closure {genericPoint W} := by
        rw [(genericPoint_spec W).def]; simp
      refine le_antisymm (closure_minimal (Set.singleton_subset_iff.2 ⟨genericPoint W, rfl⟩) h.isClosedEmbedding.isClosed_range) ?_
      rw [hr]
      refine (image_closure_subset_closure_image h.continuous).trans ?_
      rw [Set.image_singleton]
    rw [hcl]
    exact (topologicalKrullDim_range_eq h).trans hd
  have hh : height c = (d : ℕ∞) := by
    have := KLOS.topologicalKrullDim_integralComponentAt c
    rw [hdimc] at this
    exact_mod_cast this.symm
  have hdim' : topologicalKrullDim h.ker.subscheme = (d : WithBot ℕ∞) := by
    rw [hker0]; exact hdimc
  refine ⟨c, hdim', hh, ?_⟩
  have hts : (height c).toNat = d := by rw [hh]; rfl
  have hdim'' : topologicalKrullDim (Stacks.Chow.integralComponentAt c).subscheme ≤ d := hdimc.le
  rw [KLOS.cycleDegree_eq_intersectionNumber (k := k) L c d hts hdim'']
  exact (intersectionNumber_congr_ideal k f hker0.symm d _ _ _)

/-- Intersection numbers of a pullback along a closed immersion, transported to the ambient
scheme. -/
theorem intersectionNumber_pullback_ker (L : X.Modules)
    [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 L]
    {C C' : Scheme.{u}} (g : C ⟶ X) [IsClosedImmersion g] (j' : C' ⟶ C) [IsClosedImmersion j']
    [IsIntegral C'] (d : ℕ) (hd : topologicalKrullDim C' = (d : WithBot ℕ∞))
    (hker : topologicalKrullDim (j' ≫ g).ker.subscheme = (d : WithBot ℕ∞)) :
    haveI : IsProper (g ≫ f) := inferInstance
    intersectionNumber k (g ≫ f) j' d hd.le (fun _ => (Scheme.Modules.pullback g).obj L) =
      intersectionNumber k f (j' ≫ g).ker.subschemeι d hker.le (fun _ => L) := by
  have hiso : IsIso (j' ≫ g).toImage :=
    IsClosedImmersion.isIso_of_ker_eq (j' ≫ g) (j' ≫ g).imageι (j' ≫ g).toImage
      (j' ≫ g).toImage_imageι (Scheme.IdealSheafData.ker_subschemeι (j' ≫ g).ker).symm
  have himdim : topologicalKrullDim (j' ≫ g).image = (d : WithBot ℕ∞) := hker
  have hpull := intersectionNumber_pullback_eq_degreeOver_mul k (g ≫ f) f g rfl j' d hd
    (fun _ => L) himdim
  have : IsIntegral (j' ≫ g).image := Stacks.Chow.isIntegral_image (j' ≫ g)
  have : IsDominant (j' ≫ g).toImage := (isDominant_iff _).mpr
    (Function.Surjective.denseRange (j' ≫ g).toImage.homeomorph.surjective)
  rw [degreeOver_of_isIso, Nat.cast_one, one_mul] at hpull
  exact hpull


theorem compactSpace_of_proper' (f : X ⟶ Spec (.of k)) [IsProper f] : CompactSpace X := by
  have : QuasiCompact f := inferInstance
  have h := QuasiCompact.isCompact_preimage (f := f) Set.univ isOpen_univ isCompact_univ
  exact ⟨by simpa using h⟩

section Integral

variable [IsIntegral X] [IsLocallyNoetherian X]

open Stacks.SheafOfModules.Invertible (tensorPower)

/-- The integral case of the induction: `L` is ample on every integral closed subscheme `C` of `X`
of dimension `r`, granted ampleness on closed subschemes of dimension `< r`. -/
theorem integral_case (hX : NPVar X k f) (L : X.Modules)
    [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 L]
    (hpos : ∀ z : X, 1 ≤ height z → 0 < cycleDegree k f L z) (r : ℕ)
    (hind : ∀ {V : Scheme.{u}} (j : V ⟶ X) [IsClosedImmersion j],
      topologicalKrullDim V < (r : WithBot ℕ∞) → Scheme.Modules.IsAmple V ((Scheme.Modules.pullback j).obj L))
    {C : Scheme.{u}} (g : C ⟶ X) [IsClosedImmersion g] [IsIntegral C]
    (hdim : topologicalKrullDim C = (r : WithBot ℕ∞)) :
    Scheme.Modules.IsAmple C ((Scheme.Modules.pullback g).obj L) := by
  have := compactSpace_of_proper' f
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · have h0 : topologicalKrullDim C ≤ 0 := by simpa using hdim.le
    have : CompactSpace C := StacksTag09NX.compactSpace_of_isClosedImmersion g
    have : Subsingleton C := StacksTag09NX.subsingleton_of_topologicalKrullDim_le_zero _ h0
    have : IsAffine C := StacksTag09NX.isAffine_of_subsingleton _
    exact @Scheme.Modules.isAmple_of_isAffine_of_isInvertible _ _ _ ((Scheme.Modules.pullback g).obj L) inferInstance
  · obtain ⟨A, hAi, hA⟩ := KLOS.NPVar.exists_ample hX
    have hY : ∃ (A' : C.Modules) (_ : SheafOfModules.IsInvertible C.presheaf C.ringCatSheaf.2 A'),
        Scheme.Modules.IsAmple C A' :=
      ⟨(Scheme.Modules.pullback g).obj A, inferInstance,
        Stacks.PowerFamilyBridge.modulesIsAmple_of_isAmple _ _
          (Stacks.AmplePullbackCovering.isAmple_modulePullback_of_immersion_or_isEmbedding
            g A (Stacks.PowerFamilyBridge.isAmple_of_modulesIsAmple X A hA)
            (Or.inl ⟨inferInstance, inferInstance⟩))⟩
    have hind' : ∀ {V : Scheme.{u}} (j : V ⟶ C) [IsClosedImmersion j],
        topologicalKrullDim V < (r : WithBot ℕ∞) →
          Scheme.Modules.IsAmple V ((Scheme.Modules.pullback j).obj ((Scheme.Modules.pullback g).obj L)) := by
      intro V j _ hV
      have h1 := hind (j ≫ g) hV
      exact @Scheme.Modules.isAmple_of_iso V ((Scheme.Modules.pullback (j ≫ g)).obj L)
        ((Scheme.Modules.pullback j).obj ((Scheme.Modules.pullback g).obj L))
        inferInstance inferInstance
        ((Scheme.Modules.pullbackComp j g).app L).symm h1
    have hpos' : 0 < intersectionNumber k (g ≫ f) (𝟙 C) r hdim.le
        (fun _ => (Scheme.Modules.pullback g).obj L) := by
      obtain ⟨c, hker, hh, hcd⟩ := exists_cycleDegree_eq (k := k) (f := f) L g r hdim
      rw [intersectionNumber_subschemeι_ker_eq k f g r hdim hker.le (fun _ => L)]
      rw [← hcd]
      exact hpos c (by rw [hh]; exact_mod_cast hr)
    have hcurve : ∀ {C' : Scheme.{u}} (j' : C' ⟶ C) [IsClosedImmersion j'] [IsIntegral C']
        (hC : topologicalKrullDim C' = ((1 : ℕ) : WithBot ℕ∞)),
        0 < intersectionNumber k (g ≫ f) j' 1 hC.le (fun _ => (Scheme.Modules.pullback g).obj L) := by
      intro C' j' _ _ hC
      obtain ⟨c, hker, hh, hcd⟩ := exists_cycleDegree_eq (k := k) (f := f) L (j' ≫ g) 1 hC
      rw [intersectionNumber_pullback_ker (k := k) (f := f) L g j' 1 hC hker]
      rw [← hcd]
      exact hpos c (by rw [hh]; exact le_rfl)
    obtain ⟨m, hm, s, hs⟩ := exists_nonzero_section_tensorPower (g := g ≫ f) hY r hr hdim
      ((Scheme.Modules.pullback g).obj L) hind' hpos'
    refine isAmple_of_section_zeroScheme (g := g ≫ f) hY _ hcurve m hm s hs ?_
    refine hind' _ ?_
    haveI hTP : SheafOfModules.IsInvertible C.sheaf.obj C.ringCatSheaf.property
        (tensorPower C.presheaf C.ringCatSheaf.2 ((Scheme.Modules.pullback g).obj L) (m : ℤ)) :=
      Stacks.SheafOfModules.Invertible.tensorPower_isInvertible C.presheaf C.ringCatSheaf.2 _ _
    have hcart : Stacks.Divisors.IsEffectiveCartierDivisor (Stacks.Chow.zeroSchemeOfSection C
        (tensorPower C.presheaf C.ringCatSheaf.2 ((Scheme.Modules.pullback g).obj L) (m : ℤ)) s) :=
      by
        have h0 := @AlgebraicGeometry.isEffectiveCartierDivisor_zeroScheme_of_ne_zero C _
          (tensorPower C.presheaf C.ringCatSheaf.2 ((Scheme.Modules.pullback g).obj L) (m : ℤ)) hTP s hs
        have e := @Stacks.Chow.zeroSchemeOfSection_eq_zeroScheme C
          (tensorPower C.presheaf C.ringCatSheaf.2 ((Scheme.Modules.pullback g).obj L) (m : ℤ)) hTP s
        rw [e]
        exact h0
    by_cases hne : Nonempty (Stacks.Chow.zeroSchemeOfSection C
        (tensorPower C.presheaf C.ringCatSheaf.2 ((Scheme.Modules.pullback g).obj L) (m : ℤ)) s).subscheme
    · obtain ⟨n', rfl⟩ : ∃ n', r = n' + 1 := ⟨r - 1, by omega⟩
      rw [topologicalKrullDim_subscheme_of_isEffectiveCartierDivisor k (g ≫ f) _ hcart hdim]
      exact_mod_cast Nat.lt_succ_self _
    · rw [(topologicalKrullDim_eq_bot_iff_isEmpty _).mpr (not_nonempty_iff.mp hne)]
      exact WithBot.bot_lt_coe _

open Stacks.AlgebraicGeometry.ComponentDegrees in
/-- Noetherian induction on the dimension: `L` is ample on all closed subschemes of `X` of
dimension `< n`. -/
theorem amp_all (hX : NPVar X k f) (L : X.Modules)
    [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 L]
    (hpos : ∀ z : X, 1 ≤ height z → 0 < cycleDegree k f L z) :
    ∀ n : ℕ, ∀ {V : Scheme.{u}} (j : V ⟶ X) [IsClosedImmersion j],
      topologicalKrullDim V < (n : WithBot ℕ∞) →
        Scheme.Modules.IsAmple V ((Scheme.Modules.pullback j).obj L) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n IH =>
  intro V j _ hV
  haveI : IsProper (j ≫ f) := inferInstance
  haveI : IsNoetherian V := isNoetherian_of_isProper_over_field k (j ≫ f)
  haveI : CompactSpace V := compactSpace_of_proper' (j ≫ f)
  haveI : Finite (genericPoints (V : Type u)) :=
    (genericPoints.finite TopologicalSpace.NoetherianSpace.finite_irreducibleComponents).to_subtype
  refine isAmple_of_forall_isAmple_pullback_of_iUnion_range_eq_univ k (j ≫ f)
    (genericComponentι V) _ (iUnion_range_genericComponentι V) (fun ξ => ?_)
  haveI : IsIntegral (genericComponent V ξ) := isIntegral_genericComponent V ξ
  have hCV : topologicalKrullDim (genericComponent V ξ) < (n : WithBot ℕ∞) :=
    lt_of_le_of_lt (StacksTag09NX.topologicalKrullDim_le_of_isClosedImmersion (genericComponentι V ξ)) hV
  have hne : topologicalKrullDim (genericComponent V ξ) ≠ ⊥ := by
    rw [Ne, topologicalKrullDim_eq_bot_iff_isEmpty]
    exact not_isEmpty_of_nonempty _
  obtain ⟨e, he⟩ := WithBot.ne_bot_iff_exists.mp hne
  have hetop : e ≠ ⊤ := by
    rintro rfl
    rw [← he] at hCV
    exact absurd hCV (by simp)
  obtain ⟨r, rfl⟩ := ENat.ne_top_iff_exists.mp hetop
  have hdimr : topologicalKrullDim (genericComponent V ξ) = ((r : ℕ) : WithBot ℕ∞) := by
    rw [← he]; rfl
  have hrn : r < n := by
    rw [hdimr] at hCV
    exact_mod_cast hCV
  have hint := integral_case hX L hpos r (fun {V' : Scheme.{u}} (j' : V' ⟶ X) [IsClosedImmersion j'] h' => IH r hrn j' h')
    (genericComponentι V ξ ≫ j) hdimr
  exact @Scheme.Modules.isAmple_of_iso (genericComponent V ξ)
    ((Scheme.Modules.pullback (genericComponentι V ξ ≫ j)).obj L)
    ((Scheme.Modules.pullback (genericComponentι V ξ)).obj ((Scheme.Modules.pullback j).obj L))
    inferInstance inferInstance ((Scheme.Modules.pullbackComp (genericComponentι V ξ) j).app L).symm hint

/-- **Nakai–Moishezon** on a projective variety. -/
theorem isAmple_of_cycleDegree_pos_aux (hX : NPVar X k f) (L : X.Modules)
    [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 L]
    (hpos : ∀ z : X, 1 ≤ height z → 0 < cycleDegree k f L z) : Scheme.Modules.IsAmple X L := by
  obtain ⟨d, hd⟩ := hX.exists_dim
  have h := amp_all hX L hpos (d + 1) (𝟙 X) (by rw [hd]; exact_mod_cast Nat.lt_succ_self d)
  exact @Scheme.Modules.isAmple_of_iso X ((Scheme.Modules.pullback (𝟙 X)).obj L) L
    inferInstance inferInstance ((Scheme.Modules.pullbackId X).app L) h

end Integral

end

end KLOS.P648.NM

end
