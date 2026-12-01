module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.DetectProofs.Dense.PencilSurfaceSmoothReg
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Gen.ZeroComponents
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Numerical.Divisors.Dim

set_option maxSynthPendingDepth 3
set_option linter.overlappingInstances false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# Leaf B2(4): from pointwise smoothness of a member to the global statements

Let `S` be a normal projective surface over `K`, `s ≠ 0` a section of an invertible sheaf `L`, and
`Y = Z(s)` the zero scheme, a Cartier divisor, with `Y ⟶ Spec K`.

* `smoothRelDim_one_of_smAt`: if `Y ⟶ Spec K` is smooth at every point, it is smooth of relative
  dimension `1` (every irreducible component of the Cartier divisor `Y` in the surface `S` has
  dimension `1`, and for a smooth morphism the relative dimension at `z` is the local dimension of
  the fibre at `z`).
* `integral_of_smAt`: if moreover `Z(s)` is irreducible, `Y` is integral (smooth over a field gives
  reduced; irreducible space since `Y ⟶ S` is a closed embedding with image `Z(s)`).
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite

universe u

namespace KLOS.Lsim.Dense

variable {S : Scheme.{u}} [IsIntegral S] [IsLocallyNoetherian S] {K : Type u} [Field K]
  {gS : S ⟶ Spec (.of K)} (L : S.Modules)
  [SheafOfModules.IsInvertible S.presheaf S.ringCatSheaf.2 L]

/-- Every irreducible component of the zero scheme of `s ≠ 0` on a surface has dimension `1`. -/
theorem zeroScheme_component_dim (hS : NPVar S K gS) (hd : topologicalKrullDim S = 2)
    (s : Γ(L, ⊤)) (hs : s ≠ 0)
    (C0 : Set (Stacks.Chow.zeroSchemeOfSection S L s).subscheme)
    (hC0 : C0 ∈ irreducibleComponents (Stacks.Chow.zeroSchemeOfSection S L s).subscheme) :
    topologicalKrullDim C0 = 1 := by
  haveI := hS.irreducible
  haveI := hS.isProper
  have key : ∀ I : S.IdealSheafData, I = Stacks.Divisors.zeroScheme S L s →
      ∀ C : Set I.subscheme, C ∈ irreducibleComponents I.subscheme → topologicalKrullDim C = 1 := by
    intro I hI C hC
    subst hI
    have hcl : IsClosed C := isClosed_of_mem_irreducibleComponents C hC
    have hirr : IsIrreducible C := hC.1
    set ξ := hirr.genericPoint
    have hξ : IsGenericPoint ξ C := by
      simpa [hcl.closure_eq] using hirr.isGenericPoint_genericPoint_closure
    have hcoh : Order.coheight ((Stacks.Divisors.zeroScheme S L s).subschemeι.base ξ) = 1 :=
      KLOS.Gen.coheight_component L s hs ξ ⟨⟨C, hC⟩, hξ⟩
    have hsum := KLOS.height_add_coheight_eq (f := gS) ((Stacks.Divisors.zeroScheme S L s).subschemeι.base ξ)
    rw [hd, hcoh] at hsum
    have hh : Order.height ((Stacks.Divisors.zeroScheme S L s).subschemeι.base ξ) = 1 := by
      generalize Order.height ((Stacks.Divisors.zeroScheme S L s).subschemeι.base ξ) = h at hsum
      induction h using ENat.recTopCoe with
      | top =>
        exfalso
        have h0 : (2 : WithBot ℕ∞) = (((⊤ : ℕ∞) + 1 : ℕ∞) : WithBot ℕ∞) := by
          rw [WithBot.coe_add]; exact hsum
        have h1 : ((2 : ℕ∞) : WithBot ℕ∞) = (((⊤ : ℕ∞) + 1 : ℕ∞) : WithBot ℕ∞) := h0
        have h2 := WithBot.coe_injective h1
        simp at h2
      | coe n =>
        have : (2 : WithBot ℕ∞) = ((n + 1 : ℕ) : WithBot ℕ∞) := by
          rw [hsum]; norm_cast
        have h3 : (2 : ℕ) = n + 1 := by exact_mod_cast this
        have : n = 1 := by omega
        subst this; rfl
    have h1 := topologicalKrullDim_closure_singleton_eq_height ((Stacks.Divisors.zeroScheme S L s).subschemeι.base ξ)
    rw [hh] at h1
    have himg : (Stacks.Divisors.zeroScheme S L s).subschemeι '' C =
        closure {(Stacks.Divisors.zeroScheme S L s).subschemeι.base ξ} := by
      calc _ = (Stacks.Divisors.zeroScheme S L s).subschemeι '' closure {ξ} := by rw [hξ.def]
        _ = closure ((Stacks.Divisors.zeroScheme S L s).subschemeι '' {ξ}) :=
          ((Stacks.Divisors.zeroScheme S L s).subschemeι.isClosedEmbedding.isClosedMap.closure_image_eq_of_continuous
            (Stacks.Divisors.zeroScheme S L s).subschemeι.continuous {ξ}).symm
        _ = _ := by rw [Set.image_singleton]
    let e : C ≃ₜ closure {(Stacks.Divisors.zeroScheme S L s).subschemeι.base ξ} :=
      ((Stacks.Divisors.zeroScheme S L s).subschemeι.isClosedEmbedding.isEmbedding.homeomorphImage C).trans
        (Homeomorph.setCongr himg)
    rw [IsHomeomorph.topologicalKrullDim_eq _ e.isHomeomorph, h1]; rfl
  exact key _ (Stacks.Chow.zeroSchemeOfSection_eq_zeroScheme S L s) C0 hC0

theorem smoothRelDim_one_of_smAt (hS : NPVar S K gS) (hd : topologicalKrullDim S = 2)
    (s : Γ(L, ⊤)) (hs : s ≠ 0)
    (h : ∀ z : (Stacks.Chow.zeroSchemeOfSection S L s).subscheme,
      InfinitesimalLifting.SmoothAt ((Stacks.Chow.zeroSchemeOfSection S L s).subschemeι ≫ gS) z) :
    SmoothOfRelativeDimension 1 ((Stacks.Chow.zeroSchemeOfSection S L s).subschemeι ≫ gS) := by
  haveI := hS.isProper
  haveI : LocallyOfFiniteType ((Stacks.Chow.zeroSchemeOfSection S L s).subschemeι ≫ gS) := inferInstance
  haveI : Smooth ((Stacks.Chow.zeroSchemeOfSection S L s).subschemeι ≫ gS) :=
    (InfinitesimalLifting.smooth_iff_forall_smoothAt _).2 h
  refine Stacks.Smooth.smoothOfRelativeDimension_of_fiberDimensionAt_eq _ 1 fun z => ?_
  rw [topologicalKrullDimAt_fiber_eq]
  obtain ⟨C, hC, -, hCd⟩ := exists_mem_irreducibleComponents_topologicalKrullDim_eq_topologicalKrullDimAt K
    (Stacks.Chow.zeroSchemeOfSection S L s).subscheme
    ((Stacks.Chow.zeroSchemeOfSection S L s).subschemeι ≫ gS) z
  rw [← hCd, zeroScheme_component_dim L hS hd s hs C hC]
  rfl

/-- A pointwise smooth zero scheme with irreducible support is integral and locally Noetherian. -/
theorem integral_of_smAt (hS : NPVar S K gS) (s : Γ(L, ⊤))
    (h : ∀ z : (Stacks.Chow.zeroSchemeOfSection S L s).subscheme,
      InfinitesimalLifting.SmoothAt ((Stacks.Chow.zeroSchemeOfSection S L s).subschemeι ≫ gS) z)
    (hirr : IsIrreducible (zeroSetOf L s)) :
    IsIntegral (Stacks.Chow.zeroSchemeOfSection S L s).subscheme ∧
      IsLocallyNoetherian (Stacks.Chow.zeroSchemeOfSection S L s).subscheme := by
  haveI := hS.isProper
  haveI := hS.charZero
  haveI : IsLocallyNoetherian (Stacks.Chow.zeroSchemeOfSection S L s).subscheme :=
    LocallyOfFiniteType.isLocallyNoetherian (Stacks.Chow.zeroSchemeOfSection S L s).subschemeι
  haveI : LocallyOfFiniteType ((Stacks.Chow.zeroSchemeOfSection S L s).subschemeι ≫ gS) := inferInstance
  have hreg := AlgebraicGeometry.smoothAt_locus_eq_regular_locus K
    ((Stacks.Chow.zeroSchemeOfSection S L s).subschemeι ≫ gS)
  haveI : IsReduced (Stacks.Chow.zeroSchemeOfSection S L s).subscheme := by
    have hdom : ∀ y : (Stacks.Chow.zeroSchemeOfSection S L s).subscheme,
        IsDomain ((Stacks.Chow.zeroSchemeOfSection S L s).subscheme.presheaf.stalk y) := fun y =>
      have : IsRegularLocalRing ((Stacks.Chow.zeroSchemeOfSection S L s).subscheme.presheaf.stalk y) :=
        (Set.ext_iff.1 hreg y).1 (h y)
      IsRegularLocalRing.isDomain _
    haveI : ∀ y : (Stacks.Chow.zeroSchemeOfSection S L s).subscheme,
        _root_.IsReduced ((Stacks.Chow.zeroSchemeOfSection S L s).subscheme.presheaf.stalk y) :=
      fun y => by
        haveI := hdom y
        exact isReduced_of_noZeroDivisors
    exact isReduced_of_isReduced_stalk _
  haveI : IrreducibleSpace (Stacks.Chow.zeroSchemeOfSection S L s).subscheme := by
    have hrange : Set.range (Stacks.Chow.zeroSchemeOfSection S L s).subschemeι = zeroSetOf L s := by
      have key : ∀ I : S.IdealSheafData, I = Stacks.Divisors.zeroScheme S L s →
          Set.range I.subschemeι = zeroSetOf L s := by
        intro I hI
        subst hI
        exact KLOS.Gen.range_zeroScheme L s
      exact key _ (Stacks.Chow.zeroSchemeOfSection_eq_zeroScheme S L s)
    haveI : IrreducibleSpace (Set.range (Stacks.Chow.zeroSchemeOfSection S L s).subschemeι) := by
      rw [hrange]; exact Subtype.irreducibleSpace hirr
    exact Function.Surjective.irreducibleSpace
      ((Stacks.Chow.zeroSchemeOfSection S L s).subschemeι.isClosedEmbedding.isEmbedding.toHomeomorph).symm.continuous
      ((Stacks.Chow.zeroSchemeOfSection S L s).subschemeι.isClosedEmbedding.isEmbedding.toHomeomorph).symm.surjective
  exact ⟨isIntegral_of_irreducibleSpace_of_isReduced _, inferInstance⟩

end KLOS.Lsim.Dense

end
