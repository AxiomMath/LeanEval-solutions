module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.DetectProofs.Dense.PencilDefs
public import StacksFrontier.AlgebraicGeometry.Chow.ZeroCyclesCotangentCut
public import StacksFrontier.AlgebraicGeometry.Chow.FibreCycles.CoefficientColength
public import StacksFrontier.AlgebraicGeometry.Chow.RationalEquivalence.IntersectionInvertibleSheaf
public import StacksFrontier.RingTheory.RegularLocalRing.Criteria
public import StacksFrontier.AlgebraicGeometry.Variety.Defs.Dimension.Formula
public import StacksFrontier.AlgebraicGeometry.Variety.Defs.Dimension.Components

set_option maxSynthPendingDepth 3
set_option linter.overlappingInstances false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# Regularity along a complete intersection: algebra and stalks of `ciIdeal`
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite IsLocalRing

universe u

namespace KLOS.Lsim.Dense

/-- If `φ : A ↠ B` is a surjection of Noetherian local rings with `B` regular, `ker φ` generated
by `c` elements, and `dim A = c + dim B`, then `A` is regular. -/
theorem isRegularLocalRing_of_surjective (A B : Type*) [CommRing A] [CommRing B] [IsLocalRing A]
    [IsNoetherianRing A] [IsRegularLocalRing B] (φ : A →+* B) (hφ : Function.Surjective φ)
    (c : ℕ) (hker : Submodule.spanFinrank (RingHom.ker φ) ≤ c)
    (hdim : ringKrullDim A = c + ringKrullDim B) : IsRegularLocalRing A := by
  haveI : IsNoetherian A A := inferInstance
  apply IsRegularLocalRing.of_spanFinrank_maximalIdeal_le
  have h1 := key_generator_bound A B φ hφ
  have h2 : ((Submodule.spanFinrank (maximalIdeal B) : ℕ) : WithBot ℕ∞) = ringKrullDim B :=
    IsRegularLocalRing.spanFinrank_maximalIdeal
  calc ((Submodule.spanFinrank (maximalIdeal A) : ℕ) : WithBot ℕ∞)
      ≤ ((Submodule.spanFinrank (RingHom.ker φ) + Submodule.spanFinrank (maximalIdeal B) : ℕ) :
          WithBot ℕ∞) := by exact_mod_cast h1
    _ ≤ ((c + Submodule.spanFinrank (maximalIdeal B) : ℕ) : WithBot ℕ∞) := by
        exact_mod_cast Nat.add_le_add_right hker _
    _ = c + ringKrullDim B := by rw [Nat.cast_add, h2]
    _ = ringKrullDim A := hdim.symm

theorem stalk_zeroScheme_principal {Y : Scheme.{u}} (L : Y.Modules)
    [AlgebraicGeometry.SheafOfModules.IsInvertible Y.sheaf.obj Y.ringCatSheaf.property L]
    (s : Γ(L, ⊤)) (y : Y) :
    ∃ a : Y.presheaf.stalk y,
      IdealSheafData.stalk (Stacks.Divisors.zeroScheme Y L s) y = Ideal.span {a} := by
  obtain ⟨U, hxU, e, -⟩ := Stacks.Chow.exists_affineOpen_linearEquiv_isStalkBasis L y
  exact ⟨_, Stacks.Divisors.stalk_zeroScheme_eq_span_germ L s U e _ rfl y hxU⟩

variable {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X] {c : ℕ}
  (A : X.Modules) [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 A]
  (m' : Fin c → ℕ) (s' : ∀ j, Γ(tpow X A (m' j), ⊤))

theorem spanFinrank_stalk_ciIdeal_le (y : X) :
    Submodule.spanFinrank (IdealSheafData.stalk (ciIdeal A m' s') y) ≤ c := by
  choose a ha using fun j => stalk_zeroScheme_principal (tpow X A (m' j)) (s' j) y
  rw [ciIdeal, IdealSheafData.stalk_iSup]
  simp only [ha]
  rw [Submodule.iSup_span, Set.iUnion_singleton_eq_range]
  refine (Submodule.spanFinrank_span_le_ncard_of_finite (Set.finite_range a)).trans ?_
  calc (Set.range a).ncard = (a '' Set.univ).ncard := by rw [Set.image_univ]
    _ ≤ (Set.univ : Set (Fin c)).ncard := Set.ncard_image_le Set.finite_univ
    _ = c := by simp [Set.ncard_univ]

/-- Pure arithmetic in `WithBot ℕ∞` for the dimension count. -/
theorem dim_arith (t a b : ℕ∞) (c : ℕ) (h1 : t + a = (c : ℕ∞) + 2) (h2 : t + b = 2) :
    a = (c : ℕ∞) + b := by
  induction t using ENat.recTopCoe with
  | top => simp at h2
  | coe t =>
    induction a using ENat.recTopCoe with
    | top => exact absurd h1 (by exact_mod_cast (ENat.top_ne_coe (c + 2)))
    | coe a =>
      induction b using ENat.recTopCoe with
      | top => simp at h2
      | coe b =>
        norm_cast at h1 h2 ⊢
        omega

theorem dim_arith' (t : ℕ∞) (A B : WithBot ℕ∞) (c : ℕ) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (h1 : ((c + 2 : ℕ) : WithBot ℕ∞) = (t : WithBot ℕ∞) + A)
    (h2 : ((2 : ℕ) : WithBot ℕ∞) = (t : WithBot ℕ∞) + B) : A = (c : WithBot ℕ∞) + B := by
  induction A using WithBot.recBotCoe with
  | bot => exact absurd hA (by simp)
  | coe a =>
    induction B using WithBot.recBotCoe with
    | bot => exact absurd hB (by simp)
    | coe b =>
      have e1 : (c : ℕ∞) + 2 = t + a := by
        apply WithBot.coe_injective
        push_cast at h1 ⊢
        exact h1
      have e2 : t + b = 2 := by
        apply WithBot.coe_injective
        push_cast at h2 ⊢
        exact h2.symm
      have := dim_arith t a b c e1.symm e2
      exact_mod_cast this

section Dim

variable {Zs : Scheme.{u}} [IsIntegral Zs] [IsLocallyNoetherian Zs]
  {k : Type u} [Field k] (f : X ⟶ Spec (.of k)) [LocallyOfFiniteType f]
  (ι : Zs ⟶ X) [IsClosedImmersion ι]

include f in
theorem ringKrullDim_stalk_eq_add (hn : topologicalKrullDim X = ((c + 2 : ℕ) : WithBot ℕ∞))
    (h2 : topologicalKrullDim Zs = ((2 : ℕ) : WithBot ℕ∞)) (z : Zs) :
    ringKrullDim (X.presheaf.stalk (ι z)) = c + ringKrullDim (Zs.presheaf.stalk z) := by
  haveI : LocallyOfFiniteType (ι ≫ f) := inferInstance
  have hX := topologicalKrullDimAt_eq_trdeg_add_krullDim_stalk k X f (ι z)
  have hZ := topologicalKrullDimAt_eq_trdeg_add_krullDim_stalk k Zs (ι ≫ f) z
  have hXd := topologicalKrullDimAt_eq_of_equidimensional k X f
    (TopologicalSpace.Equidimensional.of_preirreducibleSpace _) hn (ι z)
  have hZd := topologicalKrullDimAt_eq_of_equidimensional k Zs (ι ≫ f)
    (TopologicalSpace.Equidimensional.of_preirreducibleSpace _) h2 z
  have htr := trdeg_residueField_of_surjectiveOnStalks k f ι z
  rw [hXd] at hX
  rw [hZd] at hZ
  rw [htr] at hX
  exact dim_arith' _ _ _ c ringKrullDim_nonneg_of_nontrivial ringKrullDim_nonneg_of_nontrivial hX hZ

end Dim

end KLOS.Lsim.Dense

end
