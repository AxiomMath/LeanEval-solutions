module

public import LeanEval.DirichletWeyl.WeylBoundDraft.CharSum.FibreSheaf.LerayConnecting
public import LeanEval.DirichletWeyl.WeylBoundDraft.CharSum.FibreSheaf.LerayTowers
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.LAdicHigherDirectImageShriekLeray

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 400000

/-!
# Leray degeneration with a single surviving row (leaf L1.C2)

For `g : U ⟶ W` and an ℓ-adic sheaf `G` on `U`, with `Rʳ g_! G ⊗ ℚ_ℓ`-cohomology vanishing
for `r ≠ 1`,
the rational limit of `n ↦ Hⁱ_c(U_k̄, G'ₙ)` is isomorphic to that
of `n ↦ H^{i-1}_c(W_k̄, R¹ g_! G'ₙ)`
(`LAdicSheaf.rationalLim_leray_degenerate`).  The comparison is the zig-zag
`Hⁱ_c(U, G'ₙ) ≅ Hⁱ_c(W, τ_{≥0} C G'ₙ) → Hⁱ_c(W, τ_{≥1} C G'ₙ) ← H^{i-1}_c(W, R¹ g_! G'ₙ)`.

The *functorial connecting morphism* of the truncation sequences
(`exists_compactSupportTruncConnecting`) is constructed in `LerayConnecting`.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite CategoryTheory.LAdicTower
open AlgebraicGeometry AlgebraicGeometry.Scheme AlgebraicGeometry.SmallEtale

universe u

namespace Stacks.EtaleCohomology

attribute [local instance] HasDerivedCategory.standard

section Leray

attribute [local instance] moduleCat_hasLimitsOfSize

variable {B : BigEtaleSite.{u}} {ℓ : ℕ} [Fact ℓ.Prime]
  [∀ (n : ℕ) (S T : B.Scheme) (g : T ⟶ S),
    ((AlgebraicGeometry.smallEtaleBaseChange B g).sheafPushforwardContinuous
      (ModuleCat.{u + 1} (ZMod (ℓ ^ (n + 1))))
      (SmallEtale.topology B S.1 S.property)
      (SmallEtale.topology B T.1 T.property)).IsRightAdjoint]
  [∀ (n : ℕ) (T : B.Scheme) (V : SmallEtale B T.1 T.property),
    HasWeakSheafify ((SmallEtale.topology B T.1 T.property).over V)
      (ModuleCat.{u + 1} (ZMod (ℓ ^ (n + 1))))]
  [∀ (n : ℕ) (T : B.Scheme), HasWeakSheafify (SmallEtale.topology B T.1 T.property)
    (ModuleCat.{u + 1} (ZMod (ℓ ^ (n + 1))))]
  {U W : B.Scheme} [IsNoetherian U.1] [IsNoetherian W.1] (g : U ⟶ W)
  [LocallyOfFiniteType (B.inclusion.map g)] [QuasiCompact (B.inclusion.map g)]
  [IsSeparated (B.inclusion.map g)] (jg : CompactificationOf (Over.mk (B.inclusion.map g)))
  {k : Type u} [Field k] [Fintype k] (fW : W.1 ⟶ Spec (.of k)) [LocallyOfFiniteType fW]
  [QuasiCompact fW] [IsSeparated fW] (jW : CompactificationOf (Over.mk fW))
  (kbar : Type u) [Field kbar] [Algebra k kbar]

omit [LocallyOfFiniteType fW] [QuasiCompact fW] [IsSeparated fW] in
/-- **Leray degeneration with a single surviving row.**  Let `C` compute `Rg_!` on ℓ-power torsion
sheaves and suppose the rational limits of `n ↦ H^a_c(W_k̄, Rʳ g_! G'ₙ)` vanish for all `a` and
all `r ≠ 1` (`r ≥ 0`).  Then `Hⁱ_c(U_k̄, G ⊗ ℚ_ℓ) ≅ H^{i-1}_c(W_k̄, R¹ g_! G'ₙ)` in the rational
limit:
the zig-zag `Hⁱ_c(U,G'ₙ) ≅ Hⁱ_c(W, τ_{≥0}C G'ₙ) → Hⁱ_c(W, τ_{≥1}C G'ₙ) ← H^{i-1}_c(W, R¹g_!G'ₙ)`
consists of isomorphisms on rational limits. -/
theorem LAdicSheaf.nonempty_rationalLim_leray_degenerate
    (hT : LowerShriekConstructibilityInput B)
    (hfinT : ∀ F : EtaleModules.{u, 0} ℤ_[ℓ] W.1,
      IsBigSiteConstructibleEtaleModule.{u, 0} B W ℤ_[ℓ] F → IsLPowerTorsion ℓ W.1 F →
        ∀ a, Finite ((compactSupportSheafCohomology ℤ_[ℓ] fW jW kbar a).obj F))
    (jU : CompactificationOf (Over.mk (B.inclusion.map g ≫ fW)))
    (C : (IsLPowerTorsion ℓ U.1).FullSubcategory ⥤
      CochainComplex.Plus (EtaleModules.{u, 0} ℤ_[ℓ] W.1))
    (ψ : C ⋙ DerivedCategory.Plus.Q ≅ LAdicSheaf.torsionLowerShriek B ℓ g jg)
    (φ : LAdicSheaf.torsionCompactSupport B ℓ g fW kbar jU ≅
      C ⋙ compactSupportFrobeniusFunctor.{u, 0} ℤ_[ℓ] fW jW kbar)
    (G : LAdicSheaf B U ℓ)
    (h0 : ∀ a, Subsingleton ((rationalLim.{u + 1} (ℓ := ℓ)).obj
      (LAdicSheaf.lowerShriekTower B ℓ g jg G 0 ⋙
        compactSupportSheafCohomology ℤ_[ℓ] fW jW kbar a)))
    (h2 : ∀ (r : ℕ) (a : ℤ), 2 ≤ r → Subsingleton ((rationalLim.{u + 1} (ℓ := ℓ)).obj
      (LAdicSheaf.lowerShriekTower B ℓ g jg G r ⋙
        compactSupportSheafCohomology ℤ_[ℓ] fW jW kbar a))) (i : ℤ) :
    Nonempty ((rationalLim.{u + 1} (ℓ := ℓ)).obj
        (LAdicSheaf.padicTower B U ℓ (LAdicSheaf.flatModel B ℓ G) ⋙
          compactSupportSheafCohomology ℤ_[ℓ] (B.inclusion.map g ≫ fW) jU kbar i) ≃ₗ[ℚ_[ℓ]]
      (rationalLim.{u + 1} (ℓ := ℓ)).obj
        (LAdicSheaf.lowerShriekTower B ℓ g jg G 1 ⋙
          compactSupportSheafCohomology ℤ_[ℓ] fW jW kbar (-1 + i))) := by
  let L := LAdicSheaf.flatModelTorsionTower G ⋙ C
  choose δ hδ using fun n i => exists_compactSupportTruncConnecting ℤ_[ℓ] fW jW kbar n i
  let D : DirichletWeylBound.CharSum.LerayTruncData.{u + 1} ℓ :=
    { T := fun n i => L ⋙ compactSupportTruncHomology ℤ_[ℓ] fW jW kbar n i
      G := fun n i => L ⋙ compactSupportGradedHomology ℤ_[ℓ] fW jW kbar n i
      a := fun n i => Functor.whiskerLeft L (compactSupportGradedToTrunc ℤ_[ℓ] fW jW kbar n i)
      c := fun n i => Functor.whiskerLeft L (compactSupportTruncToTrunc ℤ_[ℓ] fW jW kbar n i)
      d := fun n i => Functor.whiskerLeft L (δ n i)
      exact_ac := fun n i m =>
        exact_compactSupportGradedToTrunc_truncToTrunc ℤ_[ℓ] fW jW kbar n i (L.obj m)
      exact_cd := fun n i m => (hδ n i (L.obj m)).1
      exact_da := fun n i m => (hδ n i (L.obj m)).2
      finite_G := fun n i m hn => by
        obtain ⟨r, rfl⟩ := Int.eq_ofNat_of_zero_le hn
        exact LAdicSheaf.finite_lerayGradedTower g jg fW jW kbar hT hfinT G C ψ r i m
      isZero_T := fun n i m h =>
        isZero_compactSupportTruncHomology ℤ_[ℓ] fW jW kbar n i h (L.obj m) }
  -- rational vanishing of the graded pieces `n ≠ 1`
  have hGr : ∀ (n : ℕ) (a : ℤ), n ≠ 1 →
      Subsingleton ((rationalLim.{u + 1} (ℓ := ℓ)).obj (D.G n a)) := by
    intro n a hn
    let e := (rationalLim.{u + 1} (ℓ := ℓ)).mapIso
      (LAdicSheaf.lerayGradedTowerIso g jg fW jW kbar G C ψ n a)
    rcases Nat.lt_or_ge n 2 with h | h
    · obtain rfl : n = 0 := by omega
      have := h0 (-(0 : ℕ) + a)
      exact e.toLinearEquiv.toEquiv.subsingleton
    · have := h2 n (-n + a) h
      exact e.toLinearEquiv.toEquiv.subsingleton
  have hG : ∀ n a, 2 ≤ n → Subsingleton ((rationalLim.{u + 1} (ℓ := ℓ)).obj (D.G n a)) := by
    intro n a hn
    obtain ⟨r, rfl⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ n)
    exact hGr r a (by omega)
  have hG0 : ∀ a, Subsingleton ((rationalLim.{u + 1} (ℓ := ℓ)).obj (D.G 0 a)) :=
    fun a => hGr 0 a (by omega)
  have hc := DirichletWeylBound.CharSum.LerayTruncData.bijective_c hG0 i
  have ha := DirichletWeylBound.CharSum.LerayTruncData.bijective_a hG i
  have := LAdicSheaf.isIso_whiskerLeft_πTruncGE_lerayComplex g jg fW jW kbar
    (LAdicSheaf.flatModelTorsionTower G) C ψ i
  let e₁ := LAdicSheaf.lerayCompactSupportTowerIso g fW jW kbar jU G C φ i
  let e₂ : (LAdicSheaf.flatModelTorsionTower G ⋙ C) ⋙
        compactSupportFrobeniusFunctor.{u, 0} ℤ_[ℓ] fW jW kbar ⋙
          DerivedCategory.Plus.homologyFunctor (ModuleCat.{u + 1} ℤ_[ℓ]) i ≅
      (LAdicSheaf.flatModelTorsionTower G ⋙ C) ⋙ compactSupportTruncHomology ℤ_[ℓ] fW jW kbar 0 i :=
    asIso (Functor.whiskerLeft (LAdicSheaf.flatModelTorsionTower G ⋙ C)
      (Functor.whiskerRight (CochainComplex.Plus.πTruncGE 0)
        (compactSupportFrobeniusFunctor.{u, 0} ℤ_[ℓ] fW jW kbar ⋙
          DerivedCategory.Plus.homologyFunctor (ModuleCat.{u + 1} ℤ_[ℓ]) i)))
  let E₁ := ((rationalLim.{u + 1} (ℓ := ℓ)).mapIso (e₁ ≪≫ e₂)).toLinearEquiv
  let E₂ := LinearEquiv.ofBijective (R := ℚ_[ℓ])
    (M := (rationalLim.{u + 1} (ℓ := ℓ)).obj (D.T 0 i))
    (M₂ := (rationalLim.{u + 1} (ℓ := ℓ)).obj (D.T 1 i))
    ((rationalLim.{u + 1} (ℓ := ℓ)).map (D.c 0 i)).hom hc
  let E₃ := LinearEquiv.ofBijective (R := ℚ_[ℓ])
    (M := (rationalLim.{u + 1} (ℓ := ℓ)).obj (D.G 1 i))
    (M₂ := (rationalLim.{u + 1} (ℓ := ℓ)).obj (D.T 1 i))
    ((rationalLim.{u + 1} (ℓ := ℓ)).map (D.a 1 i)).hom ha
  let E₄ := ((rationalLim.{u + 1} (ℓ := ℓ)).mapIso
    (LAdicSheaf.lerayGradedTowerIso g jg fW jW kbar G C ψ 1 i)).toLinearEquiv
  exact ⟨(E₁.trans E₂).trans (E₃.symm.trans E₄)⟩

end Leray

end Stacks.EtaleCohomology

end
