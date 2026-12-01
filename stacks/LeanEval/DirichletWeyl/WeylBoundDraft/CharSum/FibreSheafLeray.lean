module

public import LeanEval.DirichletWeyl.WeylBoundDraft.CharSum.FibreSheaf.FibreCohomology
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.WeilIIAssembly

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 400000

/-!
# Leaf L1.C1: the stalks of `Rʳ π_! 𝓛` vanish when the fibre cohomology `Hʳ_c` vanishes

Proper base change at a closed point `w`
(`LAdicSheaf.higherDirectImageStalkInput_higherDirectImageShriek`, fed with
`lowerShriekConstructibilityInput` and `LAdicSheaf.lerayFrobeniusComparison` as in
`RamanujanPeterssonDraft.Geometric.RhoTwo.Stalk`) identifies the characteristic polynomial of the
Frobenius on the rational stalk `(Rʳ g_! G)_w̄ ⊗ ℚ_ℓ` (a finite-dimensional `ℚ_ℓ`-space, the stalk
being finite over `ℤ_ℓ`) with that on `Hʳ_c` of the fibre.  If the latter space is zero, the former
has characteristic polynomial `1`, hence is zero.  Applied to `r = 0, 2` and the Kummer sheaf of the
fibre `𝔸¹ ∖ {0, 1, 1/r}` (leaf A3a, `FibreSheaf.FibreCohomology`), this gives
`R⁰π_!𝓛 = R²π_!𝓛 = 0` stalkwise at closed points.
-/

@[expose] public noncomputable section

open AlgebraicGeometry AlgebraicGeometry.SmallEtale CategoryTheory Stacks.EtaleCohomology

universe u

namespace DirichletWeylBound.CharSum

attribute [local instance] HasDerivedCategory.standard

variable {B : BigEtaleSite.{u}} (ℓ : ℕ) [Fact ℓ.Prime]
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

/-- The rational stalk of an ℓ-adic sheaf is finite dimensional over `ℚ_ℓ`. -/
instance finiteDimensional_rationalStalkLeft {X : B.Scheme} [IsNoetherian X.1]
    (F : LAdicSheaf.{u, u + 1} B X ℓ) (x : GeometricPoint X.1) :
    FiniteDimensional ℚ_[ℓ] (LAdicSheaf.rationalStalkLeft B X ℓ F x) :=
  Module.Finite.base_change _ _ _

/-- **`Rʳ g_! G` has zero stalk at a closed point whose fibre has `Hʳ_c = 0`.**  Here `G` is an
ℓ-adic sheaf on `U`, `g : U ⟶ W` separated of finite type over a finite field `k`-scheme `W`,
`w` a closed point with fibre `U_w`; if `Hʳ_c((U_w)_k̄, G|_{U_w})` is zero for every
compactification of `U_w`, then the rational stalk `(Rʳ g_! G)_w̄ ⊗ ℚ_ℓ` is zero. -/
theorem subsingleton_rationalStalk_higherDirectImageShriek
    {k : Type u} [Field k] [Fintype k] (U W : B.Scheme) [IsNoetherian U.1] [IsNoetherian W.1]
    (g : U ⟶ W) [LocallyOfFiniteType (B.inclusion.map g)] [QuasiCompact (B.inclusion.map g)]
    [IsSeparated (B.inclusion.map g)] (jg : CompactificationOf (Over.mk (B.inclusion.map g)))
    (fW : W.1 ⟶ Spec (.of k)) [LocallyOfFiniteType fW]
    (w : closedPoints W.1) (hB : B.Contains ((B.inclusion.map g).fiber w.1))
    [IsNoetherian ((B.inclusion.map g).fiber w.1)]
    [LocallyOfFiniteType ((B.inclusion.map g).fiberToSpecResidueField w.1)]
    [QuasiCompact ((B.inclusion.map g).fiberToSpecResidueField w.1)]
    [IsSeparated ((B.inclusion.map g).fiberToSpecResidueField w.1)]
    [Fintype (W.1.residueField w.1)] (kbar : Type u) [Field kbar]
    [Algebra (W.1.residueField w.1) kbar] [IsAlgClosure (W.1.residueField w.1) kbar] (p n : ℕ)
    [Fact p.Prime] [CharP (W.1.residueField w.1) p]
    (hcard : Fintype.card (W.1.residueField w.1) = p ^ n)
    (G : LAdicSheaf.{u, u + 1} B U ℓ) (r : ℕ)
    (h0 : ∀ jw : CompactificationOf (Over.mk ((B.inclusion.map g).fiberToSpecResidueField w.1)),
      Subsingleton (LAdicSheaf.rationalGeometricCompactlySupportedCohomology
          (k := W.1.residueField w.1) B (B.obj ((B.inclusion.map g).fiber w.1) hB) ℓ
          ((B.inclusion.map g).fiberToSpecResidueField w.1) jw kbar
          (LAdicSheaf.inverseImage
            (ObjectProperty.homMk ((B.inclusion.map g).fiberι w.1) :
              B.obj ((B.inclusion.map g).fiber w.1) hB ⟶ U) G) r)) :
    Subsingleton (LAdicSheaf.rationalStalkLeft B W ℓ
      (LAdicSheaf.higherDirectImageShriek B ℓ g jg G r) (Stacks.Frobenius.geometricPointAt W.1 w.1))
          := by
  have hstalk := LAdicSheaf.higherDirectImageStalkInput_higherDirectImageShriek (B := B) ℓ
    (lowerShriekConstructibilityInput B)
    (by
      intro U W _ _ g _ _ _ jg k _ _ fW _ _ _ jW kbar _ _ p' q' _ _ hcard
      exact LAdicSheaf.lerayFrobeniusComparison B ℓ g jg fW jW kbar p' q' hcard)
  obtain ⟨jw, hjw⟩ := hstalk k U W g jg fW w hB kbar p n hcard
  haveI := h0 jw
  haveI : FiniteDimensional ℚ_[ℓ] (LAdicSheaf.rationalGeometricCompactlySupportedCohomology
          (k := W.1.residueField w.1) B (B.obj ((B.inclusion.map g).fiber w.1) hB) ℓ
          ((B.inclusion.map g).fiberToSpecResidueField w.1) jw kbar
          (LAdicSheaf.inverseImage
            (ObjectProperty.homMk ((B.inclusion.map g).fiberι w.1) :
              B.obj ((B.inclusion.map g).fiber w.1) hB ⟶ U) G) r) := inferInstance
  have hc := hjw G r
  have hdeg : (LAdicSheaf.rationalStalkFrobenius B W ℓ
      (LAdicSheaf.higherDirectImageShriek B ℓ g jg G r)
      w.1 (finite_residueField fW w.1 w.2)).charpoly = 1 := by
    rw [hc]
    have hz : Module.finrank ℚ_[ℓ] (LAdicSheaf.rationalGeometricCompactlySupportedCohomology
          (k := W.1.residueField w.1) B (B.obj ((B.inclusion.map g).fiber w.1) hB) ℓ
          ((B.inclusion.map g).fiberToSpecResidueField w.1) jw kbar
          (LAdicSheaf.inverseImage
            (ObjectProperty.homMk ((B.inclusion.map g).fiberι w.1) :
              B.obj ((B.inclusion.map g).fiber w.1) hB ⟶ U) G) r) = 0 :=
      Module.finrank_zero_of_subsingleton
    apply Polynomial.eq_one_of_monic_natDegree_zero (LinearMap.charpoly_monic _)
    rw [LinearMap.charpoly_natDegree]
    exact hz
  have hn := congrArg Polynomial.natDegree hdeg
  rw [LinearMap.charpoly_natDegree, Polynomial.natDegree_one] at hn
  exact Module.finrank_zero_iff.1 hn

section Instantiation

variable {k : Type u} [Field k] [Fintype k]
  (U W : B.Scheme) [IsNoetherian U.1] [IsNoetherian W.1]
  (g : U ⟶ W) [LocallyOfFiniteType (B.inclusion.map g)] [QuasiCompact (B.inclusion.map g)]
  [IsSeparated (B.inclusion.map g)] (jg : CompactificationOf (Over.mk (B.inclusion.map g)))
  (fW : W.1 ⟶ Spec (.of k)) [LocallyOfFiniteType fW]
  (w : closedPoints W.1) (hB : B.Contains ((B.inclusion.map g).fiber w.1))
  [IsNoetherian ((B.inclusion.map g).fiber w.1)]
  [LocallyOfFiniteType ((B.inclusion.map g).fiberToSpecResidueField w.1)]
  [QuasiCompact ((B.inclusion.map g).fiberToSpecResidueField w.1)]
  [IsSeparated ((B.inclusion.map g).fiberToSpecResidueField w.1)]
  [Fintype (W.1.residueField w.1)] (kbar : Type u) [Field kbar]
  [Algebra (W.1.residueField w.1) kbar] [IsAlgClosure (W.1.residueField w.1) kbar] (p n : ℕ)
  [Fact p.Prime] [CharP (W.1.residueField w.1) p]
  (hcard : Fintype.card (W.1.residueField w.1) = p ^ n)
  (G : LAdicSheaf.{u, u + 1} B U ℓ)

include fW kbar hcard

/-- **`R⁰ g_! G` has zero stalk at a closed point `w`** when the fibre `U_w` is a connected affine
smooth curve over `κ(w)` and `G|_{U_w}` is the sheaf of a continuous representation of `π₁(U_w)`. -/
theorem subsingleton_rationalStalk_higherDirectImageShriek_zero
    [ConnectedSpace ((B.inclusion.map g).fiber w.1)] [IsAffine ((B.inclusion.map g).fiber w.1)]
    [SmoothOfRelativeDimension 1 ((B.inclusion.map g).fiberToSpecResidueField w.1)]
    (x : GeometricPoint ((B.inclusion.map g).fiber w.1)) {m : ℕ}
    (τ : EtaleFundamentalGroup ((B.inclusion.map g).fiber w.1) x →* GL (Fin m) ℚ_[ℓ])
    (hτ : Continuous τ)
    (hG : LAdicSheaf.inverseImage
            (ObjectProperty.homMk ((B.inclusion.map g).fiberι w.1) :
              B.obj ((B.inclusion.map g).fiber w.1) hB ⟶ U) G =
      LAdicSheaf.representationSheaf B (B.obj ((B.inclusion.map g).fiber w.1) hB) x τ hτ) :
    Subsingleton (LAdicSheaf.rationalStalkLeft B W ℓ
      (LAdicSheaf.higherDirectImageShriek B ℓ g jg G 0) (Stacks.Frobenius.geometricPointAt W.1 w.1))
          :=
  subsingleton_rationalStalk_higherDirectImageShriek ℓ U W g jg fW w hB kbar p n hcard G 0
    fun jw => by
      rw [hG]
      exact subsingleton_H0_of_isAffine (B := B) (k := W.1.residueField w.1)
          (B.obj ((B.inclusion.map g).fiber w.1) hB) ℓ _
        jw kbar x τ hτ

/-- **`R² g_! G` has zero stalk at a closed point `w`** when the fibre `U_w` is a geometrically
connected smooth curve over `κ(w)` and `G|_{U_w}` is the sheaf of a rank-one character of `π₁(U_w)`
non-trivial on the geometric fundamental group. -/
theorem subsingleton_rationalStalk_higherDirectImageShriek_two (hℓ : ℓ ≠ p)
    [ConnectedSpace ((B.inclusion.map g).fiber w.1)]
    [SmoothOfRelativeDimension 1 ((B.inclusion.map g).fiberToSpecResidueField w.1)]
    [hconn : ConnectedSpace ↥(Limits.pullback ((B.inclusion.map g).fiberToSpecResidueField w.1)
      (Spec.map (CommRingCat.ofHom (algebraMap (W.1.residueField w.1) kbar))))]
    (x : GeometricPoint ((B.inclusion.map g).fiber w.1))
    (τ : EtaleFundamentalGroup ((B.inclusion.map g).fiber w.1) x →* GL (Fin 1) ℚ_[ℓ])
    (hτ : Continuous τ)
    (γ : EtaleFundamentalGroup ((B.inclusion.map g).fiber w.1) x)
    (hγ : etaleFundamentalGroupMap ((B.inclusion.map g).fiberToSpecResidueField w.1) x γ = 1)
    (hne : τ γ ≠ 1)
    (hG : LAdicSheaf.inverseImage
            (ObjectProperty.homMk ((B.inclusion.map g).fiberι w.1) :
              B.obj ((B.inclusion.map g).fiber w.1) hB ⟶ U) G =
      LAdicSheaf.representationSheaf B (B.obj ((B.inclusion.map g).fiber w.1) hB) x τ hτ) :
    Subsingleton (LAdicSheaf.rationalStalkLeft B W ℓ
      (LAdicSheaf.higherDirectImageShriek B ℓ g jg G 2) (Stacks.Frobenius.geometricPointAt W.1 w.1))
          :=
  subsingleton_rationalStalk_higherDirectImageShriek ℓ U W g jg fW w hB kbar p n hcard G 2
    fun jw => by
      rw [hG]
      haveI : ConnectedSpace ↥(Limits.pullback
          (show (B.obj ((B.inclusion.map g).fiber w.1) hB).1 ⟶ Spec (.of (W.1.residueField w.1))
              from
            (B.inclusion.map g).fiberToSpecResidueField w.1)
          (Spec.map (CommRingCat.ofHom (algebraMap (W.1.residueField w.1) kbar)))) := hconn
      exact subsingleton_H2_of_geometric_nontrivial (B := B) (k := W.1.residueField w.1)
        (B.obj ((B.inclusion.map g).fiber w.1) hB) ℓ
            ((B.inclusion.map g).fiberToSpecResidueField w.1) jw kbar p n hcard hℓ x τ hτ γ hγ hne

end Instantiation

end DirichletWeylBound.CharSum
