module

public import LeanEval.DirichletWeyl.WeylBoundDraft.CharSum.FibreSheafLeray
public import LeanEval.DirichletWeyl.WeylBoundDraft.CharSum.FibreSheaf.RepBasePoint

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 400000

/-!
# Fibre vanishing of `R⁰ g_!`, `R² g_!` stalks up to isogeny

`FibreSheafLeray` assumes the restriction of `G` to the fibre *equals* `ℱ_τ`.  Restriction of a
representation sheaf only gives a sheaf isogenous to `ℱ_τ` (change of base point), so we record the
versions with `Isogenous` in place of `=`.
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

/-- Isogenous `ℓ`-adic sheaves: `Hⁱ_c ⊗ ℚ_ℓ` of one is subsingleton iff that of the other is. -/
theorem subsingleton_rationalGeometricCompactlySupportedCohomology_of_isogenous
    {X : B.Scheme} [IsNoetherian X.1] {k : Type u} [Field k] [Fintype k] (f : X.1 ⟶ Spec (.of k))
    [LocallyOfFiniteType f] [QuasiCompact f] [IsSeparated f]
    (j : CompactificationOf (Over.mk f)) (kbar : Type u) [Field kbar] [Algebra k kbar]
    {F G : LAdicSheaf.{u, u + 1} B X ℓ} (h : LAdicSheaf.Isogenous (ℓ := ℓ) B F G) (i : ℤ)
    [Subsingleton (LAdicSheaf.rationalGeometricCompactlySupportedCohomology B X ℓ f j kbar G i)] :
    Subsingleton (LAdicSheaf.rationalGeometricCompactlySupportedCohomology B X ℓ f j kbar F i) := by
  obtain ⟨φ, ψ, N, h₁, h₂⟩ := h
  exact (LAdicSheaf.rationalGeometricCompactlySupportedCohomologyIsogenyIso B X ℓ f j kbar φ ψ N
    h₁ h₂ i).toLinearEquiv.injective.subsingleton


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

/-- `R⁰ g_! G` has zero stalk at a closed point `w` when `G|_{U_w}` is isogenous to `ℱ_τ`
(`subsingleton_rationalStalk_higherDirectImageShriek_zero` up to isogeny). -/
theorem subsingleton_rationalStalk_higherDirectImageShriek_zero_of_isogenous
    [ConnectedSpace ((B.inclusion.map g).fiber w.1)] [IsAffine ((B.inclusion.map g).fiber w.1)]
    [SmoothOfRelativeDimension 1 ((B.inclusion.map g).fiberToSpecResidueField w.1)]
    (x : GeometricPoint ((B.inclusion.map g).fiber w.1)) {m : ℕ}
    (τ : EtaleFundamentalGroup ((B.inclusion.map g).fiber w.1) x →* GL (Fin m) ℚ_[ℓ])
    (hτ : Continuous τ)
    (hG : LAdicSheaf.Isogenous (ℓ := ℓ) B (LAdicSheaf.inverseImage
            (ObjectProperty.homMk ((B.inclusion.map g).fiberι w.1) :
              B.obj ((B.inclusion.map g).fiber w.1) hB ⟶ U) G)
      (LAdicSheaf.representationSheaf B (B.obj ((B.inclusion.map g).fiber w.1) hB) x τ hτ)) :
    Subsingleton (LAdicSheaf.rationalStalkLeft B W ℓ
      (LAdicSheaf.higherDirectImageShriek B ℓ g jg G 0)
          (Stacks.Frobenius.geometricPointAt W.1 w.1)) :=
  subsingleton_rationalStalk_higherDirectImageShriek ℓ U W g jg fW w hB kbar p n hcard G 0
    fun jw => by
      have := subsingleton_H0_of_isAffine (B := B) (k := W.1.residueField w.1)
        (B.obj ((B.inclusion.map g).fiber w.1) hB) ℓ _ jw kbar x τ hτ
      exact subsingleton_rationalGeometricCompactlySupportedCohomology_of_isogenous ℓ
          (k := W.1.residueField w.1)
        (X := B.obj ((B.inclusion.map g).fiber w.1) hB)
        ((B.inclusion.map g).fiberToSpecResidueField w.1) jw kbar hG 0

/-- `R² g_! G` has zero stalk at a closed point `w` when `G|_{U_w}` is isogenous to a rank-one `ℱ_τ`
with `τ` non-trivial on the geometric fundamental group
(`subsingleton_rationalStalk_higherDirectImageShriek_two` up to isogeny). -/
theorem subsingleton_rationalStalk_higherDirectImageShriek_two_of_isogenous (hℓ : ℓ ≠ p)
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
    (hG : LAdicSheaf.Isogenous (ℓ := ℓ) B (LAdicSheaf.inverseImage
            (ObjectProperty.homMk ((B.inclusion.map g).fiberι w.1) :
              B.obj ((B.inclusion.map g).fiber w.1) hB ⟶ U) G)
      (LAdicSheaf.representationSheaf B (B.obj ((B.inclusion.map g).fiber w.1) hB) x τ hτ)) :
    Subsingleton (LAdicSheaf.rationalStalkLeft B W ℓ
      (LAdicSheaf.higherDirectImageShriek B ℓ g jg G 2)
          (Stacks.Frobenius.geometricPointAt W.1 w.1)) :=
  subsingleton_rationalStalk_higherDirectImageShriek ℓ U W g jg fW w hB kbar p n hcard G 2
    fun jw => by
      have : ConnectedSpace ↥(Limits.pullback
          (show (B.obj ((B.inclusion.map g).fiber w.1) hB).1 ⟶ Spec (.of (W.1.residueField w.1))
              from
            (B.inclusion.map g).fiberToSpecResidueField w.1)
          (Spec.map (CommRingCat.ofHom (algebraMap (W.1.residueField w.1) kbar)))) := hconn
      have := subsingleton_H2_of_geometric_nontrivial (B := B) (k := W.1.residueField w.1)
        (B.obj ((B.inclusion.map g).fiber w.1) hB) ℓ
            ((B.inclusion.map g).fiberToSpecResidueField w.1)
        jw kbar p n hcard hℓ x τ hτ γ hγ hne
      exact subsingleton_rationalGeometricCompactlySupportedCohomology_of_isogenous ℓ
          (k := W.1.residueField w.1)
        (X := B.obj ((B.inclusion.map g).fiber w.1) hB)
        ((B.inclusion.map g).fiberToSpecResidueField w.1) jw kbar hG 2

end Instantiation

end DirichletWeylBound.CharSum
