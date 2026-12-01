module

public import Mathlib.LinearAlgebra.Charpoly.ToMatrix
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.LAdicSheaves.LisseRepresentation
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.WeilIIAssembly
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.WeilIICurveSheafBound
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.RepresentationSheafFrobenius
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.CompactSupportCompactificationIndependence
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.DerivedLowerShriek.ConstructibilityUnconditional
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.LerayFrobeniusComparisonDischarge

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 400000

/-!
# Leaf L1.A2: the representation `ρ` of a lisse `Rʳ g_! G` and the stalk charpolys

For a family `g : U ⟶ W` with `Rʳ g_! G` lisse on a connected `W` (a generic open of the base in the
application), `LAdicSheaf.exists_representationSheaf_isogeny_of_isLisse` gives a continuous
`ρ : π₁(W, x̄) → GL_n(ℚ_ℓ)`, and the stalk formula
`LAdicSheaf.higherDirectImageStalkInput_higherDirectImageShriek` identifies
`charpoly ρ(F_y)` with the charpoly of the Frobenius of `κ(y)` on `Hʳ_c` of the fibre `U_y` with
coefficients in `G|_{U_y}`, for any compactification of `U_y` and every closed point `y`
(`exists_rep_charpoly_fibre`).  The powers `ρ(F_y)^{N/deg y}` (= `lineFrob`) are handled by
`charpoly_pow_eq_of_charpoly_eq`, so that the charpoly of `ρ(lineFrob x)` is that of
`Frob_{𝔽_{p^N}}` on the same cohomology (`charpoly_pow_fibre`).

The proof is the one of `RamanujanPeterssonDraft.Geometric.RhoTwo` (`Stalk.lean`, `StalkIso.lean`,
`LinearAlgebra.lean`, `exists_rhoTwo`), abstracted from the `j`-line.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.SmallEtale AlgebraicGeometry.Scheme
  Stacks.EtaleCohomology

universe u

namespace DirichletWeylBound.CharSum

section LinearAlgebra

open Polynomial Matrix in
/-- Over an algebraically closed field, `χ_{A^m}(c)` is `±∏_{r^m = c} χ_A(r)`
(copy of `RamanujanPetersson.eval_charpoly_pow`). -/
theorem eval_charpoly_pow {K : Type*} [Field K] [IsAlgClosed K] {ι : Type*} [Fintype ι]
    [DecidableEq ι] (A : Matrix ι ι K) {m : ℕ} (hm : 0 < m) (c : K) :
    (A ^ m).charpoly.eval c = ((-1 : K) ^ (m + 1)) ^ Fintype.card ι *
      (((Polynomial.X ^ m - C c : K[X]).roots).map (fun r => A.charpoly.eval r)).prod := by
  have hmon : (Polynomial.X ^ m - C c : K[X]).Monic := monic_X_pow_sub_C _ hm.ne'
  set P : K[X] := Polynomial.X ^ m - C c with hP
  have hprod : P = (P.roots.map fun x => Polynomial.X - C x).prod :=
    (IsAlgClosed.splits P).eq_prod_roots_of_monic hmon
  have hcard : Multiset.card P.roots = m := by
    rw [← (IsAlgClosed.splits P).natDegree_eq_card_roots, hP, natDegree_X_pow_sub_C]
  have hpoly : (C c - Polynomial.X ^ m : K[X]) =
      C ((-1 : K) ^ (m + 1)) * (P.roots.map fun r => C r - Polynomial.X).prod := by
    have h1 : (P.roots.map fun r => C r - Polynomial.X) =
        (P.roots.map fun r => Polynomial.X - C r).map Neg.neg := by
      rw [Multiset.map_map]; congr 1; funext r; simp
    rw [h1, Multiset.prod_map_neg, ← hprod, Multiset.card_map, hcard]
    have e : C ((-1 : K) ^ (m + 1)) = (-1 : K[X]) ^ (m + 1) := by simp
    have e1 : (-1 : K[X]) ^ m * (-1) ^ m = 1 := by rw [← mul_pow]; simp
    rw [e]
    calc C c - Polynomial.X ^ m = -P := by rw [hP]; ring
      _ = -(((-1 : K[X]) ^ m * (-1) ^ m) * P) := by rw [e1, one_mul]
      _ = _ := by ring
  have hdetprod : ∀ t : Multiset K,
      ((aeval A) (t.map fun r => (C r - Polynomial.X : K[X])).prod).det =
        (t.map fun r => (algebraMap K (Matrix ι ι K) r - A).det).prod := by
    intro t
    induction t using Multiset.induction_on with
    | empty => simp
    | cons a t ih => simp [Multiset.map_cons, Multiset.prod_cons, map_mul, Matrix.det_mul, ih]
  have hmat := congrArg (aeval A) hpoly
  simp only [map_sub, aeval_C, aeval_X_pow, map_mul] at hmat
  rw [eval_charpoly]
  have hdet := congrArg Matrix.det hmat
  rw [Matrix.det_mul, hdetprod] at hdet
  simp only [Matrix.algebraMap_eq_diagonal, Matrix.det_diagonal, Finset.prod_const,
    Finset.card_univ, Pi.algebraMap_apply] at hdet
  simp only [Matrix.eval_charpoly, Matrix.scalar_apply]
  exact hdet

open Polynomial Matrix in
/-- Equal characteristic polynomials give equal characteristic polynomials of all powers. -/
theorem charpoly_pow_eq_of_matrix {K : Type*} [Field K] {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (A : Matrix ι ι K) (B : Matrix κ κ K)
    (h : A.charpoly = B.charpoly) (m : ℕ) : (A ^ m).charpoly = (B ^ m).charpoly := by
  have hcard : Fintype.card ι = Fintype.card κ := by
    rw [← charpoly_natDegree_eq_dim A, ← charpoly_natDegree_eq_dim B, h]
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [charpoly_one, hcard]
  · let φ : K →+* AlgebraicClosure K := algebraMap K (AlgebraicClosure K)
    apply Polynomial.map_injective φ φ.injective
    have hA : (A ^ m).map φ = (A.map φ) ^ m := map_pow φ.mapMatrix A m
    have hB : (B ^ m).map φ = (B.map φ) ^ m := map_pow φ.mapMatrix B m
    rw [← charpoly_map, ← charpoly_map, hA, hB]
    apply Polynomial.funext
    intro c
    rw [eval_charpoly_pow (A.map φ) hm c, eval_charpoly_pow (B.map φ) hm c, hcard,
      charpoly_map, charpoly_map, h]

/-- A matrix and an endomorphism with equal characteristic polynomials have powers with equal
characteristic polynomials. -/
theorem charpoly_pow_eq_of_charpoly_eq {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] {n : ℕ} (A : Matrix (Fin n) (Fin n) K) (f : Module.End K V)
    (h : A.charpoly = f.charpoly) (m : ℕ) : (A ^ m).charpoly = (f ^ m).charpoly := by
  classical
  let b := Module.Free.chooseBasis K V
  have e1 : (LinearMap.toMatrix b b f).charpoly = f.charpoly := LinearMap.charpoly_toMatrix f b
  have e2 : (LinearMap.toMatrix b b (f ^ m)).charpoly = (f ^ m).charpoly :=
    LinearMap.charpoly_toMatrix (f ^ m) b
  have e3 : LinearMap.toMatrix b b (f ^ m) = (LinearMap.toMatrix b b f) ^ m :=
    map_pow (LinearMap.toMatrixAlgEquiv b) f m
  rw [← e2, e3]
  exact charpoly_pow_eq_of_matrix A _ (h.trans e1.symm) m

/-- Powers of a Frobenius element: if `charpoly ρ(γ) = charpoly f` then
`charpoly ρ(γ ^ m) = charpoly (f ^ m)`; this turns the closed-point statement of
`exists_rep_charpoly_fibre` into one for `lineFrob = Fr_y ^ (N / deg y)`
(the endomorphism `f` being the Frobenius of `κ(y)`, `f ^ m` that of `κ(y)^m = 𝔽_{p^N}`). -/
theorem charpoly_map_pow_eq {K V G : Type*} [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] [Group G] {n : ℕ} (ρ : G →* Matrix.GeneralLinearGroup (Fin n) K)
    (γ : G) (f : Module.End K V)
    (h : (ρ γ : Matrix (Fin n) (Fin n) K).charpoly = f.charpoly) (m : ℕ) :
    (ρ (γ ^ m) : Matrix (Fin n) (Fin n) K).charpoly = (f ^ m).charpoly := by
  rw [map_pow, Units.val_pow_eq_pow_val]
  exact charpoly_pow_eq_of_charpoly_eq _ _ h m

end LinearAlgebra

attribute [local instance] HasDerivedCategory.standard moduleCat_hasLimitsOfSize

section Family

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

/-- Finite dimensionality of `Hⁱ_c` does not depend on the compactification (copy of
`RamanujanPetersson.finiteDimensional_of_compactification`). -/
theorem finiteDimensional_of_compactification' (X : B.Scheme) [IsNoetherian X.1]
    {k : Type u} [Field k] [Fintype k] (f : X.1 ⟶ Spec (.of k))
    [LocallyOfFiniteType f] [QuasiCompact f] [IsSeparated f] (kbar : Type u) [Field kbar]
    [Algebra k kbar] (j₁ j₂ : CompactificationOf (Over.mk f))
    (F : LAdicSheaf B X ℓ) (i : ℤ)
    [FiniteDimensional ℚ_[ℓ]
      (LAdicSheaf.rationalGeometricCompactlySupportedCohomology B X ℓ f j₁ kbar F i)] :
    FiniteDimensional ℚ_[ℓ]
      (LAdicSheaf.rationalGeometricCompactlySupportedCohomology B X ℓ f j₂ kbar F i) := by
  have : FiniteDimensional ℚ_[ℓ]
      (LAdicSheaf.rationalGeometricCompactlySupportedCohomology B X ℓ f
        (IsCofiltered.min j₁ j₂) kbar F i) :=
    LAdicSheaf.finiteDimensional_rationalGeometricCompactlySupportedCohomology_of_hom' B ℓ f
      (IsCofiltered.minToLeft j₁ j₂) kbar F i
  exact LAdicSheaf.finiteDimensional_rationalGeometricCompactlySupportedCohomology_of_hom B ℓ f
    (IsCofiltered.minToRight j₁ j₂) kbar F i

/-- The stalk input for the family `Rʳ g_!` (unconditional: constructibility `0GL0` and the Leray
comparison with Frobenius are in the library). -/
theorem higherDirectImageStalkInput_shriek :
    LAdicSheaf.HigherDirectImageStalkInput (LAdicSheaf.higherDirectImageShriekFamily B ℓ) :=
  LAdicSheaf.higherDirectImageStalkInput_higherDirectImageShriek B ℓ
    (lowerShriekConstructibilityInput B)
    (by
      intro U W _ _ g _ _ _ jg k _ _ fW _ _ _ jW kbar _ _ p q _ _ hcard
      exact LAdicSheaf.lerayFrobeniusComparison B ℓ g jg fW jW kbar p q hcard)

/-- **Leaf L1.A2.**  Let `g : U ⟶ W` be a family over a connected `W` with geometric point `x` and
`Rʳ g_! G` lisse.  Then there is a continuous representation `ρ : π₁(W, x) → GL_n(ℚ_ℓ)` such that
for every closed point `y` of `W` with finite residue field `κ(y)` of order `p ^ m`, and every
compactification `jw` of the fibre `U_y` over `κ(y)` with finite dimensional `Hʳ_c`,
`charpoly ρ(F_y)` is the charpoly of the geometric Frobenius of `κ(y)`
on `Hʳ_c(U_{y,κ̄}, G|_{U_y})`.
(Stalk formula for `Rʳ g_!`, Tag 03VH/0F7L, plus lisse sheaf ↔ representation.) -/
theorem exists_rep_charpoly_fibre {U W : B.Scheme} [IsNoetherian U.1] [IsNoetherian W.1]
    [ConnectedSpace W.1] (x : GeometricPoint W.1)
    (g : U ⟶ W) [LocallyOfFiniteType (B.inclusion.map g)] [QuasiCompact (B.inclusion.map g)]
    [IsSeparated (B.inclusion.map g)] (jg : CompactificationOf (Over.mk (B.inclusion.map g)))
    {k : Type u} [Field k] [Fintype k] (fW : W.1 ⟶ Spec (.of k)) [LocallyOfFiniteType fW]
    (G : LAdicSheaf.{u, u + 1} B U ℓ) (r : ℕ)
    (hlisse : (LAdicSheaf.higherDirectImageShriek B ℓ g jg G r).IsLisse) :
    ∃ (n : ℕ) (ρ : EtaleFundamentalGroup W.1 x →* Matrix.GeneralLinearGroup (Fin n) ℚ_[ℓ]),
      Continuous ρ ∧
      ∀ (y : closedPoints W.1) (hB : B.Contains ((B.inclusion.map g).fiber y.1))
        [IsNoetherian ((B.inclusion.map g).fiber y.1)]
        [LocallyOfFiniteType ((B.inclusion.map g).fiberToSpecResidueField y.1)]
        [QuasiCompact ((B.inclusion.map g).fiberToSpecResidueField y.1)]
        [IsSeparated ((B.inclusion.map g).fiberToSpecResidueField y.1)]
        [Fintype (W.1.residueField y.1)] (kbar : Type u) [Field kbar]
        [Algebra (W.1.residueField y.1) kbar] [IsAlgClosure (W.1.residueField y.1) kbar]
        (p m : ℕ) [Fact p.Prime] [CharP (W.1.residueField y.1) p]
        (hcard : Fintype.card (W.1.residueField y.1) = p ^ m)
        (jw : CompactificationOf (Over.mk ((B.inclusion.map g).fiberToSpecResidueField y.1)))
        [FiniteDimensional ℚ_[ℓ] (LAdicSheaf.rationalGeometricCompactlySupportedCohomology
          (k := W.1.residueField y.1) B (B.obj ((B.inclusion.map g).fiber y.1) hB) ℓ
          ((B.inclusion.map g).fiberToSpecResidueField y.1) jw kbar
          (LAdicSheaf.inverseImage
            (ObjectProperty.homMk ((B.inclusion.map g).fiberι y.1) :
              B.obj ((B.inclusion.map g).fiber y.1) hB ⟶ U) G) r)],
        (ρ (geometricFrobeniusFamily fW x y) : Matrix (Fin n) (Fin n) ℚ_[ℓ]).charpoly =
          (LAdicSheaf.rationalGeometricCompactlySupportedFrobenius
            (k := W.1.residueField y.1) B (B.obj ((B.inclusion.map g).fiber y.1) hB) ℓ
            ((B.inclusion.map g).fiberToSpecResidueField y.1) jw kbar p m hcard
            (LAdicSheaf.inverseImage
              (ObjectProperty.homMk ((B.inclusion.map g).fiberι y.1) :
                B.obj ((B.inclusion.map g).fiber y.1) hB ⟶ U) G) r).hom.charpoly := by
  have hstalk := higherDirectImageStalkInput_shriek (B := B) (ℓ := ℓ)
  obtain ⟨n, ρ, hρ, φ, ψ, M, h₁, h₂⟩ :=
    LAdicSheaf.exists_representationSheaf_isogeny_of_isLisse ℓ (B := B) (X := W) (x := x) (F := _)
        hlisse
  refine ⟨n, ρ, hρ, ?_⟩
  intro y hB _ _ _ _ _ kbar _ _ _ p m _ _ hcard jw _
  obtain ⟨jw', hjw'⟩ := hstalk k U W g jg fW y hB kbar p m hcard
  have := finiteDimensional_of_compactification' (k := W.1.residueField y.1)
    (B.obj ((B.inclusion.map g).fiber y.1) hB) ((B.inclusion.map g).fiberToSpecResidueField y.1)
    kbar jw jw'
    (LAdicSheaf.inverseImage
      (ObjectProperty.homMk ((B.inclusion.map g).fiberι y.1) :
        B.obj ((B.inclusion.map g).fiber y.1) hB ⟶ U) G) (r : ℤ)
  have h1 := (charpoly_rationalStalkFrobenius_representationSheaf_eq B W x fW ρ hρ y).symm
  have h2 := (LAdicSheaf.charpoly_rationalStalkEnd_of_isogeny B W ℓ φ ψ M h₁ h₂
      (Stacks.Frobenius.frobeniusPointHom W.1 y.1)).symm
  have h3 := hjw' G r
  have h4 := LAdicSheaf.charpoly_rationalGeometricCompactlySupportedFrobenius_eq_of_compactification
    (k := W.1.residueField y.1) B ℓ ((B.inclusion.map g).fiberToSpecResidueField y.1) kbar p m
    hcard jw' jw (LAdicSheaf.inverseImage
      (ObjectProperty.homMk ((B.inclusion.map g).fiberι y.1) :
        B.obj ((B.inclusion.map g).fiber y.1) hB ⟶ U) G) (r : ℤ)
  exact h1.trans (h2.trans (h3.trans h4))

end Family

end DirichletWeylBound.CharSum
