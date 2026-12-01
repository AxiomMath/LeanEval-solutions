module

public import Mathlib
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.CompactlySupportedCohomologyUnbounded
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Duality.ExtensionTorsor
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Duality.LocallyConstantDevissage
public import StacksFrontier.AlgebraicGeometry.ProjPolyChart.Smooth
public import StacksFrontier.AlgebraicGeometry.Descent.EtaleLocal.Normal
public import StacksFrontier.AlgebraicGeometry.Curves.InseparableGenusChangeCurveDimension
public import StacksFrontier.AlgebraicGeometry.Curves.InseparableGenusChangeProjection

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 100000


/-!
# Hyperplane arrangements in general position and their quadratic Kummer sheaves

Data for the concentration theorem (`Arrangement/Concentration.lean`): a field `K`, linear forms
`ℓ₀, …, ℓ_r` on `K^{t+1}` any `≤ t+1` of which are linearly independent (and `r ≥ t`, so that the
complement `U` of the hyperplanes in `ℙ^t` is affine), odd exponents `e_i` with even sum, the open
subscheme `U ⊂ ℙ^t = Proj K[X₀,…,X_t]`, and the quadratic Kummer sheaf `L` of `∏ ℓ_i^{e_i}`
(the `(-1)`-eigensheaf of the double cover `y² = ∏ ℓ_i^{e_i} / ℓ₀^{∑ e_i}`).

The Kummer sheaf is characterised (`IsKummerSheaf`) by: `L` is the `(-1)`-part of a finite étale
double cover and does not extend to a lisse sheaf over the generic point of any hyperplane
`{ℓ_i = 0}`.  (Double covers tame along the arrangement correspond to `∏ ℓ_i^{a_i}`, `a_i ∈ {0,1}`,
with `∑ a_i` even, and "ramified along every `H_i`" forces `a = (1,…,1)`.)
-/

@[expose] public section

universe u

open CategoryTheory AlgebraicGeometry Stacks.EtaleCohomology

namespace ChowlaDraft

attribute [local instance] MvPolynomial.gradedAlgebra

namespace Arrangement

/-- The graded ring `K[X₀,…,X_t]` (total degree). -/
abbrev gradedPieces (K : Type u) [Field K] (t : ℕ) : ℕ → Submodule K (MvPolynomial (Fin (t + 1)) K) :=
  MvPolynomial.homogeneousSubmodule (Fin (t + 1)) K

/-- Projective `t`-space `ℙ^t_K = Proj K[X₀,…,X_t]`. -/
noncomputable abbrev ProjSpace (K : Type u) [Field K] (t : ℕ) : Scheme.{u} :=
  Proj (gradedPieces K t)

/-- The structure morphism `ℙ^t_K ⟶ Spec K`. -/
noncomputable def ProjSpace.toSpec (K : Type u) [Field K] (t : ℕ) :
    ProjSpace K t ⟶ Spec (.of K) :=
  Proj.toSpecZero (gradedPieces K t) ≫
    Spec.map (CommRingCat.ofHom (algebraMap K (gradedPieces K t 0)))

end Arrangement

/-- A system of `r + 1` linear forms on `K^{t+1}` in general position (any `≤ t+1` of them are
linearly independent), with `r ≥ t`, and exponents `e_i` which are odd and have even sum. -/
structure GenPosArrangement (K : Type u) [Field K] (t r : ℕ) where
  /-- coefficient vectors of the linear forms `ℓ_i` -/
  form : Fin (r + 1) → (Fin (t + 1) → K)
  genPos : ∀ s : Finset (Fin (r + 1)), s.card ≤ t + 1 → LinearIndependent K (fun i : s => form i)
  le_r : t ≤ r
  /-- the exponents `e_i` -/
  exponent : Fin (r + 1) → ℤ
  odd_exponent : ∀ i, Odd (exponent i)
  even_sum : Even (∑ i, exponent i)

namespace GenPosArrangement

variable {K : Type u} [Field K] {t r : ℕ} (A : GenPosArrangement K t r)

open Arrangement

/-- The linear form `ℓ_i = ∑_j form i j · X_j` as a homogeneous polynomial. -/
noncomputable def formPoly (i : Fin (r + 1)) : MvPolynomial (Fin (t + 1)) K :=
  ∑ j, MvPolynomial.C (A.form i j) * MvPolynomial.X j

/-- The open subscheme of `ℙ^t` where all the forms `ℓ_i` with `i ∈ s` are non-zero. -/
noncomputable def opensOf (s : Finset (Fin (r + 1))) : (ProjSpace K t).Opens :=
  Proj.basicOpen (gradedPieces K t) (∏ i ∈ s, A.formPoly i)

/-- `U = ℙ^t ∖ ⋃ {ℓ_i = 0}` as an open subset of `ℙ^t`. -/
noncomputable abbrev opens : (ProjSpace K t).Opens := A.opensOf Finset.univ

/-- The open subscheme `U`. -/
noncomputable abbrev U : Scheme.{u} := A.opens.toScheme

/-- `ℙ^t` minus all hyperplanes except the `i`-th (the largest open on which a tame double cover
ramified along `H_j`, `j ≠ i`, only can be defined). -/
noncomputable abbrev opensWithout (i : Fin (r + 1)) : (ProjSpace K t).Opens :=
  A.opensOf (Finset.univ.erase i)

lemma opens_le_opensWithout (i : Fin (r + 1)) : A.opens ≤ A.opensWithout i :=
  Proj.basicOpen_mono _ _ _ (Finset.prod_dvd_prod_of_subset _ _ _ (Finset.erase_subset _ _))

/-- The inclusion `U ⊂ ℙ^t`. -/
noncomputable abbrev ι : A.U ⟶ ProjSpace K t := A.opens.ι

/-- The structure morphism `U ⟶ Spec K`. -/
noncomputable abbrev toSpec : A.U ⟶ Spec (.of K) := A.ι ≫ ProjSpace.toSpec K t

instance : IsSeparated A.toSpec := by
  unfold toSpec ProjSpace.toSpec
  infer_instance

lemma formPoly_isHomogeneous (i : Fin (r + 1)) : (A.formPoly i).IsHomogeneous 1 := by
  unfold formPoly
  refine MvPolynomial.IsHomogeneous.sum _ _ _ fun j _ => ?_
  simpa using (MvPolynomial.isHomogeneous_C (Fin (t + 1)) (A.form i j)).mul
    (MvPolynomial.isHomogeneous_X K j)

lemma prod_formPoly_mem : ∏ i, A.formPoly i ∈ gradedPieces K t (r + 1) := by
  have := MvPolynomial.IsHomogeneous.prod Finset.univ A.formPoly (fun _ => 1)
    (fun i _ => A.formPoly_isHomogeneous i)
  simpa using this

/-- `U` is affine (the complement of the hypersurface `∏ ℓ_i = 0` of positive degree). -/
instance isAffine : IsAffine A.U := by
  let e := Proj.basicOpenIsoSpec (gradedPieces K t) _ A.prod_formPoly_mem (Nat.succ_pos r)
  exact @IsAffine.of_isIso _ _ e.hom (Iso.isIso_hom e) _

instance : LocallyOfFiniteType A.toSpec := by
  have h : RingHom.FiniteType (algebraMap K (gradedPieces K t 0)) := by
    refine RingHom.FiniteType.of_surjective _ ?_
    rintro ⟨x, hx⟩
    have hx' : x ∈ (1 : Submodule K (MvPolynomial (Fin (t + 1)) K)) := by
      simpa [gradedPieces] using hx
    obtain ⟨k, hk⟩ := Submodule.mem_one.1 hx'
    exact ⟨k, Subtype.ext hk⟩
  have : LocallyOfFiniteType (Spec.map (CommRingCat.ofHom (algebraMap K (gradedPieces K t 0)))) :=
    (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).2 h
  unfold toSpec ProjSpace.toSpec
  haveI : IsScalarTower K (gradedPieces K t 0) (MvPolynomial (Fin (t + 1)) K) :=
    ⟨fun a b c => by
      show (a • b) • c = a • (b • c)
      first
        | (rw [smul_assoc]; rfl)
        | (simp [Algebra.smul_def, mul_assoc]; rfl)
        | (simp [Submonoid.smul_def, smul_assoc])
        | (simp [mul_assoc, Algebra.smul_def])⟩
  haveI : Algebra.FiniteType (gradedPieces K t 0) (MvPolynomial (Fin (t + 1)) K) :=
    Algebra.FiniteType.of_restrictScalars_finiteType K _ _
  infer_instance

instance : QuasiCompact A.toSpec := by
  have := @instHasAffinePropertyQuasiCompactCompactSpaceCarrierCarrierCommRingCat.{u}
  exact (@HasAffineProperty.iff_of_isAffine _ _ this _ _ A.toSpec _).mpr (by infer_instance)

/-- The inclusion `U ⊂ U_i'`, `U_i' = ℙ^t ∖ ⋃_{j ≠ i} H_j`. -/
noncomputable abbrev incl (i : Fin (r + 1)) : A.U ⟶ (A.opensWithout i).toScheme :=
  Scheme.homOfLE _ (A.opens_le_opensWithout i)

/-- The generic point of `ℙ^t = Proj K[X₀,…,X_t]`: the zero ideal. -/
noncomputable def genericPt (K : Type u) [Field K] (t : ℕ) : ProjSpace K t :=
  ⟨⊥, by simpa using (inferInstance : (⊥ : Ideal (MvPolynomial (Fin (t + 1)) K)).IsPrime), by
    intro h
    have hx : (MvPolynomial.X 0 : MvPolynomial (Fin (t + 1)) K) ∈
        HomogeneousIdeal.irrelevant (gradedPieces K t) :=
      HomogeneousIdeal.mem_irrelevant_of_mem _ Nat.one_pos (by
        simpa using MvPolynomial.isHomogeneous_X K (0 : Fin (t + 1)))
    have := h hx
    have h0 : (MvPolynomial.X 0 : MvPolynomial (Fin (t + 1)) K) ∈ (⊥ : Ideal _) := this
    exact MvPolynomial.X_ne_zero (0 : Fin (t + 1)) (Ideal.mem_bot.1 h0)⟩

instance : Nonempty (ProjSpace K t) := ⟨genericPt K t⟩

/-- `ℙ^t` is smooth over `Spec K` (as a polynomial-model `Proj`). -/
instance : Smooth (Stacks.AlgebraicGeometry.ProjPolyChart.projToSpecCoeff K t) :=
  Stacks.AlgebraicGeometry.ProjPolyChart.smooth_projToSpecCoeff K t

/-- Projective space `ℙᵗ_K` is normal (it is smooth over the field `K`). -/
instance isNormal_projSpace : IsNormal (ProjSpace K t) :=
  haveI : IsNormal (Spec (CommRingCat.of K)) := isNormal_spec_of_isIntegrallyClosed K
  isNormal_of_smooth (Stacks.AlgebraicGeometry.ProjPolyChart.projToSpecCoeff K t)

instance : IrreducibleSpace (ProjSpace K t) :=
  irreducibleSpace_proj_of_isDomain (gradedPieces K t)

instance : IsIntegral (ProjSpace K t) := inferInstance

instance : IsLocallyNoetherian (ProjSpace K t) :=
  Stacks.Curves.InseparableGenus.isLocallyNoetherian_proj K t

lemma formPoly_ne_zero (i : Fin (r + 1)) : A.formPoly i ≠ 0 := by
  have h1 := A.genPos {i} (by simp)
  have h2 : A.form i ≠ 0 := by
    have := h1.ne_zero ⟨i, by simp⟩
    simpa using this
  obtain ⟨j, hj⟩ := Function.ne_iff.1 h2
  intro h
  have := congrArg (fun p : MvPolynomial _ K => p.coeff (Finsupp.single j 1)) h
  simp [formPoly, MvPolynomial.coeff_sum, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X',
    Finsupp.single_left_inj] at this
  exact hj this

lemma prod_formPoly_ne_zero (s : Finset (Fin (r + 1))) : ∏ i ∈ s, A.formPoly i ≠ 0 :=
  Finset.prod_ne_zero_iff.2 fun i _ => A.formPoly_ne_zero i

lemma nonempty_opensOf (s : Finset (Fin (r + 1))) : (A.opensOf s : Set (ProjSpace K t)).Nonempty :=
  ⟨genericPt K t, (Proj.mem_basicOpen _ _ _).2 (fun h => A.prod_formPoly_ne_zero s (Ideal.mem_bot.1 (show _ ∈ (⊥ : Ideal _) from h)))⟩

lemma nonempty_opensWithout (i : Fin (r + 1)) : Nonempty (A.opensWithout i) :=
  (A.nonempty_opensOf _).to_subtype

/-- `U_i'` is an integral scheme. -/
instance isIntegral_opensWithout (i : Fin (r + 1)) : IsIntegral (A.opensWithout i).toScheme := by
  haveI := A.nonempty_opensWithout i
  infer_instance

/-- `U_i'` is normal (open in `ℙ^t_K`). -/
instance isNormal_opensWithout (i : Fin (r + 1)) : IsNormal (A.opensWithout i).toScheme :=
  inferInstance

/-- `U_i'` is locally noetherian (open in `ℙ^t_K`). -/
instance isLocallyNoetherian_opensWithout (i : Fin (r + 1)) :
    IsLocallyNoetherian (A.opensWithout i).toScheme :=
  inferInstance

/-- `U ⊂ U_i'` is dense (`U` contains the generic point of `ℙ^t`, all the forms being non-zero). -/
lemma denseRange_incl (i : Fin (r + 1)) : DenseRange (A.incl i) := by
  haveI := A.nonempty_opensWithout i
  have hopen : IsOpen (Set.range (A.incl i)) := (A.incl i).isOpenEmbedding.isOpen_range
  have hne : (Set.range (A.incl i)).Nonempty := by
    obtain ⟨x, hx⟩ := A.nonempty_opensOf Finset.univ
    exact ⟨_, ⟨⟨x, hx⟩, rfl⟩⟩
  exact hopen.dense hne

end GenPosArrangement

end ChowlaDraft
