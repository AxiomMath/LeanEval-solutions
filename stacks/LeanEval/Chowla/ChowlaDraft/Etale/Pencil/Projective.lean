module

public import LeanEval.Chowla.ChowlaDraft.Etale.Pencil.Family
public import LeanEval.Chowla.ChowlaDraft.Etale.Pencil.ProjectiveChart

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 100000

/-!
# The standard compactification `ℙ^t_B` of the pencil (Sawin–Shusterman, §2)

We construct `standardPencilCompactification : PencilCompactification k f g t` with
`Xbar = ℙ^t_B = Proj k[c₁, c₂][x₀, …, x_t]`, `e = Iso.refl`, `π` the structure map of `Proj`.
The only geometric input is the chart statement `exists_chart_openImmersion`: the affine family
`Spec k[c][h][1/N]` is the open `D₊(x₀ · N^h) ⊂ ℙ^t_B`.  Together with its two algebraic ingredients
(homogeneity of `N^h` and `N^h(1, h) = N(h)`) it yields the compactification.
-/

@[expose] public noncomputable section

open Polynomial CategoryTheory AlgebraicGeometry

namespace ChowlaDraft.Pencil

universe u

variable (k : Type u) [Field k] (f g : k[X]) (t : ℕ)

/-- The homogenized norm form is homogeneous of degree `deg g`. -/
lemma pencilNormHom_isHomogeneous :
    (pencilNormHom k f g t).IsHomogeneous g.natDegree := by
  unfold pencilNormHom
  rw [Matrix.det_apply]
  refine MvPolynomial.IsHomogeneous.sum _ _ _ fun σ _ => ?_
  have hent : ∀ i j : Fin g.natDegree, MvPolynomial.IsHomogeneous
      (MvPolynomial.X 0 * MvPolynomial.C
        (((pencilBaseElt k f t * Polynomial.X ^ (j : ℕ)) %ₘ
          (g.map (algebraMap k (BaseRing k)))).coeff i) +
      ∑ l : Fin t, MvPolynomial.X l.succ * MvPolynomial.C
        ((Polynomial.X ^ ((l : ℕ) + j) %ₘ (g.map (algebraMap k (BaseRing k)))).coeff i)
        : MvPolynomial (Fin (t + 1)) (BaseRing k)) 1 := by
    intro i j
    refine MvPolynomial.IsHomogeneous.add ?_ (MvPolynomial.IsHomogeneous.sum _ _ _ fun l _ => ?_)
    · simpa using (MvPolynomial.isHomogeneous_X _ _).mul (MvPolynomial.isHomogeneous_C _ _)
    · simpa using (MvPolynomial.isHomogeneous_X _ _).mul (MvPolynomial.isHomogeneous_C _ _)
  have hp := MvPolynomial.IsHomogeneous.prod (Finset.univ : Finset (Fin g.natDegree)) _
    (fun _ => 1) fun i _ => hent (σ i) i
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at hp
  rw [Units.smul_def, zsmul_eq_mul]
  have hc : (((σ.sign : ℤˣ) : ℤ) : MvPolynomial (Fin (t + 1)) (BaseRing k)) =
      MvPolynomial.C (((σ.sign : ℤˣ) : ℤ) : BaseRing k) := by simp
  rw [hc]
  simpa only [zero_add, Matrix.of_apply] using (MvPolynomial.isHomogeneous_C _ _).mul hp

/-- **(c)** Dehomogenization: setting `x₀ = 1`, `x_{i+1} = h_i` in `N^h` gives `N`. -/
lemma pencilNormHom_dehomogenize :
    MvPolynomial.aeval (R := BaseRing k) (S₁ := FibreRing k t)
      (Fin.cons 1 (fun i : Fin t => MvPolynomial.X i)) (pencilNormHom k f g t) =
      pencilNorm k f g t := by
  rw [pencilNormHom, pencilNorm, ChowlaAndTwinPrimeOverFqT.intervalNormPoly,
    AlgHom.map_det]
  have hn : (g.map (algebraMap k (BaseRing k))).natDegree = g.natDegree :=
    Polynomial.natDegree_map _
  rw [hn]
  refine congrArg Matrix.det (Matrix.ext fun i j => ?_)
  simp [ChowlaAndTwinPrimeOverFqT.intervalNormMatrix, Fin.cons_succ]

/-- The structure map `ℙ^t_B → B`. -/
def projectiveSpaceπ : projectiveSpace k t ⟶ pencilBase k :=
  Proj.toSpecZero (projGrading k t) ≫
    Spec.map (CommRingCat.ofHom (algebraMap (BaseRing k) (projGrading k t 0)))

instance : IsOpenImmersion (chartAffine k t) := by
  haveI : IsIso (CommRingCat.ofHom (chartEquiv (BaseRing k) t).toRingHom) :=
    (ConcreteCategory.isIso_iff_bijective _).2 (chartEquiv (BaseRing k) t).bijective
  unfold chartAffine
  infer_instance

/-- The chart `D₊(x₀)` lies over `B` via the structure map of `FibreRing`. -/
lemma chartAffine_comp_π : chartAffine k t ≫ (Proj.toSpecZero (projGrading k t) ≫
      Spec.map (CommRingCat.ofHom (algebraMap (BaseRing k) (projGrading k t 0)))) =
    Spec.map (CommRingCat.ofHom (algebraMap (BaseRing k) (FibreRing k t))) := by
  unfold chartAffine
  rw [Category.assoc, Proj.awayι_toSpecZero_assoc]
  rw [← Spec.map_comp, ← Spec.map_comp]
  refine congrArg Spec.map ?_
  refine CommRingCat.hom_ext (RingHom.ext fun r => ?_)
  simp only [CommRingCat.hom_comp, CommRingCat.hom_ofHom, RingHom.comp_apply]
  have h2 := chartEquiv_coefficient (BaseRing k) t r
  have h1 : algebraMap (BaseRing k) (projGrading k t 0) r = zeroEmb (BaseRing k) t r := rfl
  rw [h1]
  exact h2

instance : IsOpenImmersion (chartJ k f g t) := by
  haveI : IsOpenImmersion
      (Spec.map (CommRingCat.ofHom (algebraMap (FibreRing k t) (AffineRing k f g t)))) :=
    IsOpenImmersion.of_isLocalization (pencilNorm k f g t)
  unfold chartJ
  infer_instance

lemma chartJ_comp_π : chartJ k f g t ≫ projectiveSpaceπ k t = pencilProj k f g t := by
  unfold chartJ pencilProj
  unfold projectiveSpaceπ
  rw [Category.assoc, chartAffine_comp_π, ← Spec.map_comp]
  refine congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext fun r => ?_))
  exact (IsScalarTower.algebraMap_apply (BaseRing k) (FibreRing k t) (AffineRing k f g t) r).symm

lemma chartJ_opensRange : (chartJ k f g t).opensRange =
    Proj.basicOpen (projGrading k t) (MvPolynomial.X 0 * pencilNormHom k f g t) := by
  have hX0 : (MvPolynomial.X 0 : MvPolynomial (Fin (t + 1)) (BaseRing k)) ∈ projGrading k t 1 :=
    X_zero_mem_gr _ _
  have hNh : pencilNormHom k f g t ∈ projGrading k t g.natDegree :=
    (MvPolynomial.mem_homogeneousSubmodule _ _).2 (pencilNormHom_isHomogeneous k f g t)
  have hg' := SetLike.mul_mem_graded hX0 hNh
  let ψ := chartEquiv (BaseRing k) t
  let awi := Proj.awayι (projGrading k t) (MvPolynomial.X 0) hX0 one_pos
  let sL : Spec (CommRingCat.of (AffineRing k f g t)) ⟶ Spec (CommRingCat.of (FibreRing k t)) :=
    Spec.map (CommRingCat.ofHom (algebraMap (FibreRing k t) (AffineRing k f g t)))
  let sψ : Spec (CommRingCat.of (FibreRing k t)) ⟶
      Spec (CommRingCat.of (HomogeneousLocalization.Away (projGrading k t) (MvPolynomial.X 0))) :=
    Spec.map (CommRingCat.ofHom ψ.toRingHom)
  haveI : IsIso (CommRingCat.ofHom ψ.toRingHom) :=
    (ConcreteCategory.isIso_iff_bijective _).2 ψ.bijective
  haveI : IsOpenImmersion sL := IsOpenImmersion.of_isLocalization (pencilNorm k f g t)
  haveI : IsOpenImmersion (sψ ≫ awi) := inferInstance
  have hψe : ψ (HomogeneousLocalization.Away.isLocalizationElem hX0 hg') = pencilNorm k f g t := by
    have := chartEquiv_mk (BaseRing k) t (1 + g.natDegree) ((MvPolynomial.X 0 * pencilNormHom k f g t) ^ 1)
      (by simpa using hg')
    refine this.trans ?_
    rw [pow_one, map_mul, ← pencilNormHom_dehomogenize k f g t, dehom_eq_aeval]
    simp [dehom, dehomCoord]
  have hpre : awi ⁻¹ᵁ Proj.basicOpen (projGrading k t) (MvPolynomial.X 0 * pencilNormHom k f g t) =
      PrimeSpectrum.basicOpen (HomogeneousLocalization.Away.isLocalizationElem hX0 hg') :=
    Proj.awayι_preimage_basicOpen _ hX0 one_pos hg' (by omega)
  have hKpre : (sψ ≫ awi) ⁻¹ᵁ Proj.basicOpen (projGrading k t)
      (MvPolynomial.X 0 * pencilNormHom k f g t) = PrimeSpectrum.basicOpen (pencilNorm k f g t) := by
    rw [Scheme.Hom.comp_preimage, hpre, ← hψe]
    ext p
    exact Iff.rfl
  have hL : sL.opensRange = PrimeSpectrum.basicOpen (pencilNorm k f g t) :=
    Scheme.Hom.opensRange_localizationAway (R := CommRingCat.of (FibreRing k t)) (pencilNorm k f g t)
  change (sL ≫ sψ ≫ awi).opensRange = _
  rw [Scheme.Hom.opensRange_comp, hL, ← hKpre, Scheme.Hom.image_preimage_eq_opensRange_inf,
    Scheme.Hom.opensRange_comp_of_isIso, Proj.opensRange_awayι, Proj.basicOpen_mul]
  exact inf_eq_right.2 inf_le_left

/-- The affine family `Spec k[c][h][1/N]` is the open subscheme `D₊(x₀ · N^h)` of `ℙ^t_B`
(via `h_i = x_{i+1}/x₀`), compatibly with the maps to `B`. -/
lemma exists_chart_openImmersion :
    ∃ (j : pencilAffine k f g t ⟶ projectiveSpace k t) (_ : IsOpenImmersion j),
      j ≫ projectiveSpaceπ k t = pencilProj k f g t ∧
      j.opensRange = Proj.basicOpen (projGrading k t) (MvPolynomial.X 0 * pencilNormHom k f g t) :=
  ⟨chartJ k f g t, inferInstance, chartJ_comp_π k f g t, chartJ_opensRange k f g t⟩

/-- **The standard compactification** `ℙ^t_B` of the pencil. -/
def standardPencilCompactification : PencilCompactification k f g t :=
  { Xbar := projectiveSpace k t
    π := projectiveSpaceπ k t
    j := chartJ k f g t
    isOpenImmersion := inferInstance
    comm := chartJ_comp_π k f g t
    e := Iso.refl _
    e_comm := by simp only [Iso.refl_hom, Category.id_comp]; rfl
    j_chart := by simp
    range_j := by simpa using chartJ_opensRange k f g t }

end ChowlaDraft.Pencil
