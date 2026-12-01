module

public import LeanEval.Chowla.ChowlaDraft.Etale.Pencil.Projective
public import LeanEval.Chowla.ChowlaDraft.Etale.Pencil.ProjectiveChartAt

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 100000

/-!
# The standard charts `D₊(x_i) ≅ Spec B[y_j : j ≠ i]` of `ℙ^t_B`

Generalisation of `chartAffine` (the chart `i = 0`) to all `i`.
-/

@[expose] public noncomputable section

open Polynomial CategoryTheory AlgebraicGeometry

namespace ChowlaDraft.Pencil

universe u

variable (k : Type u) [Field k] (t : ℕ) (i : Fin (t + 1))

/-- The coordinate ring `B[y_j : j ≠ i]` of the chart `D₊(x_i)`. -/
abbrev ChartPoly := MvPolynomial {j : Fin (t + 1) // j ≠ i} (BaseRing k)

/-- **The affine chart** `D₊(x_i) = Spec B[y_j : j ≠ i] ⊂ ℙ^t_B` (`y_j = x_j / x_i`). -/
def chartAffineAt : Spec (CommRingCat.of (ChartPoly k t i)) ⟶ Proj (projGrading k t) :=
  Spec.map (CommRingCat.ofHom (chartEquivAt (BaseRing k) t i).toRingHom) ≫
    Proj.awayι (projGrading k t) (MvPolynomial.X i) (X_mem_gr _ _ i) one_pos

instance : IsOpenImmersion (chartAffineAt k t i) := by
  haveI : IsIso (CommRingCat.ofHom (chartEquivAt (BaseRing k) t i).toRingHom) :=
    (ConcreteCategory.isIso_iff_bijective _).2 (chartEquivAt (BaseRing k) t i).bijective
  unfold chartAffineAt
  infer_instance

lemma chartAffineAt_comp_π : chartAffineAt k t i ≫ projectiveSpaceπ k t =
    Spec.map (CommRingCat.ofHom (algebraMap (BaseRing k) (ChartPoly k t i))) := by
  unfold chartAffineAt projectiveSpaceπ
  rw [Category.assoc, Proj.awayι_toSpecZero_assoc]
  rw [← Spec.map_comp, ← Spec.map_comp]
  refine congrArg Spec.map ?_
  refine CommRingCat.hom_ext (RingHom.ext fun r => ?_)
  simp only [CommRingCat.hom_comp, CommRingCat.hom_ofHom, RingHom.comp_apply]
  have h2 := chartEquivAt_coefficient (BaseRing k) t i r
  have h1 : algebraMap (BaseRing k) (projGrading k t 0) r = zeroEmb (BaseRing k) t r := rfl
  rw [h1]
  exact h2

lemma chartAffineAt_opensRange :
    (chartAffineAt k t i).opensRange = Proj.basicOpen (projGrading k t) (MvPolynomial.X i) := by
  haveI : IsIso (CommRingCat.ofHom (chartEquivAt (BaseRing k) t i).toRingHom) :=
    (ConcreteCategory.isIso_iff_bijective _).2 (chartEquivAt (BaseRing k) t i).bijective
  unfold chartAffineAt
  rw [Scheme.Hom.opensRange_comp_of_isIso, Proj.opensRange_awayι]

/-- In the chart `D₊(x_i)`, the open `D₊(a)` (`a` homogeneous of positive degree) is `D(a(x_i := 1))`. -/
lemma chartAffineAt_preimage_basicOpen {m : ℕ} (hm : 0 < m) {a : MvPolynomial (Fin (t + 1)) (BaseRing k)}
    (ha : a ∈ projGrading k t m) :
    chartAffineAt k t i ⁻¹ᵁ Proj.basicOpen (projGrading k t) a =
      PrimeSpectrum.basicOpen (dehomAt (BaseRing k) t i a) := by
  have hX : (MvPolynomial.X i : MvPolynomial (Fin (t + 1)) (BaseRing k)) ∈ projGrading k t 1 :=
    X_mem_gr _ _ i
  let ψ := chartEquivAt (BaseRing k) t i
  haveI : IsIso (CommRingCat.ofHom ψ.toRingHom) :=
    (ConcreteCategory.isIso_iff_bijective _).2 ψ.bijective
  have hψe : ψ (HomogeneousLocalization.Away.isLocalizationElem hX ha) = dehomAt (BaseRing k) t i a := by
    have := chartEquivAt_mk (BaseRing k) t i m (a ^ 1) (by simpa using ha)
    exact this.trans (by rw [pow_one])
  have hpre := Proj.awayι_preimage_basicOpen (projGrading k t) hX one_pos ha hm
  unfold chartAffineAt
  rw [Scheme.Hom.comp_preimage, hpre, ← hψe]
  ext p
  exact Iff.rfl

end ChowlaDraft.Pencil
