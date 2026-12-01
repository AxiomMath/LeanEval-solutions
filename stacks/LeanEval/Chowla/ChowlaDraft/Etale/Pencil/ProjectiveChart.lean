module

public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.RingTheory.GradedAlgebra.HomogeneousLocalization

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 100000

/-!
# The standard affine chart of projective space, algebraically

For a commutative ring `R`, the degree-zero localization `R[x₀, …, x_t]_{(x₀)}` of the polynomial ring
graded by total degree is isomorphic to `R[h₁, …, h_t]` via `x_{i+1}/x₀ ↦ h_i`
(`ChowlaDraft.Pencil.chartEquiv`).

Adapted from an earlier `PolynomialProjectiveChart` file, with the index type `Option (Fin t)` replaced by `Fin (t + 1)`.
-/

@[expose] public noncomputable section

open HomogeneousLocalization

namespace ChowlaDraft.Pencil

section Chart

variable {R S : Type*} [CommRing R] [CommRing S]

/-- Homogeneous polynomials scale by their actual degree over any commutative ring. -/
theorem homogeneous_eval_scale' {ι : Type*} {p : MvPolynomial ι R} {n : ℕ}
    (hp : p.IsHomogeneous n) (f : R →+* S) (g : ι → S) (c : S) :
    MvPolynomial.eval₂ f (fun i => c * g i) p = c ^ n * MvPolynomial.eval₂ f g p := by
  classical
  simp only [MvPolynomial.eval₂_eq, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro d hd
  simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  rw [← hp.degree_eq_sum_deg_support hd]
  ring

variable (R) (t : ℕ)

/-- The dehomogenization coordinates `x₀ ↦ 1`, `x_{i+1} ↦ h_i`. -/
def dehomCoord : Fin (t + 1) → MvPolynomial (Fin t) R := Fin.cons 1 MvPolynomial.X

/-- Dehomogenization: `x₀ ↦ 1`, `x_{i+1} ↦ h_i`. -/
def dehom : MvPolynomial (Fin (t + 1)) R →+* MvPolynomial (Fin t) R :=
  MvPolynomial.eval₂Hom MvPolynomial.C (dehomCoord R t)

/-- `dehom` written as an `aeval` with the substitution `x₀ ↦ 1`, `x_{i+1} ↦ hᵢ`. -/
theorem dehom_eq_aeval (p : MvPolynomial (Fin (t + 1)) R) :
    dehom R t p = MvPolynomial.aeval (R := R) (S₁ := MvPolynomial (Fin t) R)
      (Fin.cons 1 (fun i : Fin t => MvPolynomial.X i)) p := rfl

local instance : GradedAlgebra (MvPolynomial.homogeneousSubmodule (Fin (t + 1)) R) :=
  MvPolynomial.gradedAlgebra

/-- The grading of `R[x₀, …, x_t]` by total degree. -/
abbrev gr := MvPolynomial.homogeneousSubmodule (Fin (t + 1)) R

/-- The degree-zero localization `R[x₀, …, x_t]_{(x₀)}`: the coordinate ring of the standard chart `D₊(x₀)` of `ℙ^t_R`. -/
abbrev ChartRing := HomogeneousLocalization.Away (gr R t) (MvPolynomial.X 0)
/-- The full (ungraded) localization `R[x₀, …, x_t][1/x₀]`. -/
abbrev FullLoc := Localization.Away (MvPolynomial.X 0 : MvPolynomial (Fin (t + 1)) R)

/-- `x₀` is homogeneous of degree one. -/
theorem X_zero_mem_gr : (MvPolynomial.X 0 : MvPolynomial (Fin (t + 1)) R) ∈ gr R t 1 :=
  MvPolynomial.isHomogeneous_X _ _

/-- Constants as elements of the degree-zero part. -/
def zeroEmb : R →+* gr R t 0 where
  toFun r := ⟨MvPolynomial.C r, MvPolynomial.isHomogeneous_C _ _⟩
  map_one' := Subtype.ext (map_one MvPolynomial.C)
  map_zero' := Subtype.ext (map_zero MvPolynomial.C)
  map_add' _ _ := Subtype.ext (map_add MvPolynomial.C _ _)
  map_mul' _ _ := Subtype.ext (map_mul MvPolynomial.C _ _)

/-- Dehomogenization extended to the localization at `x₀` (`x₀ ↦ 1` is invertible). -/
def fullDehom : FullLoc R t →+* MvPolynomial (Fin t) R :=
  IsLocalization.Away.lift (MvPolynomial.X 0) (g := dehom R t) (by
    simp [dehom, dehomCoord])

/-- The ring map `R[x₀, …, x_t]_{(x₀)} → R[h₁, …, h_t]`, `x_{i+1}/x₀ ↦ hᵢ`; the forward direction of `chartEquiv`. -/
def chartToAffine : ChartRing R t →+* MvPolynomial (Fin t) R :=
  (fullDehom R t).comp (algebraMap (ChartRing R t) (FullLoc R t))

/-- `fullDehom` on a fraction `p / x₀ⁿ` is the dehomogenization of `p`. -/
theorem fullDehom_mk (n : ℕ) (p : MvPolynomial (Fin (t + 1)) R) :
    fullDehom R t (Localization.mk p ⟨MvPolynomial.X 0 ^ n, ⟨n, rfl⟩⟩) = dehom R t p := by
  rw [fullDehom, Localization.mk_eq_mk', IsLocalization.Away.lift]
  apply (IsLocalization.lift_mk'_spec _ _ _ _).mpr
  simp [dehom, dehomCoord]

/-- `chartToAffine` of the class of `p / x₀ⁿ` (with `p` homogeneous of degree `n`) is the dehomogenization of `p`. -/
theorem chartToAffine_mk' (n : ℕ) (p : MvPolynomial (Fin (t + 1)) R) (hp : p ∈ gr R t n) :
    chartToAffine R t (Away.mk (gr R t) (X_zero_mem_gr R t) n p (by simpa using hp)) =
      dehom R t p :=
  fullDehom_mk R t n p

/-- The structure map `R → R[x₀, …, x_t]_{(x₀)}`. -/
def chartCoefficient : R →+* ChartRing R t :=
  (fromZeroRingHom (gr R t) (Submonoid.powers (MvPolynomial.X 0))).comp (zeroEmb R t)

/-- The coordinate `x_{i+1}/x₀` of the chart. -/
def chartCoordinate (i : Fin t) : ChartRing R t :=
  Away.mk (gr R t) (X_zero_mem_gr R t) 1 (MvPolynomial.X i.succ)
    (by simpa using (MvPolynomial.isHomogeneous_X (R := R) i.succ))

/-- The ring map `R[h₁, …, h_t] → R[x₀, …, x_t]_{(x₀)}`, `hᵢ ↦ x_{i+1}/x₀`; the inverse direction of `chartEquiv`. -/
def affineToChart : MvPolynomial (Fin t) R →+* ChartRing R t :=
  MvPolynomial.eval₂Hom (chartCoefficient R t) (chartCoordinate R t)

/-- `chartToAffine` is the identity on constants. -/
theorem chartToAffine_coefficient (r : R) :
    chartToAffine R t (chartCoefficient R t r) = MvPolynomial.C r := by
  change fullDehom R t (Localization.mk (MvPolynomial.C r) 1) = _
  rw [Localization.mk_one_eq_algebraMap, fullDehom, IsLocalization.Away.lift_eq]
  simp [dehom]

/-- `chartToAffine` sends the coordinate `x_{i+1}/x₀` to `hᵢ`. -/
theorem chartToAffine_coordinate (i : Fin t) :
    chartToAffine R t (chartCoordinate R t i) = MvPolynomial.X i :=
  (chartToAffine_mk' R t 1 (MvPolynomial.X i.succ) (MvPolynomial.isHomogeneous_X _ _)).trans
    (by simp [dehom, dehomCoord])

/-- `chartToAffine ∘ affineToChart = id`. -/
theorem chartToAffine_affineToChart (p : MvPolynomial (Fin t) R) :
    chartToAffine R t (affineToChart R t p) = p := by
  have h : (chartToAffine R t).comp (affineToChart R t) = RingHom.id _ := by
    apply MvPolynomial.ringHom_ext
    · intro r
      simp [affineToChart, chartToAffine_coefficient]
    · intro i
      simp [affineToChart, chartToAffine_coordinate]
  exact RingHom.congr_fun h p

/-- The element `1 / x₀` of the full localization. -/
def inverseCoordinate : FullLoc R t :=
  Localization.mk 1 ⟨MvPolynomial.X 0, ⟨1, pow_one _⟩⟩

/-- `(1/x₀) · x₀ = 1` in the full localization. -/
theorem inverseCoordinate_mul : inverseCoordinate R t *
    algebraMap (MvPolynomial (Fin (t + 1)) R) (FullLoc R t) (MvPolynomial.X 0) = 1 := by
  rw [inverseCoordinate, ← Localization.mk_one_eq_algebraMap, Localization.mk_mul]
  simpa using (Localization.mk_self (⟨MvPolynomial.X 0, ⟨1, pow_one _⟩⟩ :
    Submonoid.powers (MvPolynomial.X 0 : MvPolynomial (Fin (t + 1)) R)))

/-- `affineToChart` on a constant, viewed in the full localization. -/
theorem affineToChart_val_C (r : R) :
    (affineToChart R t (MvPolynomial.C r)).val =
      algebraMap (MvPolynomial (Fin (t + 1)) R) (FullLoc R t) (MvPolynomial.C r) := by
  simp only [affineToChart, MvPolynomial.eval₂Hom_C]
  rfl

/-- `affineToChart` on `hᵢ`, viewed in the full localization, is `xᵢ₊₁ / x₀`. -/
theorem affineToChart_val_X (i : Fin t) :
    (affineToChart R t (MvPolynomial.X i)).val =
      inverseCoordinate R t *
        algebraMap (MvPolynomial (Fin (t + 1)) R) (FullLoc R t) (MvPolynomial.X i.succ) := by
  simp only [affineToChart, MvPolynomial.eval₂Hom_X', chartCoordinate, Away.val_mk]
  rw [inverseCoordinate, ← Localization.mk_one_eq_algebraMap, Localization.mk_mul]
  simp

/-- Compatibility of `affineToChart` with dehomogenization, computed in the full localization. -/
theorem affineToChart_dehom_val (p : MvPolynomial (Fin (t + 1)) R) :
    (affineToChart R t (dehom R t p)).val =
      MvPolynomial.eval₂ (algebraMap R (FullLoc R t))
        (fun i => inverseCoordinate R t *
          algebraMap (MvPolynomial (Fin (t + 1)) R) (FullLoc R t) (MvPolynomial.X i)) p := by
  have h : ((algebraMap (ChartRing R t) (FullLoc R t)).comp
      (affineToChart R t)).comp (dehom R t) =
      MvPolynomial.eval₂Hom (algebraMap R (FullLoc R t))
        (fun i => inverseCoordinate R t *
          algebraMap (MvPolynomial (Fin (t + 1)) R) (FullLoc R t) (MvPolynomial.X i)) := by
    apply MvPolynomial.ringHom_ext
    · intro r
      simp only [RingHom.comp_apply, dehom, MvPolynomial.eval₂Hom_C,
        HomogeneousLocalization.algebraMap_apply]
      rw [affineToChart_val_C]
      rfl
    · intro i
      simp only [RingHom.comp_apply, dehom, MvPolynomial.eval₂Hom_X',
        HomogeneousLocalization.algebraMap_apply]
      refine Fin.cases ?_ (fun i => ?_) i
      · change (affineToChart R t 1).val = _
        rw [map_one, HomogeneousLocalization.val_one, inverseCoordinate_mul]
      · simpa [dehomCoord] using affineToChart_val_X R t i
  exact RingHom.congr_fun h p

/-- `affineToChart ∘ chartToAffine = id`. -/
theorem affineToChart_chartToAffine (x : ChartRing R t) :
    affineToChart R t (chartToAffine R t x) = x := by
  obtain ⟨n, p, hp, rfl⟩ := Away.mk_surjective (gr R t) (X_zero_mem_gr R t) x
  have hp' : p.IsHomogeneous n := by simpa using hp
  apply HomogeneousLocalization.val_injective
  rw [chartToAffine_mk' R t n p hp', affineToChart_dehom_val]
  rw [homogeneous_eval_scale' hp']
  have he : MvPolynomial.eval₂ (algebraMap R (FullLoc R t))
      (fun i => algebraMap (MvPolynomial (Fin (t + 1)) R) (FullLoc R t) (MvPolynomial.X i)) p =
      algebraMap (MvPolynomial (Fin (t + 1)) R) (FullLoc R t) p := by
    have h := MvPolynomial.eval₂_comp_left
      (algebraMap (MvPolynomial (Fin (t + 1)) R) (FullLoc R t)) MvPolynomial.C MvPolynomial.X p
    rw [MvPolynomial.eval₂_eta] at h
    exact h.symm
  rw [he]
  change inverseCoordinate R t ^ n * algebraMap (MvPolynomial (Fin (t + 1)) R) (FullLoc R t) p =
    Localization.mk p ⟨MvPolynomial.X 0 ^ n, _⟩
  rw [inverseCoordinate, Localization.mk_pow, ← Localization.mk_one_eq_algebraMap,
    Localization.mk_mul]
  simp only [one_pow, one_mul, mul_one]
  congr 1

/-- **The standard chart**: `R[x₀, …, x_t]_{(x₀)} ≃+* R[h₁, …, h_t]`, `x_{i+1}/x₀ ↔ h_i`. -/
def chartEquiv : ChartRing R t ≃+* MvPolynomial (Fin t) R where
  toFun := chartToAffine R t
  invFun := affineToChart R t
  left_inv := affineToChart_chartToAffine R t
  right_inv := chartToAffine_affineToChart R t
  map_mul' := map_mul _
  map_add' := map_add _

/-- `chartEquiv` on the class of `p / x₀ⁿ` is the dehomogenization of `p`. -/
theorem chartEquiv_mk (n : ℕ) (p : MvPolynomial (Fin (t + 1)) R) (hp : p ∈ gr R t n) :
    chartEquiv R t (Away.mk (gr R t) (X_zero_mem_gr R t) n p (by simpa using hp)) =
      dehom R t p :=
  chartToAffine_mk' R t n p hp

/-- `chartEquiv` is the identity on constants. -/
theorem chartEquiv_coefficient (r : R) :
    chartEquiv R t (fromZeroRingHom (gr R t) (Submonoid.powers (MvPolynomial.X 0)) (zeroEmb R t r)) =
      MvPolynomial.C r :=
  chartToAffine_coefficient R t r

end Chart

end ChowlaDraft.Pencil
