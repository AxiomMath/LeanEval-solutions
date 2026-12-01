module

public import LeanEval.Chowla.ChowlaDraft.Etale.Pencil.ProjectiveChart

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 100000

/-!
# The standard affine charts `D₊(x_i)` of projective space, algebraically

Generalisation of `ChowlaDraft.Pencil.chartEquiv` (the chart `i = 0`) to an arbitrary index `i`:
`R[x₀, …, x_t]_{(x_i)} ≃+* R[y_j : j ≠ i]`, `x_j / x_i ↔ y_j` (`chartEquivAt`).
-/

@[expose] public noncomputable section

open HomogeneousLocalization

namespace ChowlaDraft.Pencil

section ChartAt

variable (R : Type*) [CommRing R] (t : ℕ) (i : Fin (t + 1))

local instance : GradedAlgebra (MvPolynomial.homogeneousSubmodule (Fin (t + 1)) R) :=
  MvPolynomial.gradedAlgebra

/-- The coordinate ring of the chart `D₊(x_i)`. -/
abbrev ChartRingAt := HomogeneousLocalization.Away (gr R t) (MvPolynomial.X i)
/-- The full localisation at `x_i`. -/
abbrev FullLocAt := Localization.Away (MvPolynomial.X i : MvPolynomial (Fin (t + 1)) R)

/-- Each variable `xᵢ` is homogeneous of degree one. -/
theorem X_mem_gr (i : Fin (t + 1)) : (MvPolynomial.X i : MvPolynomial (Fin (t + 1)) R) ∈ gr R t 1 :=
  MvPolynomial.isHomogeneous_X _ _

/-- Dehomogenisation coordinates `x_i ↦ 1`, `x_j ↦ y_j`. -/
def dehomCoordAt : Fin (t + 1) → MvPolynomial {j : Fin (t + 1) // j ≠ i} R :=
  fun j => if h : j = i then 1 else MvPolynomial.X ⟨j, h⟩

/-- Dehomogenisation `x_i ↦ 1`. -/
def dehomAt : MvPolynomial (Fin (t + 1)) R →+* MvPolynomial {j : Fin (t + 1) // j ≠ i} R :=
  MvPolynomial.eval₂Hom MvPolynomial.C (dehomCoordAt R t i)

/-- Dehomogenization sends `xᵢ` to `1`. -/
theorem dehomAt_X_self : dehomAt R t i (MvPolynomial.X i) = 1 := by
  simp [dehomAt, dehomCoordAt]

/-- Dehomogenization sends `xⱼ` (`j ≠ i`) to the variable `yⱼ`. -/
theorem dehomAt_X_ne (j : {j : Fin (t + 1) // j ≠ i}) :
    dehomAt R t i (MvPolynomial.X j.1) = MvPolynomial.X j := by
  simp [dehomAt, dehomCoordAt, j.2]

/-- Dehomogenization extended to the localization at `xᵢ`. -/
def fullDehomAt : FullLocAt R t i →+* MvPolynomial {j : Fin (t + 1) // j ≠ i} R :=
  IsLocalization.Away.lift (MvPolynomial.X i) (g := dehomAt R t i) (by
    simp [dehomAt_X_self])

/-- The ring map `R[x₀, …, x_t]_{(xᵢ)} → R[yⱼ : j ≠ i]`, `xⱼ/xᵢ ↦ yⱼ`; the forward direction of `chartEquivAt`. -/
def chartToAffineAt : ChartRingAt R t i →+* MvPolynomial {j : Fin (t + 1) // j ≠ i} R :=
  (fullDehomAt R t i).comp (algebraMap (ChartRingAt R t i) (FullLocAt R t i))

/-- `fullDehomAt` on a fraction `p / xᵢⁿ` is the dehomogenization of `p`. -/
theorem fullDehomAt_mk (n : ℕ) (p : MvPolynomial (Fin (t + 1)) R) :
    fullDehomAt R t i (Localization.mk p ⟨MvPolynomial.X i ^ n, ⟨n, rfl⟩⟩) = dehomAt R t i p := by
  rw [fullDehomAt, Localization.mk_eq_mk', IsLocalization.Away.lift]
  apply (IsLocalization.lift_mk'_spec _ _ _ _).mpr
  simp [dehomAt_X_self]

/-- `chartToAffineAt` of the class of `p / xᵢⁿ` (`p` homogeneous of degree `n`) is the dehomogenization of `p`. -/
theorem chartToAffineAt_mk' (n : ℕ) (p : MvPolynomial (Fin (t + 1)) R) (hp : p ∈ gr R t n) :
    chartToAffineAt R t i (Away.mk (gr R t) (X_mem_gr R t i) n p (by simpa using hp)) =
      dehomAt R t i p :=
  fullDehomAt_mk R t i n p

/-- The structure map `R → R[x₀, …, x_t]_{(xᵢ)}`. -/
def chartCoefficientAt : R →+* ChartRingAt R t i :=
  (fromZeroRingHom (gr R t) (Submonoid.powers (MvPolynomial.X i))).comp (zeroEmb R t)

/-- The coordinate `xⱼ/xᵢ` of the chart `D₊(xᵢ)`. -/
def chartCoordinateAt (j : {j : Fin (t + 1) // j ≠ i}) : ChartRingAt R t i :=
  Away.mk (gr R t) (X_mem_gr R t i) 1 (MvPolynomial.X j.1)
    (by simpa using (MvPolynomial.isHomogeneous_X (R := R) j.1))

/-- The ring map `R[yⱼ : j ≠ i] → R[x₀, …, x_t]_{(xᵢ)}`, `yⱼ ↦ xⱼ/xᵢ`; the inverse direction of `chartEquivAt`. -/
def affineToChartAt : MvPolynomial {j : Fin (t + 1) // j ≠ i} R →+* ChartRingAt R t i :=
  MvPolynomial.eval₂Hom (chartCoefficientAt R t i) (chartCoordinateAt R t i)

/-- `chartToAffineAt` is the identity on constants. -/
theorem chartToAffineAt_coefficient (r : R) :
    chartToAffineAt R t i (chartCoefficientAt R t i r) = MvPolynomial.C r := by
  change fullDehomAt R t i (Localization.mk (MvPolynomial.C r) 1) = _
  rw [Localization.mk_one_eq_algebraMap, fullDehomAt, IsLocalization.Away.lift_eq]
  simp [dehomAt]

/-- `chartToAffineAt` sends `xⱼ/xᵢ` to `yⱼ`. -/
theorem chartToAffineAt_coordinate (j : {j : Fin (t + 1) // j ≠ i}) :
    chartToAffineAt R t i (chartCoordinateAt R t i j) = MvPolynomial.X j :=
  (chartToAffineAt_mk' R t i 1 (MvPolynomial.X j.1) (MvPolynomial.isHomogeneous_X _ _)).trans
    (dehomAt_X_ne R t i j)

/-- `chartToAffineAt ∘ affineToChartAt = id`. -/
theorem chartToAffineAt_affineToChartAt (p : MvPolynomial {j : Fin (t + 1) // j ≠ i} R) :
    chartToAffineAt R t i (affineToChartAt R t i p) = p := by
  have h : (chartToAffineAt R t i).comp (affineToChartAt R t i) = RingHom.id _ := by
    apply MvPolynomial.ringHom_ext
    · intro r
      simp [affineToChartAt, chartToAffineAt_coefficient]
    · intro j
      simp [affineToChartAt, chartToAffineAt_coordinate]
  exact RingHom.congr_fun h p

/-- The element `1 / xᵢ` of the full localization. -/
def inverseCoordinateAt : FullLocAt R t i :=
  Localization.mk 1 ⟨MvPolynomial.X i, ⟨1, pow_one _⟩⟩

/-- `(1/xᵢ) · xᵢ = 1` in the full localization. -/
theorem inverseCoordinateAt_mul : inverseCoordinateAt R t i *
    algebraMap (MvPolynomial (Fin (t + 1)) R) (FullLocAt R t i) (MvPolynomial.X i) = 1 := by
  rw [inverseCoordinateAt, ← Localization.mk_one_eq_algebraMap, Localization.mk_mul]
  simpa using (Localization.mk_self (⟨MvPolynomial.X i, ⟨1, pow_one _⟩⟩ :
    Submonoid.powers (MvPolynomial.X i : MvPolynomial (Fin (t + 1)) R)))

/-- `affineToChartAt` on a constant, viewed in the full localization. -/
theorem affineToChartAt_val_C (r : R) :
    (affineToChartAt R t i (MvPolynomial.C r)).val =
      algebraMap (MvPolynomial (Fin (t + 1)) R) (FullLocAt R t i) (MvPolynomial.C r) := by
  simp only [affineToChartAt, MvPolynomial.eval₂Hom_C]
  rfl

/-- `affineToChartAt` on `yⱼ`, viewed in the full localization, is `xⱼ / xᵢ`. -/
theorem affineToChartAt_val_X (j : {j : Fin (t + 1) // j ≠ i}) :
    (affineToChartAt R t i (MvPolynomial.X j)).val =
      inverseCoordinateAt R t i *
        algebraMap (MvPolynomial (Fin (t + 1)) R) (FullLocAt R t i) (MvPolynomial.X j.1) := by
  simp only [affineToChartAt, MvPolynomial.eval₂Hom_X', chartCoordinateAt, Away.val_mk]
  rw [inverseCoordinateAt, ← Localization.mk_one_eq_algebraMap, Localization.mk_mul]
  simp

/-- Compatibility of `affineToChartAt` with dehomogenization, computed in the full localization. -/
theorem affineToChartAt_dehomAt_val (p : MvPolynomial (Fin (t + 1)) R) :
    (affineToChartAt R t i (dehomAt R t i p)).val =
      MvPolynomial.eval₂ (algebraMap R (FullLocAt R t i))
        (fun j => inverseCoordinateAt R t i *
          algebraMap (MvPolynomial (Fin (t + 1)) R) (FullLocAt R t i) (MvPolynomial.X j)) p := by
  have h : ((algebraMap (ChartRingAt R t i) (FullLocAt R t i)).comp
      (affineToChartAt R t i)).comp (dehomAt R t i) =
      MvPolynomial.eval₂Hom (algebraMap R (FullLocAt R t i))
        (fun j => inverseCoordinateAt R t i *
          algebraMap (MvPolynomial (Fin (t + 1)) R) (FullLocAt R t i) (MvPolynomial.X j)) := by
    apply MvPolynomial.ringHom_ext
    · intro r
      simp only [RingHom.comp_apply, dehomAt, MvPolynomial.eval₂Hom_C,
        HomogeneousLocalization.algebraMap_apply]
      rw [affineToChartAt_val_C]
      rfl
    · intro j
      simp only [RingHom.comp_apply, dehomAt, MvPolynomial.eval₂Hom_X',
        HomogeneousLocalization.algebraMap_apply]
      by_cases hj : j = i
      · subst hj
        have h1 : dehomCoordAt R t j j = 1 := by simp [dehomCoordAt]
        rw [h1, map_one, HomogeneousLocalization.val_one, inverseCoordinateAt_mul]
      · simpa [dehomCoordAt, hj] using affineToChartAt_val_X R t i ⟨j, hj⟩
  exact RingHom.congr_fun h p

/-- `affineToChartAt ∘ chartToAffineAt = id`. -/
theorem affineToChartAt_chartToAffineAt (x : ChartRingAt R t i) :
    affineToChartAt R t i (chartToAffineAt R t i x) = x := by
  obtain ⟨n, p, hp, rfl⟩ := Away.mk_surjective (gr R t) (X_mem_gr R t i) x
  have hp' : p.IsHomogeneous n := by simpa using hp
  apply HomogeneousLocalization.val_injective
  rw [chartToAffineAt_mk' R t i n p hp', affineToChartAt_dehomAt_val]
  rw [homogeneous_eval_scale' hp']
  have he : MvPolynomial.eval₂ (algebraMap R (FullLocAt R t i))
      (fun j => algebraMap (MvPolynomial (Fin (t + 1)) R) (FullLocAt R t i) (MvPolynomial.X j)) p =
      algebraMap (MvPolynomial (Fin (t + 1)) R) (FullLocAt R t i) p := by
    have h := MvPolynomial.eval₂_comp_left
      (algebraMap (MvPolynomial (Fin (t + 1)) R) (FullLocAt R t i)) MvPolynomial.C MvPolynomial.X p
    rw [MvPolynomial.eval₂_eta] at h
    exact h.symm
  rw [he]
  change inverseCoordinateAt R t i ^ n * algebraMap (MvPolynomial (Fin (t + 1)) R) (FullLocAt R t i) p =
    Localization.mk p ⟨MvPolynomial.X i ^ n, _⟩
  rw [inverseCoordinateAt, Localization.mk_pow, ← Localization.mk_one_eq_algebraMap,
    Localization.mk_mul]
  simp only [one_pow, one_mul, mul_one]
  congr 1

/-- **The standard chart `D₊(x_i)`**: `R[x₀, …, x_t]_{(x_i)} ≃+* R[y_j : j ≠ i]`, `x_j/x_i ↔ y_j`. -/
def chartEquivAt : ChartRingAt R t i ≃+* MvPolynomial {j : Fin (t + 1) // j ≠ i} R where
  toFun := chartToAffineAt R t i
  invFun := affineToChartAt R t i
  left_inv := affineToChartAt_chartToAffineAt R t i
  right_inv := chartToAffineAt_affineToChartAt R t i
  map_mul' := map_mul _
  map_add' := map_add _

/-- `chartEquivAt` on the class of `p / xᵢⁿ` is the dehomogenization of `p`. -/
theorem chartEquivAt_mk (n : ℕ) (p : MvPolynomial (Fin (t + 1)) R) (hp : p ∈ gr R t n) :
    chartEquivAt R t i (Away.mk (gr R t) (X_mem_gr R t i) n p (by simpa using hp)) =
      dehomAt R t i p :=
  chartToAffineAt_mk' R t i n p hp

/-- `chartEquivAt` is the identity on constants. -/
theorem chartEquivAt_coefficient (r : R) :
    chartEquivAt R t i (fromZeroRingHom (gr R t) (Submonoid.powers (MvPolynomial.X i)) (zeroEmb R t r)) =
      MvPolynomial.C r :=
  chartToAffineAt_coefficient R t i r

end ChartAt

end ChowlaDraft.Pencil
