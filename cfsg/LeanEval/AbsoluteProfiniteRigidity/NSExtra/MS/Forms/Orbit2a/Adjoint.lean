module

public import LeanEval.AbsoluteProfiniteRigidity.NSExtra.MS.Forms.OrbitDefs

/-!
# O2a: the adjoint involution of a nondegenerate form

Blueprint node: O2a of `BLUEPRINT-MSForms.md` §3 (`ctr2a_orbits_sesq`, `ctr2a_orbits_quad`;
the adjoint involution `*` on the centre of the commutant is the first step of the isotypic
decomposition argument).

For a nondegenerate `σ`-sesquilinear form `B` on `ι → K` (`σ` bijective) every matrix `X` has a
unique adjoint `X'` with `B (X u) v = B u (X' v)` (`exists_adjoint`, via the Gram matrix `gram B`).
The adjoint preserves the commutant of a group of isometries (`IsAdj.mem_commutant`) and its centre
(`exists_adjoint_commCenter`, for `B` alternating or hermitian, i.e. `ε`-symmetric: `SymmData`).
Shared by the sesquilinear and quadratic kinds of `ctr2a_class_*`; for a quadratic form one uses
its polar form (`isomQ_le_isomGL_polar`, `symmData_polar`).

## References

* M. Aschbacher, *On the maximal subgroups of the finite classical groups*, Invent. Math. 76
  (1984); P. Kleidman, M. Liebeck, *The subgroup structure of the finite classical groups*,
  Chapter 4 (adjoint/asymmetry of forms; the adjoint involution of a form).
* N. Nikolov, D. Segal, *On finitely generated profinite groups, I*, Ann. of Math. 165 (2007).
-/

@[expose] public section

namespace NikolovSegal.MS.Forms

open Matrix NikolovSegal.KeyThm.T1.ClassNum

variable {ι : Type} [Fintype ι] [DecidableEq ι] {K : Type} [Field K]

/-- The Gram matrix of a sesquilinear form on `ι → K`. -/
noncomputable def gram {σ : K →+* K} (B : (ι → K) →ₗ[K] (ι → K) →ₛₗ[σ] K) : Matrix ι ι K :=
  fun i j => B (Pi.single i 1) (Pi.single j 1)

/-- Matrix formula for a `σ`-sesquilinear form on `ι → K`: `B u v = u ⬝ᵥ (gram B *ᵥ σ ∘ v)`. -/
theorem sesq_eq_gram {σ : K →+* K} (B : (ι → K) →ₗ[K] (ι → K) →ₛₗ[σ] K) (u v : ι → K) :
    B u v = u ⬝ᵥ (gram B *ᵥ fun j => σ (v j)) := by
  have hu : u = ∑ i, u i • (Pi.single i (1 : K) : ι → K) := by
    ext k; simp [Finset.sum_apply, Pi.single_apply]
  have hv : v = ∑ j, v j • (Pi.single j (1 : K) : ι → K) := by
    ext k; simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hu, hv]
  simp only [map_sum, LinearMap.sum_apply, map_smulₛₗ, LinearMap.smul_apply, smul_eq_mul,
    dotProduct, Matrix.mulVec, gram, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simp only [RingHom.id_apply]
  ring

/-- The Gram matrix of a form that is nondegenerate on `⊤` has nonzero determinant. -/
theorem gram_det_ne_zero {σ : K →+* K} {B : (ι → K) →ₗ[K] (ι → K) →ₛₗ[σ] K}
    (hnd : NondegOn B ⊤) : (gram B).det ≠ 0 := by
  intro h0
  obtain ⟨u, hu, hu0⟩ := Matrix.exists_vecMul_eq_zero_iff.2 h0
  refine hu (hnd u trivial fun w _ => ?_)
  rw [sesq_eq_gram, Matrix.dotProduct_mulVec, hu0]; simp

/-- For a nondegenerate sesquilinear form with injective `σ`, a vector `w` with `B u w = 0` for all
`u` is zero (nondegeneracy on the right). -/
theorem right_nondeg {σ : K →+* K} {B : (ι → K) →ₗ[K] (ι → K) →ₛₗ[σ] K}
    (hnd : NondegOn B ⊤) (hσ : Function.Injective σ) {w : ι → K} (hw : ∀ u, B u w = 0) :
    w = 0 := by
  have hdet := gram_det_ne_zero hnd
  have h1 : gram B *ᵥ (fun j => σ (w j)) = 0 := by
    ext i
    have := hw (Pi.single i 1)
    rw [sesq_eq_gram] at this
    simpa [dotProduct, Pi.single_apply] using this
  have h2 : (fun j => σ (w j)) = 0 := by
    have hu : IsUnit (gram B).det := isUnit_iff_ne_zero.2 hdet
    have := Matrix.eq_zero_of_mulVec_eq_zero hdet h1
    exact this
  ext j
  exact hσ (by simpa using congrFun h2 j)

/-- Existence of the adjoint. -/
theorem exists_adjoint {σ : K →+* K} {B : (ι → K) →ₗ[K] (ι → K) →ₛₗ[σ] K}
    (hnd : NondegOn B ⊤) (hσ : Function.Bijective σ) (X : Matrix ι ι K) :
    ∃ X' : Matrix ι ι K, ∀ u v, B (X *ᵥ u) v = B u (X' *ᵥ v) := by
  set G := gram B
  have hdet : IsUnit G.det := isUnit_iff_ne_zero.2 (gram_det_ne_zero hnd)
  let e := RingEquiv.ofBijective σ hσ
  refine ⟨((G⁻¹ * Xᵀ * G).map e.symm), fun u v => ?_⟩
  rw [sesq_eq_gram, sesq_eq_gram]
  have hmap : ((G⁻¹ * Xᵀ * G).map e.symm).map σ = G⁻¹ * Xᵀ * G := by
    ext i j; exact e.apply_symm_apply _
  have hv : (fun j => σ (((G⁻¹ * Xᵀ * G).map e.symm *ᵥ v) j)) =
      (G⁻¹ * Xᵀ * G) *ᵥ fun j => σ (v j) := by
    funext i
    rw [RingHom.map_mulVec σ _ _ i, hmap]; rfl
  have hG : G * (G⁻¹ * Xᵀ * G) = Xᵀ * G := by
    rw [← mul_assoc, ← mul_assoc, Matrix.mul_nonsing_inv G hdet, one_mul]
  rw [hv, Matrix.mulVec_mulVec, hG, ← Matrix.mulVec_mulVec]
  conv_rhs => rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]

/-- `X'` is an adjoint of `X` with respect to `B`. -/
def IsAdj {σ : K →+* K} (B : (ι → K) →ₗ[K] (ι → K) →ₛₗ[σ] K) (X X' : Matrix ι ι K) : Prop :=
  ∀ u v, B (X *ᵥ u) v = B u (X' *ᵥ v)

/-- `ε`-symmetry data: `B v u = ε σ(B u v)`, `σ` an involution and `ε σ(ε) = 1`. -/
structure SymmData {σ : K →+* K} (B : (ι → K) →ₗ[K] (ι → K) →ₛₗ[σ] K) (ε : K) : Prop where
  symm : ∀ u v, B v u = ε * σ (B u v)
  invol : ∀ x, σ (σ x) = x
  eps : ε * σ ε = 1

/-- An alternating form is `ε`-symmetric with `ε = -1`, a hermitian form with `ε = 1`. -/
theorem IsAltOrHerm.symmData {σ : K →+* K} {B : (ι → K) →ₗ[K] (ι → K) →ₛₗ[σ] K}
    (hB : IsAltOrHerm σ B) : ∃ ε, SymmData B ε := by
  rcases hB with ⟨hσ, hu⟩ | ⟨-, hi, hh⟩
  · refine ⟨-1, fun u v => ?_, fun x => by simp [hσ], by simp [hσ]⟩
    have := hu (u + v)
    simp only [map_add, LinearMap.add_apply, hu, zero_add, add_zero] at this
    simp only [hσ, RingHom.id_apply]
    linear_combination this
  · exact ⟨1, fun u v => by simp [hh u v], hi, by simp⟩

/-- `B` is `ε`-symmetric for some `ε` (alternating, hermitian or symmetric). -/
def IsSymmForm {σ : K →+* K} (B : (ι → K) →ₗ[K] (ι → K) →ₛₗ[σ] K) : Prop := ∃ ε, SymmData B ε

/-- An alternating or hermitian form is `ε`-symmetric for some `ε`. -/
theorem IsAltOrHerm.isSymmForm {σ : K →+* K} {B : (ι → K) →ₗ[K] (ι → K) →ₛₗ[σ] K}
    (hB : IsAltOrHerm σ B) : IsSymmForm B := hB.symmData

/-- For an `ε`-symmetric form, adjointness is symmetric: if `X'` is an adjoint of `X` then `X` is an
adjoint of `X'`. -/
theorem IsAdj.symm {σ : K →+* K} {B : (ι → K) →ₗ[K] (ι → K) →ₛₗ[σ] K} {ε : K}
    (hs : SymmData B ε) {X X' : Matrix ι ι K} (h : IsAdj B X X') : IsAdj B X' X := by
  intro u v
  rw [hs.symm v (X' *ᵥ u), ← h v u, hs.symm u (X *ᵥ v), map_mul, hs.invol]
  linear_combination (B u (X *ᵥ v)) * hs.eps

/-- General fact: for `h : GL ι K`, `h *ᵥ (h⁻¹ *ᵥ a) = a`. -/
theorem gl_mulVec_inv_mulVec (h : GL ι K) (a : ι → K) :
    (h : Matrix ι ι K) *ᵥ ((h⁻¹ : GL ι K) *ᵥ a) = a := by
  rw [Matrix.mulVec_mulVec, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.one_mulVec]

/-- General fact: for `h : GL ι K`, `h⁻¹ *ᵥ (h *ᵥ a) = a`. -/
theorem gl_inv_mulVec_mulVec (h : GL ι K) (a : ι → K) :
    (h⁻¹ : GL ι K) *ᵥ ((h : Matrix ι ι K) *ᵥ a) = a := by
  rw [Matrix.mulVec_mulVec, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.one_mulVec]

/-- The adjoint of an element of the commutant of a group of isometries lies in the commutant. -/
theorem IsAdj.mem_commutant {σ : K →+* K} {B : (ι → K) →ₗ[K] (ι → K) →ₛₗ[σ] K}
    (hnd : NondegOn B ⊤) (hσ : Function.Injective σ) {H : Subgroup (GL ι K)} (hH : H ≤ isomGL B)
    {Y Y' : Matrix ι ι K} (hY : Y ∈ commutant H) (hadj : IsAdj B Y Y') : Y' ∈ commutant H := by
  intro h hh
  apply Matrix.toLin'.injective
  apply LinearMap.ext
  intro v
  simp only [Matrix.toLin'_apply]
  have hg : (h⁻¹ : GL ι K) ∈ H := H.inv_mem hh
  have hcomm : ∀ x, Y *ᵥ ((h⁻¹ : GL ι K) *ᵥ x) = (h⁻¹ : GL ι K) *ᵥ (Y *ᵥ x) := by
    intro x
    have := hY _ hg
    rw [Matrix.mulVec_mulVec, this, Matrix.mulVec_mulVec]
  have key : ∀ u, B u ((Y' * (h : Matrix ι ι K)) *ᵥ v) = B u (((h : Matrix ι ι K) * Y') *ᵥ v) := by
    intro u
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← hadj]
    have h1 := hH hh
    calc B (Y *ᵥ u) ((h : Matrix ι ι K) *ᵥ v)
        = B ((h : Matrix ι ι K) *ᵥ ((h⁻¹ : GL ι K) *ᵥ (Y *ᵥ u))) ((h : Matrix ι ι K) *ᵥ v) := by
          rw [gl_mulVec_inv_mulVec]
      _ = B ((h⁻¹ : GL ι K) *ᵥ (Y *ᵥ u)) v := h1 _ _
      _ = B (Y *ᵥ ((h⁻¹ : GL ι K) *ᵥ u)) v := by rw [hcomm]
      _ = B ((h⁻¹ : GL ι K) *ᵥ u) (Y' *ᵥ v) := hadj _ _
      _ = B ((h : Matrix ι ι K) *ᵥ ((h⁻¹ : GL ι K) *ᵥ u)) ((h : Matrix ι ι K) *ᵥ (Y' *ᵥ v)) :=
          (h1 _ _).symm
      _ = B u ((h : Matrix ι ι K) *ᵥ (Y' *ᵥ v)) := by rw [gl_mulVec_inv_mulVec]
  have := right_nondeg hnd hσ (w := (Y' * (h : Matrix ι ι K)) *ᵥ v - ((h : Matrix ι ι K) * Y') *ᵥ v)
    fun u => by rw [map_sub, key, sub_self]
  exact sub_eq_zero.1 this

/-- **The centre of the commutant of a group of isometries is stable under the adjoint.** -/
theorem exists_adjoint_commCenter {σ : K →+* K} {B : (ι → K) →ₗ[K] (ι → K) →ₛₗ[σ] K} {ε : K}
    (hs : SymmData B ε) (hnd : NondegOn B ⊤) (hσ : Function.Bijective σ)
    {H : Subgroup (GL ι K)} (hH : H ≤ isomGL B) {X : Matrix ι ι K} (hX : X ∈ commCenter H) :
    ∃ X' ∈ commCenter H, IsAdj B X X' := by
  obtain ⟨X', hX'⟩ := exists_adjoint hnd hσ X
  refine ⟨X', ⟨IsAdj.mem_commutant hnd hσ.1 hH hX.1 hX', fun Y hY => ?_⟩, hX'⟩
  obtain ⟨Y', hY'⟩ := exists_adjoint hnd hσ Y
  have hY'c : Y' ∈ commutant H := IsAdj.mem_commutant hnd hσ.1 hH hY hY'
  have hXY' : X * Y' = Y' * X := hX.2 Y' hY'c
  apply Matrix.toLin'.injective
  apply LinearMap.ext
  intro v
  simp only [Matrix.toLin'_apply]
  have key : ∀ u, B u ((X' * Y) *ᵥ v) = B u ((Y * X') *ᵥ v) := by
    intro u
    have hYs : IsAdj B Y' Y := IsAdj.symm hs hY'
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    calc B u (X' *ᵥ (Y *ᵥ v)) = B (X *ᵥ u) (Y *ᵥ v) := (hX' _ _).symm
      _ = B (Y' *ᵥ (X *ᵥ u)) v := (hYs _ _).symm
      _ = B (X *ᵥ (Y' *ᵥ u)) v := by
          rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← hXY']
      _ = B (Y' *ᵥ u) (X' *ᵥ v) := hX' _ _
      _ = B u (Y *ᵥ (X' *ᵥ v)) := hYs _ _
  have := right_nondeg hnd hσ.1 (w := (X' * Y) *ᵥ v - (Y * X') *ᵥ v)
    fun u => by rw [map_sub, key, sub_self]
  exact sub_eq_zero.1 this

/-- Isometries of a quadratic form are isometries of its polar form. -/
theorem isomQ_le_isomGL_polar (Q : QuadraticForm K (ι → K)) :
    isomQ Q ≤ isomGL (QuadraticMap.polarBilin Q) := by
  intro g hg u v
  simp only [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar]
  have := hg (u + v)
  rw [Matrix.mulVec_add] at this
  rw [this, hg u, hg v]

/-- The polar form of a quadratic form is symmetric. -/
theorem symmData_polar (Q : QuadraticForm K (ι → K)) :
    SymmData (QuadraticMap.polarBilin Q) 1 where
  symm u v := by simp [QuadraticMap.polar_comm]
  invol _ := rfl
  eps := by simp

end NikolovSegal.MS.Forms
