module

public import LeanEval.AbsoluteProfiniteRigidity.NSExtra.MS.Forms.Orbit2c.Transport
public import LeanEval.AbsoluteProfiniteRigidity.NSExtra.MS.Forms.OrbitDefs
public import LeanEval.AbsoluteProfiniteRigidity.NSExtra.ClassicalForms.FormsWitt

/-!
# O2c, characteristic 2: the core of the quadratic class bound

BLUEPRINT-MSForms.md §3, node O2c, quadratic version (`std_quad_class_bound_char_two`).
Auxiliary results for `std_quad_class_bound_char_two` (see `Quad.lean` for the proof plan): fibres
`w ↦ Q'(e_a ⊗ w)` of a quadratic form on `K^m ⊗ K^k`, the `ℓ²` description of quadratic forms with
equal polar forms in characteristic 2, and the fact that for a fixed polar Gram matrix `P ⊗ Q`
any three forms with `NoFixedFunctional` contain two that are `N(stdAlg)`-equivalent.

## Main definitions
* `NoFixedFunctional Q Z`: no nonzero linear functional is fixed by all isometries of `Q`
  commuting with `Z`.
* `embedAt a`, `fibre Q' a`: the embedding `w ↦ e_a ⊗ w` and the fibre quadratic form.
* `QuadRel Q Q'`: `Q` is `Q'` twisted by an element of `N(stdAlg m k)`.

## Main results
* `exists_sqrt_linear`: in characteristic 2 an additive `D` with `D (c v) = c² D v` is `ℓ²`.
* `fibre_eq_smul`: fibres of `Q'` are proportional to the fibre at `a₀`.
* `exists_quadRel_three`, `exists_two_reps_fixed_gram`: for fixed polar Gram `P ⊗ Q`, at most two
  `QuadRel`-classes.
* `std_quad_class_bound_char_two_core`: the `≤ 8` class bound on the standard model.
-/

@[expose] public section

namespace NikolovSegal.MS.Forms

open Matrix Kronecker

variable {K : Type} [Field K] [Fintype K]

/-- No nonzero linear functional is invariant under all isometries of `Q` that commute with `Z`. -/
def NoFixedFunctional {S : Type} [Fintype S] [DecidableEq S] (Q : QuadraticForm K (S → K))
    (Z : Subalgebra K (Matrix S S K)) : Prop :=
  ∀ f : (S → K) →ₗ[K] K,
    (∀ x : GL S K, x ∈ isomQ Q → (∀ z ∈ Z, z * (x : Matrix S S K) = (x : Matrix S S K) * z) →
      ∀ v, f ((x : Matrix S S K) *ᵥ v) = f v) → f = 0

/-- Every linear automorphism of `ι → K` is given by a matrix in `GL ι K`. -/
theorem exists_GL_of_linearEquiv {ι : Type} [Fintype ι] [DecidableEq ι]
    (g : (ι → K) ≃ₗ[K] (ι → K)) :
    ∃ h : GL ι K, ∀ v, (h : Matrix ι ι K) *ᵥ v = g v := by
  refine ⟨⟨LinearMap.toMatrix' g.toLinearMap, LinearMap.toMatrix' g.symm.toLinearMap, ?_, ?_⟩, ?_⟩
  · rw [← LinearMap.toMatrix'_comp]
    convert LinearMap.toMatrix'_id (R := K) (n := ι)
    ext v; simp
  · rw [← LinearMap.toMatrix'_comp]
    convert LinearMap.toMatrix'_id (R := K) (n := ι)
    ext v; simp
  · intro v
    simp [LinearMap.toMatrix'_mulVec]

/-! ### Characteristic 2 -/

/-- General fact: in a field of characteristic 2, `x * x = y * y` implies `x = y` (Frobenius is
injective). -/
theorem mul_self_injective_of_two_eq_zero (h2 : (2 : K) = 0) {x y : K} (h : x * x = y * y) :
    x = y := by
  have : (x - y) * (x - y) = 0 := by linear_combination h + (y * y - x * y) * h2
  exact sub_eq_zero.1 (mul_self_eq_zero.1 this)

/-- In characteristic 2 over a finite field, an additive `D` with `D (c v) = c² D v` is the square
of a linear functional. -/
theorem exists_sqrt_linear (h2 : (2 : K) = 0) {V : Type*} [AddCommGroup V] [Module K V]
    (D : V → K) (hadd : ∀ u v, D (u + v) = D u + D v)
    (hsmul : ∀ (c : K) v, D (c • v) = c * c * D v) :
    ∃ ℓ : V →ₗ[K] K, ∀ v, D v = ℓ v * ℓ v := by
  have hinj : Function.Injective (fun x : K => x * x) := fun x y h =>
    mul_self_injective_of_two_eq_zero h2 h
  obtain ⟨s, hs⟩ := Function.Surjective.hasRightInverse (Finite.surjective_of_injective hinj)
  have hs' : ∀ y, s y * s y = y := fun y => hs y
  refine ⟨{ toFun := fun v => s (D v), map_add' := ?_, map_smul' := ?_ },
    fun v => (hs' _).symm⟩
  · intro u v
    apply mul_self_injective_of_two_eq_zero h2
    rw [hs', hadd]
    linear_combination (-1) * hs' (D u) + (-1) * hs' (D v) + (-(s (D u) * s (D v))) * h2
  · intro c v
    apply mul_self_injective_of_two_eq_zero h2
    simp only [RingHom.id_apply, smul_eq_mul]
    rw [hs', hsmul]
    linear_combination (-(c * c)) * hs' (D v)

/-! ### Fibres -/

variable {m k : ℕ}

/-- The embedding `w ↦ e_a ⊗ w`. -/
def embedAt (a : Fin m) : (Fin k → K) →ₗ[K] (Fin m × Fin k → K) where
  toFun w := fun p => if p.1 = a then w p.2 else 0
  map_add' u v := by ext p; by_cases h : p.1 = a <;> simp [h]
  map_smul' c v := by ext p; by_cases h : p.1 = a <;> simp [h]

/-- `embedAt a w (p, c) = w c` if `p = a` and `0` otherwise. -/
theorem embedAt_apply (a : Fin m) (w : Fin k → K) (p : Fin m × Fin k) :
    embedAt a w p = if p.1 = a then w p.2 else 0 := rfl

/-- General fact: every `v : Fin m × Fin k → K` is the sum of its fibres `∑ a, embedAt a (v (a, ·))`. -/
theorem sum_embedAt (v : Fin m × Fin k → K) :
    ∑ a, embedAt a (fun c => v (a, c)) = v := by
  ext ⟨b, c⟩
  simp [Finset.sum_apply, embedAt_apply]

/-- `(1 ⊗ C)` acts fibrewise: its `a`-th fibre is `C` applied to the `a`-th fibre of `v`. -/
theorem kronOne_mulVec_apply (C : Matrix (Fin k) (Fin k) K) (v : Fin m × Fin k → K) (a : Fin m)
    (c : Fin k) :
    (((1 : Matrix (Fin m) (Fin m) K) ⊗ₖ C) *ᵥ v) (a, c) = (C *ᵥ fun c' => v (a, c')) c := by
  simp [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.kroneckerMap_apply,
    Matrix.one_apply]

/-- `(1 ⊗ C) (e_a ⊗ w) = e_a ⊗ (C w)`. -/
theorem kronOne_mulVec_embedAt (C : Matrix (Fin k) (Fin k) K) (a : Fin m) (w : Fin k → K) :
    ((1 : Matrix (Fin m) (Fin m) K) ⊗ₖ C) *ᵥ embedAt a w = embedAt a (C *ᵥ w) := by
  ext ⟨b, c⟩
  rw [kronOne_mulVec_apply, embedAt_apply]
  by_cases h : b = a
  · subst h; simp [embedAt_apply]
  · simp [h, Matrix.mulVec, dotProduct, embedAt_apply]

/-- `(e_a ⊗ w) ⬝ᵥ ((P ⊗ Q) (e_{a'} ⊗ w')) = P a a' · (w ⬝ᵥ Q w')`. -/
theorem dot_kron_embedAt (P : Matrix (Fin m) (Fin m) K) (Q : Matrix (Fin k) (Fin k) K)
    (a a' : Fin m) (w w' : Fin k → K) :
    embedAt a w ⬝ᵥ ((P ⊗ₖ Q) *ᵥ embedAt a' w') = P a a' * (w ⬝ᵥ (Q *ᵥ w')) := by
  simp only [dotProduct, Matrix.mulVec, Fintype.sum_prod_type, embedAt_apply,
    Matrix.kroneckerMap_apply]
  simp [Finset.mul_sum, Finset.sum_mul, mul_assoc, mul_left_comm, mul_comm]

/-- The fibre `w ↦ Q'(e_a ⊗ w)`. -/
def fibre (Q' : QuadraticForm K (Fin m × Fin k → K)) (a : Fin m) : QuadraticForm K (Fin k → K) :=
  Q'.comp (embedAt a)

/-- `fibre Q' a w = Q' (e_a ⊗ w)`. -/
theorem fibre_apply (Q' : QuadraticForm K (Fin m × Fin k → K)) (a : Fin m) (w : Fin k → K) :
    fibre Q' a w = Q' (embedAt a w) := rfl

/-- The polar form of a quadratic form on `K^ι` is `u ⬝ᵥ (G v)` for the Gram matrix `G` of its polar
bilinear form. -/
theorem polar_apply_gram {ι : Type} [Fintype ι] [DecidableEq ι] (Q' : QuadraticForm K (ι → K))
    (u v : ι → K) : QuadraticMap.polar Q' u v = u ⬝ᵥ (gram (QuadraticMap.polarBilin Q') *ᵥ v) := by
  have := sesq_eq_gram (QuadraticMap.polarBilin Q') u v
  simpa [QuadraticMap.polarBilin_apply_apply] using this

/-- If the polar Gram matrix of `Q'` is `P ⊗ Q`, the polar form of the fibre at `a` is `P a a · (w ⬝ᵥ
Q w')`. -/
theorem polar_fibre {Q' : QuadraticForm K (Fin m × Fin k → K)} {P : Matrix (Fin m) (Fin m) K}
    {Q : Matrix (Fin k) (Fin k) K} (hg : gram (QuadraticMap.polarBilin Q') = P ⊗ₖ Q)
    (a : Fin m) (w w' : Fin k → K) :
    QuadraticMap.polar (fibre Q' a) w w' = P a a * (w ⬝ᵥ (Q *ᵥ w')) := by
  have h1 : QuadraticMap.polar (fibre Q' a) w w' = QuadraticMap.polar Q' (embedAt a w) (embedAt a w') := by
    simp only [QuadraticMap.polar, fibre_apply, map_add]
  rw [h1, polar_apply_gram, hg, dot_kron_embedAt]

/-- If `1 ⊗ C` is an isometry of `Q'`, each fibre is `C`-invariant: `fibre Q' a (C w) = fibre Q' a w`. -/
theorem fibre_kronOne {Q' : QuadraticForm K (Fin m × Fin k → K)} {C : Matrix (Fin k) (Fin k) K}
    (hiso : ∀ v, Q' (((1 : Matrix (Fin m) (Fin m) K) ⊗ₖ C) *ᵥ v) = Q' v) (a : Fin m)
    (w : Fin k → K) : fibre Q' a (C *ᵥ w) = fibre Q' a w := by
  rw [fibre_apply, fibre_apply, ← kronOne_mulVec_embedAt, hiso]

/-- A functional invariant under the `C` with `1 ⊗ C` an isometry vanishes. -/
theorem eq_zero_of_noFixedFunctional (hm : 0 < m) {Q' : QuadraticForm K (Fin m × Fin k → K)}
    (hN : NoFixedFunctional Q' (stdAlg m k)) (a : Fin m) (ℓ : (Fin k → K) →ₗ[K] K)
    (hinv : ∀ C : Matrix (Fin k) (Fin k) K,
      (∀ v, Q' (((1 : Matrix (Fin m) (Fin m) K) ⊗ₖ C) *ᵥ v) = Q' v) → ∀ w, ℓ (C *ᵥ w) = ℓ w) :
    ℓ = 0 := by
  classical
  let f : (Fin m × Fin k → K) →ₗ[K] K :=
    ℓ.comp (LinearMap.funLeft K K (fun c : Fin k => ((a, c) : Fin m × Fin k)))
  have hf : f = 0 := by
    apply hN
    intro x hx hcomm v
    obtain ⟨C, hC⟩ := exists_one_kron_of_commute hm
      (x : Matrix (Fin m × Fin k) (Fin m × Fin k) K) (fun A => (hcomm _ ⟨A, rfl⟩).symm)
    have hiso : ∀ v, Q' (((1 : Matrix (Fin m) (Fin m) K) ⊗ₖ C) *ᵥ v) = Q' v := by
      intro v; rw [← hC]; exact hx v
    have := hinv C hiso (fun c => v (a, c))
    show ℓ (fun c => ((x : Matrix _ _ K) *ᵥ v) (a, c)) = ℓ (fun c => v (a, c))
    rw [← this]; congr 1; ext c; rw [hC, kronOne_mulVec_apply]
  refine LinearMap.ext fun w => ?_
  have h3 : (fun c => embedAt a w (a, c)) = w := by ext c; simp [embedAt_apply]
  have := LinearMap.congr_fun hf (embedAt a w)
  change ℓ (fun c => embedAt a w (a, c)) = 0 at this
  rwa [h3] at this

/-- **Fibres are proportional.**  If `P a a = λ P a₀ a₀` then `Q'(e_a ⊗ w) = λ Q'(e_{a₀} ⊗ w)`:
the difference has zero polar form, so is `ℓ²`, and `ℓ` is an invariant functional. -/
theorem fibre_eq_smul (h2 : (2 : K) = 0) (hm : 0 < m) {Q' : QuadraticForm K (Fin m × Fin k → K)}
    {P : Matrix (Fin m) (Fin m) K} {Q : Matrix (Fin k) (Fin k) K}
    (hg : gram (QuadraticMap.polarBilin Q') = P ⊗ₖ Q)
    (hN : NoFixedFunctional Q' (stdAlg m k)) (a a0 : Fin m) (lam : K)
    (hl : P a a = lam * P a0 a0) (w : Fin k → K) :
    fibre Q' a w = lam * fibre Q' a0 w := by
  set D : (Fin k → K) → K := fun w => fibre Q' a w - lam * fibre Q' a0 w with hD
  have hadd : ∀ u v, D (u + v) = D u + D v := by
    intro u v
    have e1 := QuadraticMap.map_add (fibre Q' a) u v
    have e2 := QuadraticMap.map_add (fibre Q' a0) u v
    rw [polar_fibre hg] at e1 e2
    simp only [hD]; rw [e1, e2]
    linear_combination (u ⬝ᵥ (Q *ᵥ v)) * hl
  have hsmul : ∀ (c : K) v, D (c • v) = c * c * D v := by
    intro c v
    simp only [hD, QuadraticMap.map_smul, smul_eq_mul]; ring
  obtain ⟨ℓ, hℓ⟩ := exists_sqrt_linear h2 D hadd hsmul
  have hℓ0 : ℓ = 0 := by
    refine eq_zero_of_noFixedFunctional hm hN a ℓ fun C hiso w => ?_
    apply mul_self_injective_of_two_eq_zero h2
    rw [← hℓ, ← hℓ]
    simp only [hD, fibre_kronOne hiso]
  have := hℓ w
  rw [hℓ0] at this
  simp only [hD, LinearMap.zero_apply, mul_zero] at this
  linear_combination this

/-! ### Two forms with the same polar Gram matrix -/

/-- General fact: `(x u) ⬝ᵥ (G (x v)) = u ⬝ᵥ ((xᵀ G x) v)`. -/
theorem dot_mulVec_mulVec_gram {ι : Type} [Fintype ι] (x G : Matrix ι ι K) (u v : ι → K) :
    (x *ᵥ u) ⬝ᵥ (G *ᵥ (x *ᵥ v)) = u ⬝ᵥ ((xᵀ * G * x) *ᵥ v) := by
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec u xᵀ,
    Matrix.vecMul_transpose]

/-- If `C` preserves the Gram matrix `Q` (`Cᵀ Q C = Q`), then `1 ⊗ C` preserves `P ⊗ Q`. -/
theorem kronOne_transpose_mul (P : Matrix (Fin m) (Fin m) K) (Q C : Matrix (Fin k) (Fin k) K)
    (hCQ : Cᵀ * Q * C = Q) :
    ((1 : Matrix (Fin m) (Fin m) K) ⊗ₖ C)ᵀ * (P ⊗ₖ Q) * ((1 : Matrix (Fin m) (Fin m) K) ⊗ₖ C) =
      P ⊗ₖ Q := by
  have ht : ((1 : Matrix (Fin m) (Fin m) K) ⊗ₖ C)ᵀ = (1 : Matrix (Fin m) (Fin m) K)ᵀ ⊗ₖ Cᵀ :=
    (Matrix.kroneckerMap_transpose _ _ _).symm
  rw [ht, Matrix.transpose_one, ← Matrix.mul_kronecker_mul,
    ← Matrix.mul_kronecker_mul, one_mul, mul_one, hCQ]

/-- If the fibres of `Q2` are the fibres of `Q1` composed with `C` (where `C` preserves `Q`) and the
polar Gram matrices agree, then `Q2 = Q1 ∘ (1 ⊗ C)`. -/
theorem eq_comp_of_fibre_eq {Q1 Q2 : QuadraticForm K (Fin m × Fin k → K)}
    {P : Matrix (Fin m) (Fin m) K} {Q : Matrix (Fin k) (Fin k) K}
    (hg1 : gram (QuadraticMap.polarBilin Q1) = P ⊗ₖ Q)
    (hg2 : gram (QuadraticMap.polarBilin Q2) = P ⊗ₖ Q) {C : Matrix (Fin k) (Fin k) K}
    (hCQ : Cᵀ * Q * C = Q) (hC : ∀ a w, fibre Q2 a w = fibre Q1 a (C *ᵥ w)) (v : Fin m × Fin k → K) :
    Q2 v = Q1 (((1 : Matrix (Fin m) (Fin m) K) ⊗ₖ C) *ᵥ v) := by
  set x : Matrix (Fin m × Fin k) (Fin m × Fin k) K := (1 : Matrix (Fin m) (Fin m) K) ⊗ₖ C with hx
  have hpolar : ∀ u v, QuadraticMap.polar Q2 u v = QuadraticMap.polar Q1 (x *ᵥ u) (x *ᵥ v) := by
    intro u v
    rw [polar_apply_gram, polar_apply_gram, hg1, hg2, dot_mulVec_mulVec_gram, hx,
      kronOne_transpose_mul P Q C hCQ]
  let F : (Fin m × Fin k → K) → K := fun v => Q2 v - Q1 (x *ᵥ v)
  have hadd : ∀ u v, F (u + v) = F u + F v := by
    intro u v
    simp only [F]
    rw [QuadraticMap.map_add Q2, Matrix.mulVec_add, QuadraticMap.map_add Q1, hpolar]; ring
  have hF0 : ∀ a w, F (embedAt a w) = 0 := by
    intro a w
    simp only [F, hx]
    rw [kronOne_mulVec_embedAt]
    exact sub_eq_zero.2 (hC a w)
  have hF : F v = 0 := by
    have := map_sum (AddMonoidHom.mk' F hadd) (fun a => embedAt a (fun c => v (a, c))) Finset.univ
    simp only [AddMonoidHom.mk'_apply, sum_embedAt] at this
    rw [this]
    exact Finset.sum_eq_zero fun a _ => hF0 a _
  exact sub_eq_zero.1 hF

/-- The relation "`Q` is `Q'` twisted by an element of `N(stdAlg m k)`". -/
def QuadRel (Q Q' : QuadraticForm K (Fin m × Fin k → K)) : Prop :=
  ∃ n ∈ normSet ((stdAlg m k : Subalgebra K _) :
    Set (Matrix (Fin m × Fin k) (Fin m × Fin k) K)), ∀ v,
    Q v = Q' ((n : Matrix (Fin m × Fin k) (Fin m × Fin k) K) *ᵥ v)

/-- `QuadRel` is symmetric. -/
theorem QuadRel.symm {Q Q' : QuadraticForm K (Fin m × Fin k → K)} (h : QuadRel Q Q') :
    QuadRel Q' Q := by
  obtain ⟨n, hn, h⟩ := h
  refine ⟨n⁻¹, Subgroup.inv_mem _ hn, fun v => ?_⟩
  rw [h ((n⁻¹ : GL _ K) *ᵥ v), gl_mulVec_inv_mulVec]

/-- `QuadRel` is reflexive. -/
theorem QuadRel.refl (Q : QuadraticForm K (Fin m × Fin k → K)) : QuadRel Q Q :=
  ⟨1, Subgroup.one_mem _, fun v => by simp⟩

/-- `QuadRel` is transitive. -/
theorem QuadRel.trans {Q Q' Q'' : QuadraticForm K (Fin m × Fin k → K)} (h : QuadRel Q Q')
    (h' : QuadRel Q' Q'') : QuadRel Q Q'' := by
  obtain ⟨n, hn, h⟩ := h
  obtain ⟨n', hn', h'⟩ := h'
  refine ⟨n' * n, Subgroup.mul_mem _ hn' hn, fun v => ?_⟩
  rw [h, h', Units.val_mul, Matrix.mulVec_mulVec]

/-- If all fibres of `P`-diagonal vanish, two forms with the same polar Gram matrix coincide. -/
theorem quadRel_of_diag_zero (h2 : (2 : K) = 0) (hm : 0 < m)
    {Q1 Q2 : QuadraticForm K (Fin m × Fin k → K)}
    {P : Matrix (Fin m) (Fin m) K} {Q : Matrix (Fin k) (Fin k) K}
    (hg1 : gram (QuadraticMap.polarBilin Q1) = P ⊗ₖ Q)
    (hg2 : gram (QuadraticMap.polarBilin Q2) = P ⊗ₖ Q)
    (hN1 : NoFixedFunctional Q1 (stdAlg m k)) (hN2 : NoFixedFunctional Q2 (stdAlg m k))
    (hz : ∀ a, P a a = 0) : QuadRel Q2 Q1 := by
  refine ⟨1, Subgroup.one_mem _, fun v => ?_⟩
  have := eq_comp_of_fibre_eq hg1 hg2 (C := 1) (by simp) (fun a w => by
    rw [fibre_eq_smul h2 hm hg2 hN2 a a 0 (by rw [hz a]; simp) w,
      fibre_eq_smul h2 hm hg1 hN1 a a 0 (by rw [hz a]; simp) (1 *ᵥ w)]
    simp) v
  simpa using this

/-- If `P a a ≠ 0` and `Q` is invertible, the polar form of the fibre at `a` is nondegenerate. -/
theorem polar_fibre_nondeg {Q' : QuadraticForm K (Fin m × Fin k → K)}
    {P : Matrix (Fin m) (Fin m) K} {Q : Matrix (Fin k) (Fin k) K}
    (hg : gram (QuadraticMap.polarBilin Q') = P ⊗ₖ Q) (hQ : IsUnit Q.det) (a : Fin m)
    (ha : P a a ≠ 0) : (QuadraticMap.polarBilin (fibre Q' a)).Nondegenerate := by
  have hQ' : IsUnit Q := (Matrix.isUnit_iff_isUnit_det Q).2 hQ
  constructor
  · intro w hw
    have h1 : ∀ w', (w ᵥ* Q) ⬝ᵥ w' = 0 := by
      intro w'
      have := hw w'
      rw [QuadraticMap.polarBilin_apply_apply, polar_fibre hg] at this
      rw [← Matrix.dotProduct_mulVec]
      exact (mul_eq_zero.1 this).resolve_left ha
    exact Matrix.vecMul_injective_iff_isUnit.2 hQ' (by simpa using dotProduct_eq_zero_iff.1 h1)
  · intro w hw
    have h1 : ∀ w', (Q *ᵥ w) ⬝ᵥ w' = 0 := by
      intro w'
      have := hw w'
      rw [QuadraticMap.polarBilin_apply_apply, polar_fibre hg] at this
      rw [dotProduct_comm]
      exact (mul_eq_zero.1 this).resolve_left ha
    exact Matrix.mulVec_injective_iff_isUnit.2 hQ' (by simpa using dotProduct_eq_zero_iff.1 h1)

/-- General fact: `M c c' = (single c 1) ⬝ᵥ (M (single c' 1))`. -/
theorem entry_eq_dot {n : Type} [Fintype n] [DecidableEq n] (M : Matrix n n K) (c c' : n) :
    M c c' = (Pi.single c 1 : n → K) ⬝ᵥ (M *ᵥ (Pi.single c' 1 : n → K)) := by
  simp [Matrix.mulVec, dotProduct, Pi.single_apply]

/-- Fibres at `a₀` related by `g` (`P a₀ a₀ ≠ 0`) give an `N(stdAlg)`-relation of the forms. -/
theorem quadRel_of_fibre_equiv (h2 : (2 : K) = 0) (hm : 0 < m)
    {Q1 Q2 : QuadraticForm K (Fin m × Fin k → K)}
    {P : Matrix (Fin m) (Fin m) K} {Q : Matrix (Fin k) (Fin k) K}
    (hg1 : gram (QuadraticMap.polarBilin Q1) = P ⊗ₖ Q)
    (hg2 : gram (QuadraticMap.polarBilin Q2) = P ⊗ₖ Q)
    (hN1 : NoFixedFunctional Q1 (stdAlg m k)) (hN2 : NoFixedFunctional Q2 (stdAlg m k))
    (a0 : Fin m) (ha0 : P a0 a0 ≠ 0) (g : (Fin k → K) ≃ₗ[K] (Fin k → K))
    (hgf : ∀ w, fibre Q2 a0 w = fibre Q1 a0 (g w)) : QuadRel Q2 Q1 := by
  obtain ⟨h, hh⟩ := exists_GL_of_linearEquiv g
  set C : Matrix (Fin k) (Fin k) K := (h : Matrix (Fin k) (Fin k) K) with hCdef
  have hC0 : ∀ w, fibre Q2 a0 w = fibre Q1 a0 (C *ᵥ w) := fun w => by rw [hCdef, hh]; exact hgf w
  have hpol : ∀ w w', P a0 a0 * (w ⬝ᵥ (Q *ᵥ w')) =
      P a0 a0 * ((C *ᵥ w) ⬝ᵥ (Q *ᵥ (C *ᵥ w'))) := by
    intro w w'
    rw [← polar_fibre hg2, ← polar_fibre hg1]
    simp only [QuadraticMap.polar, hC0, Matrix.mulVec_add]
  have hCQ : Cᵀ * Q * C = Q := by
    ext c c'
    have e := mul_left_cancel₀ ha0 (hpol (Pi.single c 1) (Pi.single c' 1))
    rw [dot_mulVec_mulVec_gram, ← entry_eq_dot, ← entry_eq_dot] at e
    exact e.symm
  have hC : ∀ a w, fibre Q2 a w = fibre Q1 a (C *ᵥ w) := by
    intro a w
    have hl : P a a = (P a a / P a0 a0) * P a0 a0 := by field_simp
    rw [fibre_eq_smul h2 hm hg2 hN2 a a0 _ hl w,
      fibre_eq_smul h2 hm hg1 hN1 a a0 _ hl (C *ᵥ w), hC0]
  have key := eq_comp_of_fibre_eq hg1 hg2 hCQ hC
  have hCdet : IsUnit C.det := Matrix.isUnits_det_units h
  have hdet : IsUnit (((1 : Matrix (Fin m) (Fin m) K) ⊗ₖ C)).det := by
    rw [Matrix.det_kronecker]
    exact ((by simp : IsUnit (1 : Matrix (Fin m) (Fin m) K).det).pow _).mul (hCdet.pow _)
  let n : GL (Fin m × Fin k) K := Matrix.GeneralLinearGroup.mk'' _ hdet
  exact ⟨n, kron_mem_normSet (by simp) hCdet n rfl, key⟩

/-- **Three forms with the same polar Gram matrix**: two are `N(stdAlg)`-equivalent. -/
theorem exists_quadRel_three (h2 : (2 : K) = 0)
    {P : Matrix (Fin m) (Fin m) K} {Q : Matrix (Fin k) (Fin k) K} (hQ : IsUnit Q.det)
    {Q1 Q2 Q3 : QuadraticForm K (Fin m × Fin k → K)}
    (hg1 : gram (QuadraticMap.polarBilin Q1) = P ⊗ₖ Q)
    (hg2 : gram (QuadraticMap.polarBilin Q2) = P ⊗ₖ Q)
    (hg3 : gram (QuadraticMap.polarBilin Q3) = P ⊗ₖ Q)
    (hN1 : NoFixedFunctional Q1 (stdAlg m k)) (hN2 : NoFixedFunctional Q2 (stdAlg m k))
    (hN3 : NoFixedFunctional Q3 (stdAlg m k)) :
    QuadRel Q1 Q2 ∨ QuadRel Q1 Q3 ∨ QuadRel Q2 Q3 := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · left
    refine ⟨1, Subgroup.one_mem _, fun v => ?_⟩
    have hv : v = 0 := by ext ⟨i, _⟩; exact i.elim0
    subst hv; simp
  by_cases hz : ∀ a, P a a = 0
  · exact Or.inl (quadRel_of_diag_zero h2 hm hg1 hg2 hN1 hN2 hz).symm
  push Not at hz
  obtain ⟨a0, ha0⟩ := hz
  have n1 := polar_fibre_nondeg hg1 hQ a0 ha0
  have n2 := polar_fibre_nondeg hg2 hQ a0 ha0
  have n3 := polar_fibre_nondeg hg3 hQ a0 ha0
  rcases RandomGeneration.FormsWitt.quadratic_two_classes n1 n2 n3 with ⟨g, hg⟩ | ⟨g, hg⟩ | ⟨g, hg⟩
  · exact Or.inl (quadRel_of_fibre_equiv h2 hm hg1 hg2 hN1 hN2 a0 ha0 g hg).symm
  · exact Or.inr (Or.inl (quadRel_of_fibre_equiv h2 hm hg1 hg3 hN1 hN3 a0 ha0 g hg).symm)
  · exact Or.inr (Or.inr (quadRel_of_fibre_equiv h2 hm hg2 hg3 hN2 hN3 a0 ha0 g hg).symm)

/-- `NoFixedFunctional` is transported along elements of the normaliser of `Z`. -/
theorem noFixedFunctional_comp {ι : Type} [Fintype ι] [DecidableEq ι] {Z : Subalgebra K (Matrix ι ι K)}
    {Q' : QuadraticForm K (ι → K)} (hN : NoFixedFunctional Q' Z) (g : GL ι K)
    (hg : g ∈ normSet (Z : Set (Matrix ι ι K))) :
    NoFixedFunctional (Q'.comp (Matrix.mulVecLin (g : Matrix ι ι K))) Z := by
  intro f hf
  set G : Matrix ι ι K := (g : Matrix ι ι K) with hG
  set Gi : Matrix ι ι K := ((g⁻¹ : GL ι K) : Matrix ι ι K) with hGi
  have e1 : G * Gi = 1 := by
    rw [hG, hGi, ← Units.val_mul, mul_inv_cancel, Units.val_one]
  have e2 : Gi * G = 1 := by
    rw [hG, hGi, ← Units.val_mul, inv_mul_cancel, Units.val_one]
  have h0 : f.comp (Matrix.mulVecLin Gi) = 0 := by
    apply hN
    intro y hy hcomm v
    set Y : Matrix ι ι K := (y : Matrix ι ι K) with hY
    have hmul : ((g⁻¹ * y * g : GL ι K) : Matrix ι ι K) = Gi * Y * G := by
      simp [Units.val_mul, hG, hGi, hY]
    have key := hf (g⁻¹ * y * g) ?_ ?_ (Gi *ᵥ v)
    · rw [hmul] at key
      simp only [LinearMap.comp_apply, Matrix.mulVecLin_apply]
      rw [← key]
      congr 1
      simp only [Matrix.mulVec_mulVec]
      rw [Matrix.mul_assoc _ G Gi, e1, Matrix.mul_one]
    · intro w
      simp only [QuadraticMap.comp_apply, Matrix.mulVecLin_apply, hmul, Matrix.mulVec_mulVec]
      have := hy (G *ᵥ w)
      rw [Matrix.mulVec_mulVec] at this
      have e3 : G * (Gi * Y * G) = Y * G := by
        rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, e1, Matrix.one_mul]
      rw [e3]
      exact this
    · intro z hz
      have hz' := (hg z).1 hz
      have hc := hcomm _ hz'
      rw [hmul]
      have h1 : Gi * (G * z * Gi) = z * Gi := by
        simp only [← Matrix.mul_assoc]; rw [e2, Matrix.one_mul]
      calc z * (Gi * Y * G)
          = (z * Gi) * Y * G := by simp only [Matrix.mul_assoc]
        _ = (Gi * (G * z * Gi)) * Y * G := by rw [h1]
        _ = Gi * ((G * z * Gi) * Y) * G := by simp only [Matrix.mul_assoc]
        _ = Gi * (Y * (G * z * Gi)) * G := by rw [hc]
        _ = Gi * Y * G * z := by
            simp only [Matrix.mul_assoc]
            rw [e2, Matrix.mul_one]
  refine LinearMap.ext fun w => ?_
  have := LinearMap.congr_fun h0 (G *ᵥ w)
  simpa [hGi, hG, gl_inv_mulVec_mulVec] using this

/-- For a fixed polar Gram matrix `P ⊗ Q` (`Q` invertible), the admissible forms lie in `≤ 2`
`QuadRel`-classes. -/
theorem exists_two_reps_fixed_gram (h2 : (2 : K) = 0) (P : Matrix (Fin m) (Fin m) K)
    (Q : Matrix (Fin k) (Fin k) K) :
    ∃ R : Set (QuadraticForm K (Fin m × Fin k → K)), R.Finite ∧ R.ncard ≤ 2 ∧
      (IsUnit Q.det → ∀ Q' : QuadraticForm K (Fin m × Fin k → K),
        gram (QuadraticMap.polarBilin Q') = P ⊗ₖ Q → NoFixedFunctional Q' (stdAlg m k) →
        ∃ y ∈ R, QuadRel Q' y) := by
  by_cases hQ : IsUnit Q.det
  · obtain ⟨R, hf, hc, h⟩ := exists_two_reps
      {Q' : QuadraticForm K (Fin m × Fin k → K) |
        gram (QuadraticMap.polarBilin Q') = P ⊗ₖ Q ∧ NoFixedFunctional Q' (stdAlg m k)}
      QuadRel (fun _ _ _ _ h => h.symm)
      (by
        rintro a ⟨ha, haN⟩ b ⟨hb, hbN⟩ c ⟨hc, hcN⟩
        exact exists_quadRel_three h2 hQ ha hb hc haN hbN hcN)
    exact ⟨R, hf, hc, fun _ Q' hg hN => h Q' ⟨hg, hN⟩⟩
  · exact ⟨∅, Set.finite_empty, by simp, fun h => absurd h hQ⟩

/-- General fact: if `B u v = u ⬝ᵥ (M v)` for all `u, v`, the Gram matrix of `B` is `M`. -/
theorem gram_eq_of_apply {ι : Type} [Fintype ι] [DecidableEq ι]
    (B : (ι → K) →ₗ[K] (ι → K) →ₗ[K] K) (M : Matrix ι ι K)
    (h : ∀ u v, B u v = u ⬝ᵥ (M *ᵥ v)) : gram B = M := by
  ext i j
  rw [entry_eq_dot M i j, ← h]
  rfl

/-- In characteristic 2 a symmetric-or-alternating matrix is symmetric. -/
theorem symm_of_symOrAlt_char_two (h2 : (2 : K) = 0) {n : ℕ} {M : Matrix (Fin n) (Fin n) K}
    (h : SymOrAlt M) : Mᵀ = M := by
  rcases h with h | ⟨h, _⟩
  · exact h
  · rw [h]; ext i j; simp only [Matrix.neg_apply]; linear_combination (-(M i j)) * h2

/-- General fact: in characteristic 2 the polar form of a quadratic form vanishes on the diagonal,
`polar Q' u u = 0`. -/
theorem polar_self_eq_zero (h2 : (2 : K) = 0) {ι : Type} (Q' : QuadraticForm K (ι → K))
    (u : ι → K) : QuadraticMap.polar Q' u u = 0 := by
  rw [QuadraticMap.polar_self, nsmul_eq_mul]
  have : ((2 : ℕ) : K) = 0 := by exact_mod_cast h2
  rw [this, zero_mul]

/-- **Standard model, characteristic 2, `k ≥ 2`** (core). -/
theorem std_quad_class_bound_char_two_core (h2 : (2 : K) = 0) (m k : ℕ) (hk : 2 ≤ k) :
    ∃ R : Set (QuadraticForm K (Fin m × Fin k → K)), Nat.card R ≤ 8 ∧
      ∀ Q' : QuadraticForm K (Fin m × Fin k → K), (QuadraticMap.polarBilin Q').Nondegenerate →
        IsStarStable (QuadraticMap.polarBilin Q') (stdAlg m k) →
        NoFixedFunctional Q' (stdAlg m k) →
        ∃ Q'' ∈ R, ∃ n ∈ normSet ((stdAlg m k : Subalgebra K _) :
          Set (Matrix (Fin m × Fin k) (Fin m × Fin k) K)), ∀ v,
          Q' v = Q'' ((n : Matrix _ _ K) *ᵥ v) := by
  classical
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · refine ⟨{0}, by simp, fun Q' _ _ _ => ⟨0, rfl, 1, Subgroup.one_mem _, fun v => ?_⟩⟩
    have hv : v = 0 := by ext ⟨i, _⟩; exact i.elim0
    subst hv; simp
  have hk0 : k ≠ 0 := by omega
  obtain ⟨Rm, hRmf, hRmc, hRm⟩ := exists_reps_sym (K := K) m
  obtain ⟨Rk, hRkf, hRkc, hRk⟩ := exists_reps_sym (K := K) k
  choose f hff hfc hfr using
    fun p : Matrix (Fin m) (Fin m) K × Matrix (Fin k) (Fin k) K =>
      exists_two_reps_fixed_gram h2 p.1 p.2
  refine ⟨⋃ p ∈ Rm ×ˢ Rk, f p, ?_, ?_⟩
  · rw [Nat.card_coe_set_eq]
    refine (Set.Finite.ncard_biUnion_le (hRmf.prod hRkf) f).trans ?_
    have hfin := hRmf.prod hRkf
    rw [finsum_mem_eq_finite_toFinset_sum _ hfin]
    calc ∑ p ∈ hfin.toFinset, (f p).ncard ≤ ∑ p ∈ hfin.toFinset, 2 :=
          Finset.sum_le_sum fun p _ => hfc p
      _ = hfin.toFinset.card * 2 := by simp
      _ = (Rm ×ˢ Rk).ncard * 2 := by rw [Set.ncard_eq_toFinset_card _ hfin]
      _ ≤ (2 * 2) * 2 := by
          rw [Set.ncard_prod]
          exact Nat.mul_le_mul_right _ (Nat.mul_le_mul hRmc hRkc)
      _ = 8 := by norm_num
  · intro Q' hnd hst hN
    have hndOn : KeyThm.T1.ClassNum.NondegOn (QuadraticMap.polarBilin Q') ⊤ :=
      fun u _ hu => hnd.1 u fun w => hu w trivial
    obtain ⟨P, Q, hP, hQ, hgram⟩ := stdForm_gram_kron (σ := RingHom.id K)
      (B' := QuadraticMap.polarBilin Q') hndOn hst
    have halt : GramAltOrHerm (RingHom.id K) (gram (QuadraticMap.polarBilin Q')) :=
      gramAltOrHerm_gram (Or.inl ⟨rfl, fun u => by
        rw [QuadraticMap.polarBilin_apply_apply]; exact polar_self_eq_zero h2 Q' u⟩)
    rw [hgram] at halt
    rcases halt with ⟨_, _, hG⟩ | ⟨hne, _⟩
    swap
    · exact absurd rfl hne
    obtain ⟨kP, kQ⟩ := symOrAlt_of_kron_alt hm.ne' hk0 hP hQ hG
    obtain ⟨P'', hP'', hcP⟩ := hRm P hP (symm_of_symOrAlt_char_two h2 kP)
    obtain ⟨Q'', hQ'', hcQ⟩ := hRk Q hQ (symm_of_symOrAlt_char_two h2 kQ)
    obtain ⟨A, C, hA, hC, hG''⟩ := stdCongr_of_congR hcP.symm hcQ.symm
    have hQ''u : IsUnit Q''.det := by
      obtain ⟨C', hC', h⟩ := hcQ.symm
      rw [h, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
      exact (hC'.mul hQ).mul hC'
    have hdet : IsUnit (A ⊗ₖ C).det := by
      rw [Matrix.det_kronecker]; exact (hA.pow _).mul (hC.pow _)
    let n : GL (Fin m × Fin k) K := Matrix.GeneralLinearGroup.mk'' (A ⊗ₖ C) hdet
    have hn : (n : Matrix (Fin m × Fin k) (Fin m × Fin k) K) = A ⊗ₖ C := rfl
    have hnN := kron_mem_normSet hA hC n hn
    set Q1 : QuadraticForm K (Fin m × Fin k → K) :=
      Q'.comp (Matrix.mulVecLin (n : Matrix (Fin m × Fin k) (Fin m × Fin k) K)) with hQ1
    have hg1 : gram (QuadraticMap.polarBilin Q1) = P'' ⊗ₖ Q'' := by
      apply gram_eq_of_apply
      intro u v
      rw [QuadraticMap.polarBilin_apply_apply]
      have : QuadraticMap.polar Q1 u v = QuadraticMap.polar Q'
          ((n : Matrix _ _ K) *ᵥ u) ((n : Matrix _ _ K) *ᵥ v) := by
        simp only [QuadraticMap.polar, hQ1, QuadraticMap.comp_apply, Matrix.mulVecLin_apply,
          Matrix.mulVec_add]
      rw [this, polar_apply_gram, hgram, dot_mulVec_mulVec_gram, hn, hG'']
      simp
    have hN1 : NoFixedFunctional Q1 (stdAlg m k) := noFixedFunctional_comp hN n hnN
    obtain ⟨y, hy, hrel⟩ := hfr (P'', Q'') hQ''u Q1 hg1 hN1
    have hrel' : QuadRel Q' Q1 := by
      refine ⟨n⁻¹, Subgroup.inv_mem _ hnN, fun v => ?_⟩
      simp only [hQ1, QuadraticMap.comp_apply, Matrix.mulVecLin_apply, gl_mulVec_inv_mulVec]
    obtain ⟨N, hN', hNv⟩ := hrel'.trans hrel
    exact ⟨y, Set.mem_biUnion (Set.mem_prod.2 ⟨hP'', hQ''⟩) hy, N, hN', hNv⟩

end NikolovSegal.MS.Forms
