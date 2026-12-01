module

public import LeanEval.AbsoluteProfiniteRigidity.D1.Defs
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
public import Mathlib.LinearAlgebra.GeneralLinearGroup.AlgEquiv
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# D1 node FNL, F7: Skolem–Noether for `M₂(F)`

Two families of matrices with the same structure constants, one a `K`-form (linearly independent
over `K`) and one an `F`-basis of `M₂(F)`, are conjugate: the `F`-linear map `Xᵢ ↦ τ(qᵢ)` is a
multiplicative bijection of `M₂(F)` (it sends `1` to `1` because it is onto), i.e. an
`F`-algebra automorphism, hence inner.

Blueprint node D1.c (Example 4.12). Paper: Bridson–McReynolds–Reid–Spitler, *Absolute profinite rigidity and
hyperbolic geometry*, Ann. of Math. 192 (2020).

Main results: `lin_indep_map_aux`, `skolem_noether_forms`.
-/

@[expose] public section

set_option autoImplicit false

namespace AbsoluteProfiniteRigidity.Submission.D1

open Matrix in
/-- Linear independence over `K` of a matrix family `q` is preserved by base change `τ : K → F`. -/
theorem lin_indep_map_aux {K F : Type} [Field K] [Field F] (τ : K →+* F)
    (q : Fin 4 → Matrix (Fin 2) (Fin 2) K) (hq : LinearIndependent K q) :
    LinearIndependent F (fun i => (q i).map τ) := by
  let e : Fin 4 ≃ Fin 2 × Fin 2 := (finCongr (by norm_num : 4 = 2 * 2)).trans finProdFinEquiv.symm
  let A : Matrix (Fin 4) (Fin 4) K := Matrix.of fun r i => q i (e r).1 (e r).2
  have hA : LinearIndependent K A.col := by
    let L : Matrix (Fin 2) (Fin 2) K →ₗ[K] (Fin 4 → K) :=
      { toFun := fun M r => M (e r).1 (e r).2
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    have hL : Function.Injective L := by
      intro M N h
      ext a b
      have := congrFun h (e.symm (a, b))
      change M (e (e.symm (a, b))).1 (e (e.symm (a, b))).2 = N (e (e.symm (a, b))).1 (e (e.symm (a, b))).2 at this
      simpa using this
    exact hq.map' L (LinearMap.ker_eq_bot.mpr hL)
  have hU : IsUnit A := Matrix.linearIndependent_cols_iff_isUnit.mp hA
  have hU' : IsUnit (A.map τ) := by
    have := hU.map (τ.mapMatrix)
    simpa using this
  have h2 : LinearIndependent F (A.map τ).col := Matrix.linearIndependent_cols_iff_isUnit.mpr hU'
  let L' : Matrix (Fin 2) (Fin 2) F →ₗ[F] (Fin 4 → F) :=
      { toFun := fun M r => M (e r).1 (e r).2
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
  refine LinearIndependent.of_comp L' ?_
  convert h2 using 1
  ext i r
  rfl

open Matrix in
/-- Skolem–Noether for `M₂(F)`: an `F`-basis `X` and a `K`-form `q` with the same structure
  constants are conjugate by some `g ∈ GL₂(F)`. -/
theorem skolem_noether_forms {K F : Type} [Field K] [Field F] (τ : K →+* F)
    (s : Fin 4 → Fin 4 → Fin 4 → K)
    (X : Fin 4 → Matrix (Fin 2) (Fin 2) F) (hX : LinearIndependent F X)
    (hXrel : ∀ i j, X i * X j = ∑ k, τ (s i j k) • X k)
    (q : Fin 4 → Matrix (Fin 2) (Fin 2) K) (hq : LinearIndependent K q)
    (hqrel : ∀ i j, q i * q j = ∑ k, s i j k • q k) :
    ∃ g : GL (Fin 2) F, ∀ i, (g : Matrix (Fin 2) (Fin 2) F) * X i * ((g⁻¹ : GL (Fin 2) F) :
      Matrix (Fin 2) (Fin 2) F) = (q i).map τ := by
  have hY := lin_indep_map_aux τ q hq
  have hcard : Fintype.card (Fin 4) = Module.finrank F (Matrix (Fin 2) (Fin 2) F) := by simp [Module.finrank_matrix]
  let bX := basisOfLinearIndependentOfCardEqFinrank hX hcard
  let bY := basisOfLinearIndependentOfCardEqFinrank hY hcard
  have bXi : ∀ i, bX i = X i := fun i => by simp [bX]
  have bYi : ∀ i, bY i = (q i).map τ := fun i => by simp [bY]
  let φl : Matrix (Fin 2) (Fin 2) F ≃ₗ[F] Matrix (Fin 2) (Fin 2) F := bX.equiv bY (Equiv.refl _)
  have hφ : ∀ i, φl (X i) = (q i).map τ := fun i => by
    rw [← bXi, ← bYi]; simp [φl]
  have hmulX : ∀ i j, φl (X i * X j) = φl (X i) * φl (X j) := fun i j => by
    rw [hXrel, map_sum, hφ i, hφ j, ← Matrix.map_mul, hqrel]
    ext a b
    simp [Matrix.sum_apply, map_sum, hφ]
  have h1 : ∀ i b, φl (X i * b) = φl (X i) * φl b := fun i => by
    have : (φl.toLinearMap ∘ₗ LinearMap.mulLeft F (X i)) =
        (LinearMap.mulLeft F (φl (X i))) ∘ₗ φl.toLinearMap :=
      bX.ext fun j => by simpa [bXi] using hmulX i j
    exact fun b => LinearMap.congr_fun this b
  have hmul : ∀ a b, φl (a * b) = φl a * φl b := fun a b => by
    have : (φl.toLinearMap ∘ₗ LinearMap.mulRight F b) =
        (LinearMap.mulRight F (φl b)) ∘ₗ φl.toLinearMap :=
      bX.ext fun j => by simpa [bXi] using h1 j b
    exact LinearMap.congr_fun this a
  have hφ1 : φl 1 = 1 := by
    obtain ⟨y, hy⟩ := φl.surjective 1
    have := hmul 1 y
    rw [one_mul, hy, mul_one] at this
    exact this.symm
  let φ : Matrix (Fin 2) (Fin 2) F ≃ₐ[F] Matrix (Fin 2) (Fin 2) F :=
    AlgEquiv.ofLinearEquiv φl hφ1 hmul
  let f : Module.End F (Fin 2 → F) ≃ₐ[F] Module.End F (Fin 2 → F) :=
    (Matrix.toLinAlgEquiv' (R := F) (n := Fin 2)).symm.trans
      (φ.trans (Matrix.toLinAlgEquiv' (R := F) (n := Fin 2)))
  obtain ⟨T, hT⟩ := AlgEquiv.eq_linearEquivConjAlgEquiv f
  have key : ∀ A : Matrix (Fin 2) (Fin 2) F,
      φ A = LinearMap.toMatrix' (T : (Fin 2 → F) →ₗ[F] (Fin 2 → F)) * A *
        LinearMap.toMatrix' (T.symm : (Fin 2 → F) →ₗ[F] (Fin 2 → F)) := by
    intro A
    have h : Matrix.toLin' (φ A) = (T : (Fin 2 → F) →ₗ[F] (Fin 2 → F)) ∘ₗ Matrix.toLin' A ∘ₗ
        (T.symm : (Fin 2 → F) →ₗ[F] (Fin 2 → F)) := by
      have := congrArg (fun e => e (Matrix.toLinAlgEquiv' A)) hT
      simp only [f, LinearEquiv.conjAlgEquiv_apply, AlgEquiv.trans_apply, AlgEquiv.symm_apply_apply] at this
      exact this
    have h' := congrArg LinearMap.toMatrix' h
    rw [LinearMap.toMatrix'_toLin', LinearMap.toMatrix'_comp, LinearMap.toMatrix'_comp,
      LinearMap.toMatrix'_toLin'] at h'
    rw [h', Matrix.mul_assoc]
  set P := LinearMap.toMatrix' (T : (Fin 2 → F) →ₗ[F] (Fin 2 → F)) with hP
  set Q := LinearMap.toMatrix' (T.symm : (Fin 2 → F) →ₗ[F] (Fin 2 → F)) with hQ
  have hPQ : P * Q = 1 := by
    rw [hP, hQ, ← LinearMap.toMatrix'_comp]
    have : (T : (Fin 2 → F) →ₗ[F] (Fin 2 → F)) ∘ₗ (T.symm : (Fin 2 → F) →ₗ[F] (Fin 2 → F)) =
      LinearMap.id := by ext; simp
    rw [this, LinearMap.toMatrix'_id]
  have hQP : Q * P = 1 := by
    rw [hP, hQ, ← LinearMap.toMatrix'_comp]
    have : (T.symm : (Fin 2 → F) →ₗ[F] (Fin 2 → F)) ∘ₗ (T : (Fin 2 → F) →ₗ[F] (Fin 2 → F)) =
      LinearMap.id := by ext; simp
    rw [this, LinearMap.toMatrix'_id]
  refine ⟨⟨P, Q, hPQ, hQP⟩, fun i => ?_⟩
  rw [← hφ i]
  exact (key (X i)).symm

end AbsoluteProfiniteRigidity.Submission.D1
