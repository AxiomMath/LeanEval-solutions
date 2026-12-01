module

public import Mathlib
public import LeanEval.AbsoluteProfiniteRigidity.NSExtra.MS.Forms.Orbit2a.Reduce
public import LeanEval.AbsoluteProfiniteRigidity.NSExtra.MS.Forms.Orbit2a.Adjoint

/-!
# O2a: piecewise isometries and their gluing

Blueprint node: O2a of `BLUEPRINT-MSForms.md` §3 (the final assembly in `exists_isom_of_formInv_eq`).

A `PieceIso B C₁ C₂ ε₁ ε₂ g` is a linear map `g`, supported on `ε₁ V`, with image in `ε₂ V`,
isometric from `ε₁ V` to `ε₂ V`, injective on `ε₁ V`, and intertwining the actions of `C₁` and
`C₂` (in both directions).  `exists_isom_of_pieces` glues such pieces along orthogonal
decompositions `1 = ∑ ε₁ i = ∑ ε₂ i` into an isometry of `B` conjugating `C₁` onto `C₂`.

## References

* M. Aschbacher, *On the maximal subgroups of the finite classical groups*, Invent. Math. 76 (1984).
* N. Nikolov, D. Segal, *On finitely generated profinite groups, I*, Ann. of Math. 165 (2007).
-/

@[expose] public section

namespace NikolovSegal.MS.Forms

open Matrix

variable {ι : Type} [Fintype ι] [DecidableEq ι] {K : Type} [Field K]

/-- `g` is an isometry from `ε₁ V` to `ε₂ V` (zero outside `ε₁ V`), intertwining `C₁` and `C₂`. -/
structure PieceIso {σ : K →+* K} (B : (ι → K) →ₗ[K] (ι → K) →ₛₗ[σ] K)
    (C₁ C₂ : Subalgebra K (Matrix ι ι K)) (ε₁ ε₂ : Matrix ι ι K)
    (g : (ι → K) →ₗ[K] (ι → K)) : Prop where
  supp : ∀ u, g u = g (ε₁ *ᵥ u)
  range : ∀ u, g u = ε₂ *ᵥ g u
  isom : ∀ u v, B (g u) (g v) = B (ε₁ *ᵥ u) (ε₁ *ᵥ v)
  inj : ∀ x, ε₁ *ᵥ x = x → g x = 0 → x = 0
  fwd : ∀ c ∈ C₁, ∃ c' ∈ C₂, ∀ u, g (c *ᵥ u) = c' *ᵥ g u
  bwd : ∀ c' ∈ C₂, ∃ c ∈ C₁, ∀ u, g (c *ᵥ u) = c' *ᵥ g u

/-- General fact: two matrices with the same action `*ᵥ` on all vectors are equal. -/
theorem matrix_eq_of_mulVec_eq {A A' : Matrix ι ι K} (h : ∀ u, A *ᵥ u = A' *ᵥ u) : A = A' :=
  Matrix.toLin'.injective (LinearMap.ext fun u => by simpa using h u)

/-- **Gluing.**  Piecewise isometries along compatible orthogonal decompositions of the identity
into self-adjoint idempotents of `C₁`, `C₂` glue to an isometry conjugating `C₁` onto `C₂`. -/
theorem exists_isom_of_pieces_aux {σ : K →+* K} {B : (ι → K) →ₗ[K] (ι → K) →ₛₗ[σ] K}
    {C₁ C₂ : Subalgebra K (Matrix ι ι K)} (hC₂ : ∀ X ∈ C₂, ∀ Y ∈ C₂, X * Y = Y * X)
    {I : Type} [Fintype I] [DecidableEq I] (ε₁ ε₂ : I → Matrix ι ι K)
    (g : I → (ι → K) →ₗ[K] (ι → K))
    (h1 : ∀ i, ε₁ i ∈ C₁) (i1 : ∀ i, ε₁ i * ε₁ i = ε₁ i)
    (o1 : ∀ i j, i ≠ j → ε₁ i * ε₁ j = 0) (s1 : ∑ i, ε₁ i = 1) (a1 : ∀ i, IsAdj B (ε₁ i) (ε₁ i))
    (h2 : ∀ i, ε₂ i ∈ C₂) (i2 : ∀ i, ε₂ i * ε₂ i = ε₂ i)
    (o2 : ∀ i j, i ≠ j → ε₂ i * ε₂ j = 0) (s2 : ∑ i, ε₂ i = 1) (a2 : ∀ i, IsAdj B (ε₂ i) (ε₂ i))
    (hp : ∀ i, PieceIso B C₁ C₂ (ε₁ i) (ε₂ i) (g i)) :
    ∃ h ∈ isomGL B, conjSet h (C₁ : Set (Matrix ι ι K)) = (C₂ : Set (Matrix ι ι K)) ∧
      ∀ u, (h : Matrix ι ι K) *ᵥ u = ∑ i, g i u := by
  set G : (ι → K) →ₗ[K] (ι → K) := ∑ i, g i with hGdef
  have hG : ∀ u, G u = ∑ i, g i u := fun u => by simp [hGdef, LinearMap.sum_apply]
  have hmv : ∀ (a b : Matrix ι ι K) w, a *ᵥ (b *ᵥ w) = (a * b) *ᵥ w := fun a b w =>
    Matrix.mulVec_mulVec w a b
  have hproj : ∀ j u, ε₂ j *ᵥ G u = g j u := by
    intro j u
    rw [hG, Matrix.mulVec_sum, Finset.sum_eq_single j]
    · rw [← (hp j).range u]
    · intro i _ hij
      have := (hp i).range u
      calc ε₂ j *ᵥ g i u = ε₂ j *ᵥ (ε₂ i *ᵥ g i u) := by rw [← this]
        _ = 0 := by rw [hmv, o2 j i (Ne.symm hij)]; simp
    · simp
  have hinj : Function.Injective G := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    have hg : ∀ j, g j x = 0 := fun j => by rw [← hproj j x, hx, Matrix.mulVec_zero]
    have h0 : ∀ j, ε₁ j *ᵥ x = 0 := fun j =>
      (hp j).inj _ (by rw [hmv, i1]) (by rw [← (hp j).supp x]; exact hg j)
    calc x = (∑ j, ε₁ j) *ᵥ x := by rw [s1, Matrix.one_mulVec]
      _ = 0 := by rw [Matrix.sum_mulVec]; simp [h0]
  have hiso : ∀ u v, B (G u) (G v) = B u v := by
    intro u v
    have cross : ∀ i j, i ≠ j → B (g i u) (g j v) = 0 := by
      intro i j hij
      calc B (g i u) (g j v) = B (ε₂ i *ᵥ g i u) (ε₂ j *ᵥ g j v) := by
            rw [← (hp i).range, ← (hp j).range]
        _ = B (g i u) (ε₂ i *ᵥ (ε₂ j *ᵥ g j v)) := a2 i _ _
        _ = 0 := by rw [hmv, o2 i j hij]; simp
    have hdiag : ∀ i, B (g i u) (g i v) = B u (ε₁ i *ᵥ v) := by
      intro i
      rw [(hp i).isom, a1 i, hmv, i1]
    rw [hG, hG]
    simp only [map_sum, LinearMap.sum_apply]
    rw [Finset.sum_comm]
    rw [Finset.sum_congr rfl (fun i _ => Finset.sum_eq_single i
      (fun j _ hji => cross i j (Ne.symm hji)) (by simp))]
    simp_rw [hdiag]
    rw [← map_sum, ← Matrix.sum_mulVec, s1, Matrix.one_mulVec]
  have hMdef : ∀ u, LinearMap.toMatrix' G *ᵥ u = G u := fun u => by
    rw [← Matrix.toLin'_apply, Matrix.toLin'_toMatrix']
  set M := LinearMap.toMatrix' G with hM
  have hMu : IsUnit M := by
    rw [← Matrix.mulVec_injective_iff_isUnit]
    intro a b hab
    exact hinj (by rw [← hMdef, ← hMdef]; exact hab)
  set U : GL ι K := hMu.unit with hU
  have hUval : (U : Matrix ι ι K) = M := rfl
  have hcj : ∀ X Y : Matrix ι ι K, M * X = Y * M → (U : Matrix ι ι K) * X * (U⁻¹ : GL ι K) = Y := by
    intro X Y h
    rw [hUval, h, mul_assoc, ← hUval, Units.mul_inv, mul_one]
  refine ⟨U, fun u v => ?_, ?_, fun u => by rw [hUval, hMdef, hG]⟩
  · rw [hUval, hMdef, hMdef]; exact hiso u v
  · ext Z
    constructor
    · rintro ⟨X, hX, rfl⟩
      choose c' hc' hcc using fun i => (hp i).fwd X hX
      have hYC : ∑ i, ε₂ i * c' i ∈ C₂ :=
        Subalgebra.sum_mem _ fun i _ => C₂.mul_mem (h2 i) (hc' i)
      have hterm : ∀ j u, (ε₂ j * c' j) *ᵥ G u = c' j *ᵥ g j u := by
        intro j u
        rw [hC₂ _ (h2 j) _ (hc' j), ← hmv, hproj]
      have key : ∀ u, M *ᵥ (X *ᵥ u) = (∑ i, ε₂ i * c' i) *ᵥ (M *ᵥ u) := by
        intro u
        simp only [hMdef]
        rw [Matrix.sum_mulVec]
        simp_rw [hterm]
        rw [hG]
        exact Finset.sum_congr rfl fun j _ => hcc j u
      have h : M * X = (∑ i, ε₂ i * c' i) * M :=
        matrix_eq_of_mulVec_eq fun u => by rw [← hmv, ← hmv]; exact key u
      show (U : Matrix ι ι K) * X * (U⁻¹ : GL ι K) ∈ C₂
      rw [hcj X _ h]; exact hYC
    · intro hZ
      have hZ' : Z ∈ C₂ := hZ
      choose c hc hcc using fun i => (hp i).bwd (ε₂ i * Z) (C₂.mul_mem (h2 i) hZ')
      have hXC : ∑ i, ε₁ i * c i ∈ C₁ :=
        Subalgebra.sum_mem _ fun i _ => C₁.mul_mem (h1 i) (hc i)
      have hεX : ∀ j, ε₁ j * (∑ i, ε₁ i * c i) = ε₁ j * c j := by
        intro j
        rw [Finset.mul_sum, Finset.sum_eq_single j]
        · rw [← mul_assoc, i1]
        · intro i _ hij
          rw [← mul_assoc, o1 j i (Ne.symm hij), zero_mul]
        · simp
      have key : ∀ u, M *ᵥ ((∑ i, ε₁ i * c i) *ᵥ u) = Z *ᵥ (M *ᵥ u) := by
        intro u
        simp only [hMdef]
        rw [hG, hG, Matrix.mulVec_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        calc g j ((∑ i, ε₁ i * c i) *ᵥ u)
            = g j (ε₁ j *ᵥ ((∑ i, ε₁ i * c i) *ᵥ u)) := (hp j).supp _
          _ = g j (ε₁ j *ᵥ (c j *ᵥ u)) := by rw [hmv, hmv, hεX]
          _ = g j (c j *ᵥ u) := ((hp j).supp _).symm
          _ = (ε₂ j * Z) *ᵥ g j u := hcc j u
          _ = Z *ᵥ g j u := by
            rw [hC₂ _ (h2 j) _ hZ', ← hmv, ← (hp j).range u]
      have h : M * (∑ i, ε₁ i * c i) = Z * M :=
        matrix_eq_of_mulVec_eq fun u => by rw [← hmv, ← hmv]; exact key u
      exact ⟨_, hXC, hcj _ _ h⟩

/-- **Gluing** (without the explicit formula): piecewise isometries along compatible orthogonal
decompositions of the identity glue to an isometry of `B` conjugating `C₁` onto `C₂`.  This is
`exists_isom_of_pieces_aux` with the formula for the glued map forgotten. -/
theorem exists_isom_of_pieces {σ : K →+* K} {B : (ι → K) →ₗ[K] (ι → K) →ₛₗ[σ] K}
    {C₁ C₂ : Subalgebra K (Matrix ι ι K)} (hC₂ : ∀ X ∈ C₂, ∀ Y ∈ C₂, X * Y = Y * X)
    {I : Type} [Fintype I] [DecidableEq I] (ε₁ ε₂ : I → Matrix ι ι K)
    (g : I → (ι → K) →ₗ[K] (ι → K))
    (h1 : ∀ i, ε₁ i ∈ C₁) (i1 : ∀ i, ε₁ i * ε₁ i = ε₁ i)
    (o1 : ∀ i j, i ≠ j → ε₁ i * ε₁ j = 0) (s1 : ∑ i, ε₁ i = 1) (a1 : ∀ i, IsAdj B (ε₁ i) (ε₁ i))
    (h2 : ∀ i, ε₂ i ∈ C₂) (i2 : ∀ i, ε₂ i * ε₂ i = ε₂ i)
    (o2 : ∀ i j, i ≠ j → ε₂ i * ε₂ j = 0) (s2 : ∑ i, ε₂ i = 1) (a2 : ∀ i, IsAdj B (ε₂ i) (ε₂ i))
    (hp : ∀ i, PieceIso B C₁ C₂ (ε₁ i) (ε₂ i) (g i)) :
    ∃ h ∈ isomGL B, conjSet h (C₁ : Set (Matrix ι ι K)) = (C₂ : Set (Matrix ι ι K)) := by
  obtain ⟨h, hh, hc, -⟩ := exists_isom_of_pieces_aux hC₂ ε₁ ε₂ g h1 i1 o1 s1 a1 h2 i2 o2 s2 a2 hp
  exact ⟨h, hh, hc⟩

end NikolovSegal.MS.Forms
