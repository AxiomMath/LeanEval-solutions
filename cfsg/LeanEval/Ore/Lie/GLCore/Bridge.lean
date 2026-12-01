module

public import LeanEval.Ore.Lie.GLCore.Defs
public import LeanEval.Ore.Lie.GLCore.CycVec
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff

/-!
# From `CycFact` to the consumers' shape `A = s * (g s g⁻¹)⁻¹`

Two cyclic matrices with the same characteristic polynomial are `GL`-conjugate (cyclic vector ↦
companion basis; cf. `PSL/CyclicFactor.lean: exists_conj_of_cyclic` and the `IsExact` machinery of
`PSL/SmallField/Ge4/GoodX*.lean`).  The conjugator can be changed by the centraliser `K[B]ˣ`.
-/

public section

namespace CFSG.LeanEval.Ore.GLCore

open Matrix Polynomial CFSG.LeanEval.Ore

variable {K : Type*} [Field K] {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem IsCyc.aeval_eq_zero {B : Matrix ι ι K} {f : K[X]} (hB : IsCyc B f) : aeval B f = 0 := by
  rw [← hB.2]; exact minpoly.aeval K B

theorem IsCyc.dvd {B : Matrix ι ι K} {f g : K[X]} (hB : IsCyc B f) (h : aeval B g = 0) : f ∣ g := by
  rw [← hB.2]; exact minpoly.dvd K B h

theorem IsCyc.monic {B : Matrix ι ι K} {f : K[X]} (hB : IsCyc B f) : f.Monic := by
  rw [← hB.1]; exact B.charpoly_monic

theorem IsCyc.natDegree_eq {B : Matrix ι ι K} {f : K[X]} (hB : IsCyc B f) :
    f.natDegree = Fintype.card ι := by
  rw [← hB.1, Matrix.charpoly_natDegree_eq_dim]

theorem aeval_toLinAlgEquiv'_op (B : Matrix ι ι K) (P : K[X]) :
    aeval (Matrix.toLinAlgEquiv' B) P = Matrix.toLinAlgEquiv' (aeval B P) :=
  by
  have h := aeval_algHom_apply (Matrix.toLinAlgEquiv' (R := K) (n := ι)).toAlgHom B P
  exact h

theorem aeval_toLinAlgEquiv' (B : Matrix ι ι K) (P : K[X]) (v : ι → K) :
    aeval (Matrix.toLinAlgEquiv' B) P v = aeval B P *ᵥ v := by
  rw [aeval_toLinAlgEquiv'_op]
  rfl

theorem IsCyc.exists_vec {B : Matrix ι ι K} {f : K[X]} (hB : IsCyc B f) :
    ∃ x : ι → K, (∀ P : K[X], aeval B P *ᵥ x = 0 → f ∣ P) ∧
      ∀ y : ι → K, ∃ P : K[X], aeval B P *ᵥ x = y := by
  have hf0 : f ≠ 0 := hB.monic.ne_zero
  obtain ⟨x, hx, hs⟩ := exists_cyclic_vec (Matrix.toLinAlgEquiv' B) hf0
    (by rw [hB.natDegree_eq, Module.finrank_fintype_fun_eq_card])
    (by
      have := aeval_toLinAlgEquiv'_op B f
      rw [this, hB.aeval_eq_zero, map_zero])
    (by
      intro g hg
      refine hB.dvd ?_
      have := aeval_toLinAlgEquiv'_op B g
      rw [this] at hg
      exact (Matrix.toLinAlgEquiv' (R := K) (n := ι)).injective (by simpa using hg))
  refine ⟨x, fun P hP => hx P (by rw [aeval_toLinAlgEquiv']; exact hP), fun y => ?_⟩
  obtain ⟨P, hP⟩ := hs y
  exact ⟨P, by rw [← aeval_toLinAlgEquiv']; exact hP⟩

theorem isCyc_conj {f : K[X]} {B B' : Matrix ι ι K} (hB : IsCyc B f) (hB' : IsCyc B' f) :
    ∃ g : GL ι K, B' = (g : Matrix ι ι K) * B * (g⁻¹ : GL ι K) := by
  obtain ⟨x, hx, hs⟩ := hB.exists_vec
  obtain ⟨x', hx', hs'⟩ := hB'.exists_vec
  obtain ⟨g, hg⟩ := exists_conj_cyclic (Matrix.toLinAlgEquiv' B) (Matrix.toLinAlgEquiv' B')
    (f := f)
    (by
      have := aeval_toLinAlgEquiv'_op B f
      rw [this, hB.aeval_eq_zero, map_zero])
    (by
      have := aeval_toLinAlgEquiv'_op B' f
      rw [this, hB'.aeval_eq_zero, map_zero])
    (x := x) (x' := x')
    (fun P hP => hx P (by rw [← aeval_toLinAlgEquiv']; exact hP))
    (fun P hP => hx' P (by rw [← aeval_toLinAlgEquiv']; exact hP))
    (fun y => by
      obtain ⟨P, hP⟩ := hs y
      exact ⟨P, by rw [aeval_toLinAlgEquiv']; exact hP⟩)
    (fun y => by
      obtain ⟨P, hP⟩ := hs' y
      exact ⟨P, by rw [aeval_toLinAlgEquiv']; exact hP⟩)
  set G : Matrix ι ι K := LinearMap.toMatrix' (g : (ι → K) →ₗ[K] (ι → K)) with hG
  set Gi : Matrix ι ι K := LinearMap.toMatrix' (g.symm : (ι → K) →ₗ[K] (ι → K)) with hGi
  have h1 : G * Gi = 1 := by
    rw [hG, hGi, ← LinearMap.toMatrix'_comp]
    have : (g : (ι → K) →ₗ[K] (ι → K)) ∘ₗ (g.symm : (ι → K) →ₗ[K] (ι → K)) = LinearMap.id := by
      ext v; simp
    rw [this, LinearMap.toMatrix'_id]
  have h2 : Gi * G = 1 := by
    rw [hG, hGi, ← LinearMap.toMatrix'_comp]
    have : (g.symm : (ι → K) →ₗ[K] (ι → K)) ∘ₗ (g : (ι → K) →ₗ[K] (ι → K)) = LinearMap.id := by
      ext v; simp
    rw [this, LinearMap.toMatrix'_id]
  have hcomm : G * B = B' * G := by
    have e : (g : (ι → K) →ₗ[K] (ι → K)) ∘ₗ (Matrix.toLin' B) =
        (Matrix.toLin' B') ∘ₗ (g : (ι → K) →ₗ[K] (ι → K)) := by
      refine LinearMap.ext fun v => ?_
      exact hg v
    have := congrArg LinearMap.toMatrix' e
    rwa [LinearMap.toMatrix'_comp, LinearMap.toMatrix'_comp, LinearMap.toMatrix'_toLin',
      LinearMap.toMatrix'_toLin'] at this
  refine ⟨⟨G, Gi, h1, h2⟩, ?_⟩
  show B' = G * B * Gi
  rw [hcomm, mul_assoc, h1, mul_one]

/-- The consumers' form. -/
theorem cycFact_conj_form {f : K[X]} {A : Matrix ι ι K} (hA : IsUnit A.det) (h : CycFact f A) :
    ∃ s g : GL ι K, IsCyc (s : Matrix ι ι K) f ∧
      A = (s : Matrix ι ι K) * ((g * s * g⁻¹)⁻¹ : GL ι K) := by
  obtain ⟨B, E, hE, hAE, hB, hE'⟩ := h
  have hBdet : IsUnit B.det := by
    rw [hAE, det_mul] at hA
    exact (isUnit_of_mul_isUnit_left hA)
  obtain ⟨g, hg⟩ := isCyc_conj hB hE'
  set s : GL ι K := (Matrix.GeneralLinearGroup.mk'' B hBdet) with hs
  refine ⟨s, g, ?_, ?_⟩
  · exact hB
  · have hsv : (s : Matrix ι ι K) = B := rfl
    have hinv : (((g * s * g⁻¹)⁻¹ : GL ι K) : Matrix ι ι K) = E := by
      rw [Matrix.coe_units_inv, Units.val_mul, Units.val_mul, hsv, ← hg]
      exact Matrix.nonsing_inv_nonsing_inv E hE
    rw [hinv, hsv]; exact hAE

/-- Polynomials in `B` prime to `f` give invertible elements of the centraliser. -/
theorem isUnit_aeval_of_coprime {f u : K[X]} {B : Matrix ι ι K} (hB : IsCyc B f)
    (hu : IsCoprime u f) : IsUnit (aeval B u) := by
  obtain ⟨a, b, hab⟩ := hu
  have h2 : aeval B a * aeval B u = 1 := by
    have := congrArg (aeval B) hab
    rwa [map_add, map_mul, map_mul, hB.aeval_eq_zero, mul_zero, add_zero, map_one] at this
  have h1 : aeval B u * aeval B a = 1 := by
    rw [← map_mul, mul_comm, map_mul]; exact h2
  exact ⟨⟨_, _, h1, h2⟩, rfl⟩

end CFSG.LeanEval.Ore.GLCore
