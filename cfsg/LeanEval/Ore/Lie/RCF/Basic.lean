module

public import LeanEval.Ore.Lie.RCF.Def
public import LeanEval.Ore.Lie.RCF.Quot
public import LeanEval.Ore.Lie.RCF.GoodPi
public import Mathlib.Algebra.Module.PID
public import Mathlib.Algebra.Polynomial.Module.FiniteDimensional

/-!
# Rational canonical form: basics

`good_toLin'` and `exists_conj_bdMat`: relate `Good` to conjugacy of a matrix to a block-diagonal matrix `bdMat`.
-/

public section

open Polynomial

namespace CFSG.LeanEval.Ore.RCF

variable {K : Type*} [Field K]

theorem good_toLin' {n : ℕ} (A : Matrix (Fin n) (Fin n) K) : Good (Matrix.toLin' A) := by
  set f : Module.End K (Fin n → K) := Matrix.toLin' A with hf
  have htors : Module.IsTorsion K[X] (Module.AEval K (Fin n → K) f) :=
    Module.AEval.isTorsion_of_finiteDimensional K (Fin n → K) f
  obtain ⟨ι, _, p, hp, e, ⟨iso⟩⟩ := Module.equiv_directSum_of_isTorsion htors
  let Q : ι → Type _ := fun i => K[X] ⧸ (K[X] ∙ (p i ^ e i))
  have hQ : ∀ i, Good (Xmul K (Q i)) := fun i =>
    good_quot' _ (pow_ne_zero _ (hp i).ne_zero)
  have hpi := good_pi ι Q (fun i => Xmul K (Q i)) hQ
  let E0 : Module.AEval K (Fin n → K) f ≃ₗ[K[X]] ((i : ι) → Q i) :=
    iso.trans (DirectSum.linearEquivFunOnFintype K[X] ι Q)
  let E : Module.AEval K (Fin n → K) f ≃ₗ[K] ((i : ι) → Q i) := E0.restrictScalars K
  have hE : ∀ (a : K[X]) y, E (a • y) = a • E y := fun a y => E0.map_smul a y
  have h1 : Good (Xmul K (Module.AEval K (Fin n → K) f)) := by
    refine hpi.congr E.symm (fun x => ?_)
    apply E.injective
    rw [LinearEquiv.apply_symm_apply]
    show _ = E ((X : K[X]) • E.symm x)
    rw [hE, LinearEquiv.apply_symm_apply]
    ext i
    rfl
  refine h1.congr (Module.AEval.of K (Fin n → K) f).symm (fun y => ?_)
  obtain ⟨v, rfl⟩ := (Module.AEval.of K (Fin n → K) f).surjective y
  show (Module.AEval.of K (Fin n → K) f).symm ((X : K[X]) • Module.AEval.of K (Fin n → K) f v) = _
  rw [Module.AEval.X_smul_of]
  simp [hf]

theorem exists_conj_bdMat {n : ℕ} (A : Matrix (Fin n) (Fin n) K) :
    ∃ L : List (List K), (∀ c ∈ L, c ≠ []) ∧ (L.map List.length).sum = n ∧
      ∃ T Ti : Matrix (Fin n) (Fin n) K, T * Ti = 1 ∧ Ti * T = 1 ∧ T * A * Ti = bdMat L n := by
  obtain ⟨L, m, hL, hm, φ, hφ⟩ := good_toLin' A
  have hmn : m = n := by
    have := φ.finrank_eq
    simpa using this.symm
  subst hmn
  refine ⟨L, hL, hm, LinearMap.toMatrix' φ.toLinearMap, LinearMap.toMatrix' φ.symm.toLinearMap,
    ?_, ?_, ?_⟩
  · rw [← LinearMap.toMatrix'_comp]
    have : φ.toLinearMap ∘ₗ φ.symm.toLinearMap = LinearMap.id := by ext v; simp
    rw [this]; exact LinearMap.toMatrix'_id
  · rw [← LinearMap.toMatrix'_comp]
    have : φ.symm.toLinearMap ∘ₗ φ.toLinearMap = LinearMap.id := by ext v; simp
    rw [this]; exact LinearMap.toMatrix'_id
  · have hA : A = LinearMap.toMatrix' (Matrix.toLin' A) := (LinearMap.toMatrix'_toLin' A).symm
    have hB : bdMat L m = LinearMap.toMatrix' (Matrix.toLin' (bdMat L m)) :=
      (LinearMap.toMatrix'_toLin' _).symm
    conv_lhs => rw [hA]
    rw [hB, ← LinearMap.toMatrix'_comp, ← LinearMap.toMatrix'_comp]
    congr 1
    refine LinearMap.ext fun v => ?_
    show φ (Matrix.toLin' A (φ.symm v)) = Matrix.toLin' (bdMat L m) v
    rw [Matrix.toLin'_apply (bdMat L m) v]
    have := hφ (φ.symm v)
    rw [LinearEquiv.apply_symm_apply] at this
    exact this

end CFSG.LeanEval.Ore.RCF
