module

public import LeanEval.Ore.Lie.ExcResidue.MatCover.RCFCyc
public import Mathlib.Algebra.Polynomial.Module.AEval
public import Mathlib.Algebra.Polynomial.Module.FiniteDimensional
public import Mathlib.LinearAlgebra.Dimension.Finite

/-!
# Rational canonical form (primary decomposition)

For an endomorphism `φ` of a finite-dimensional `K`-vector space, the `K[X]`-module `Module.AEval φ` is torsion;
by the structure theorem it splits as a sum of cyclic modules `K[X]/(pᵢ^eᵢ)`, giving a basis in which `φ` is
block diagonal with companion-matrix blocks (`rcf_basis`).
-/

open Polynomial Module CFSG.LeanEval.Ore.ExcResidue

public section
noncomputable section
variable {K : Type} [Field K] {V : Type} [AddCommGroup V] [Module K V] [FiniteDimensional K V]


lemma tors (φ : V →ₗ[K] V) : Module.IsTorsion K[X] (Module.AEval' φ) :=
  Module.AEval.isTorsion_of_finiteDimensional (K := K) (M := V) (A := Module.End K V) φ

lemma rcf_basis (φ : V →ₗ[K] V) :
    ∃ (ι : Type) (_ : Fintype ι) (_ : DecidableEq ι) (p : ι → K[X]) (e : ι → ℕ),
      (∀ i, Irreducible (p i) ∧ (p i).Monic) ∧
      ∃ b : Basis (Σ i, Fin ((p i) ^ (e i)).natDegree) K V,
        LinearMap.toMatrix b b φ = Matrix.blockDiagonal' fun i => compMat ((p i) ^ (e i)) := by
  classical
  obtain ⟨ι, hι, p0, hp0, e, ⟨Φ⟩⟩ := Module.equiv_directSum_of_isTorsion (tors φ)
  let p : ι → K[X] := fun i => normalize (p0 i)
  have hpm : ∀ i, (p i).Monic := fun i => Polynomial.monic_normalize (hp0 i).ne_zero
  have hpi : ∀ i, Irreducible (p i) := fun i => (normalize_associated (p0 i)).symm.irreducible (hp0 i)
  have hI : ∀ i, (K[X] ∙ p0 i ^ e i) = (K[X] ∙ p i ^ e i) := fun i => by
    have : Associated (p0 i ^ e i) (p i ^ e i) := (normalize_associated (p0 i)).symm.pow_pow
    exact (Ideal.span_singleton_eq_span_singleton.mpr this)
  let Ψ : Module.AEval' φ ≃ₗ[K[X]] (∀ i, K[X] ⧸ (K[X] ∙ p i ^ e i)) :=
    Φ.trans ((DFinsupp.mapRange.linearEquiv fun i => Submodule.quotEquivOfEq _ _ (hI i)).trans
      (DirectSum.linearEquivFunOnFintype K[X] ι _))
  let T : V ≃ₗ[K] (∀ i, K[X] ⧸ (K[X] ∙ p i ^ e i)) :=
    (Module.AEval'.of φ).trans (Ψ.restrictScalars K)
  have hT : ∀ v i, T (φ v) i = xMul (p i ^ e i) (T v i) := by
    intro v i
    have h1 : Ψ (Module.AEval'.of φ (φ v)) = (X : K[X]) • Ψ (Module.AEval'.of φ v) := by
      rw [← Module.AEval'.X_smul_of, map_smul]
    exact congrFun h1 i
  choose bQ hbQ using fun i => cyc (p i ^ e i) ((hpm i).pow (e i))
  refine ⟨ι, hι, inferInstance, p, e, fun i => ⟨hpi i, hpm i⟩, (Pi.basis bQ).map T.symm, ?_⟩
  ext ⟨i, a⟩ ⟨j, c⟩
  rw [LinearMap.toMatrix_apply]
  simp only [Basis.map_repr, Basis.map_apply, LinearEquiv.symm_symm]
  have key : ∀ x, T (φ (T.symm x)) = fun k => xMul (p k ^ e k) (x k) := fun x =>
    funext fun k => by rw [hT, LinearEquiv.apply_symm_apply]
  rw [LinearEquiv.trans_apply, key, Pi.basis_repr, Pi.basis_apply]
  by_cases hij : i = j
  · subst hij
    rw [Matrix.blockDiagonal'_apply_eq, ← hbQ i, LinearMap.toMatrix_apply]
    simp
  · rw [Matrix.blockDiagonal'_apply_ne _ _ _ hij]
    rw [Pi.single_eq_of_ne hij]; simp
