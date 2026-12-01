module

public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.Topology.Algebra.Monoid
public import Mathlib.Topology.Algebra.Group.Basic
public import Mathlib.Topology.Algebra.Group.Units
public import Mathlib.Topology.Algebra.Constructions
public import Mathlib.Topology.Algebra.Ring.Basic
public import Mathlib.Topology.Instances.Matrix
public import Mathlib.Analysis.Complex.Basic
public import LeanEval.RamanujanPetersson.RamanujanPeterssonDraft.Geometric.SymPow.Complex

set_option maxSynthPendingDepth 3

/-!
# Node G-SYM: the normalized tenth symmetric power `Sym¹⁰ ⊗ det⁻⁵ : GL₂ → GL₁₁`

Pure linear algebra (Mathlib only). Suggested construction: `GL₂(K)` acts on the homogeneous
polynomials of degree `10` in two variables (basis `xⁱ y^(10-i)`, `i ≤ 10`) by linear substitution;
take the matrix of that action (a monoid hom; entries are polynomials in the entries of `g`, hence
continuous) times `det(g)⁻⁵`. For the charpoly: over `ℂ` (via `φ`), conjugate `g` to an upper
triangular matrix with diagonal `α, β`; then `Sym¹⁰` is triangular with diagonal `αⁱ β^(10-i)`.
-/

@[expose] public section

open Polynomial Matrix

namespace RamanujanPetersson

/-- **Node G-SYM.** -/
theorem exists_symTenRep (K : Type*) [Field K] [TopologicalSpace K] [IsTopologicalRing K] :
    ∃ σ : GL (Fin 2) K →* GL (Fin 11) K, Continuous σ ∧
      ∀ (g : GL (Fin 2) K) (φ : K →+* ℂ) (α β : ℂ),
        (g : Matrix (Fin 2) (Fin 2) K).charpoly.map φ = (Polynomial.X - C α) * (Polynomial.X - C β) →
        ((σ g : GL (Fin 11) K) : Matrix (Fin 11) (Fin 11) K).charpoly.map φ =
          ∏ i ∈ Finset.range 11, (Polynomial.X - C (α ^ i * β ^ (10 - i) / (α * β) ^ 5)) := by
  classical
  let u : GL (Fin 2) K → Kˣ := fun g => ((Matrix.GeneralLinearGroup.det g)⁻¹) ^ 5
  have hu : ∀ g h, u (g * h) = u g * u h := by
    intro g h; simp [u, mul_pow, mul_inv, mul_comm]
  let σ0 : GL (Fin 2) K →* Matrix (Fin 11) (Fin 11) K :=
    { toFun := fun g => ((u g : Kˣ) : K) • SymPow.symPowMatrix 10 (g : Matrix (Fin 2) (Fin 2) K)
      map_one' := by simp [u, SymPow.symPowMatrix_one]
      map_mul' := by
        intro g h
        simp only [hu, Units.val_mul, Units.val_mul, SymPow.symPowMatrix_mul]
        rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul] }
  have hσ0 : ∀ g, σ0 g = ((u g : Kˣ) : K) • SymPow.symPowMatrix 10 (g : Matrix (Fin 2) (Fin 2) K) :=
    fun _ => rfl
  refine ⟨σ0.toHomUnits, ?_, ?_⟩
  · -- continuity
    have hdet : Continuous (fun g : GL (Fin 2) K => Matrix.GeneralLinearGroup.det g) := by
      rw [Units.continuous_iff]
      refine ⟨?_, ?_⟩
      · have : Continuous fun g : GL (Fin 2) K => ((g : Matrix (Fin 2) (Fin 2) K)).det :=
          Continuous.matrix_det Units.continuous_val
        have e : (Units.val ∘ fun g : GL (Fin 2) K => Matrix.GeneralLinearGroup.det g) =
            fun g : GL (Fin 2) K => ((g : Matrix (Fin 2) (Fin 2) K)).det := funext fun g => by simp
        rw [e]; exact this
      · have : Continuous fun g : GL (Fin 2) K => (((g⁻¹ : GL (Fin 2) K) : Matrix (Fin 2) (Fin 2) K)).det :=
          Continuous.matrix_det (Units.continuous_val.comp continuous_inv)
        simpa using this
    have hu_c : Continuous u := (hdet.inv).pow 5
    have hσ0c : Continuous σ0 := by
      have : Continuous fun g : GL (Fin 2) K =>
          ((u g : Kˣ) : K) • SymPow.symPowMatrix 10 (g : Matrix (Fin 2) (Fin 2) K) :=
        (Units.continuous_val.comp hu_c).smul
          ((SymPow.continuous_symPowMatrix 10).comp Units.continuous_val)
      exact this
    rw [Units.continuous_iff]
    refine ⟨?_, ?_⟩
    · exact hσ0c
    · have := hσ0c.comp (continuous_inv (G := GL (Fin 2) K))
      convert this using 1
      funext g
      simp [← map_inv]
  · intro g φ α β hcp
    have hcp' : ((g : Matrix (Fin 2) (Fin 2) K).map φ).charpoly = (Polynomial.X - C α) * (Polynomial.X - C β) := by
      rw [Matrix.charpoly_map]; exact hcp
    have hdet : φ (g : Matrix (Fin 2) (Fin 2) K).det = α * β := by
      have h1 := Matrix.det_eq_sign_charpoly_coeff ((g : Matrix (Fin 2) (Fin 2) K).map φ)
      rw [hcp'] at h1
      have h2 := RingHom.map_det φ (g : Matrix (Fin 2) (Fin 2) K)
      rw [RingHom.mapMatrix_apply] at h2
      rw [h2, h1]
      simp [Polynomial.mul_coeff_zero]
    have hc : φ ((u g : Kˣ) : K) = ((α * β)⁻¹) ^ 5 := by
      simp only [u, Units.val_pow_eq_pow_val, Units.val_inv_eq_inv_val, map_pow, map_inv₀]
      rw [Matrix.GeneralLinearGroup.val_det_apply, hdet]
    rw [MonoidHom.coe_toHomUnits, hσ0, ← Matrix.charpoly_map]
    have hmap : ((((u g : Kˣ) : K)) • SymPow.symPowMatrix 10 (g : Matrix (Fin 2) (Fin 2) K)).map φ =
        φ ((u g : Kˣ) : K) • SymPow.symPowMatrix 10 ((g : Matrix (Fin 2) (Fin 2) K).map φ) := by
      rw [SymPow.symPowMatrix_map]; ext i j; simp
    rw [hmap, SymPow.charpoly_smul_symPow 10 _ α β _ hcp', hc]
    refine Finset.prod_congr rfl fun i _ => ?_
    congr 2
    field_simp

end RamanujanPetersson
