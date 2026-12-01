module

public import LeanEval.DirichletWeyl.WeylBoundDraft.POS.Equiv.CuspSplitLattice
public import LeanEval.DirichletWeyl.WeylBoundDraft.TernaryThetaInvariant
public import LeanEval.DirichletWeyl.WeylBoundDraft.TernaryThetaOddSchwartz
public import LeanEval.DirichletWeyl.WeylBoundDraft.TernaryThetaSelectedDilation
public import LeanEval.DirichletWeyl.WeylBoundDraft.TernaryThetaRectangularEvenKernel

set_option maxSynthPendingDepth 3

/-!
# Geometry for CuspSplit II: the rational conjugation of a rectangular coset

For `g ∈ SL₂(ℤ)` the map `v ↦ conj g (dilate v)` of the trace-zero space is given by a rational
matrix `Tmat g`; hence `n ↦ conj σ⁻¹ (dilate (point M N s n))` is `c + A n` with rational `c`, `A`,
`det A ≠ 0`.
-/

@[expose] public section

noncomputable section
namespace DirichletWeylBound.POS.CuspGeom
open UpperHalfPlane Matrix TernaryTraceZero TernaryThetaInvariant TernaryThetaSelectedDilation
open scoped MatrixGroups

/-- The rational matrix of `v ↦ conj g (dilate v)`. -/
def Tmat (g : SL(2,ℤ)) : Matrix (Fin 3) (Fin 3) ℚ :=
  let a : ℚ := g 0 0
  let b : ℚ := g 0 1
  let c : ℚ := g 1 0
  let d : ℚ := g 1 1
  !![a * d + b * c, -2 * a * c, b * d / 2; -2 * a * b, 2 * a ^ 2, -b ^ 2 / 2;
    2 * c * d, -2 * c ^ 2, d ^ 2 / 2]

lemma Tmat_real (g : SL(2,ℤ)) (x : Fin 3 → ℚ) :
    conjugate (realMatrix g) (dilateVector (fun i => (x i : ℝ))) =
      fun i => ((Tmat g *ᵥ x) i : ℝ) := by
  funext i
  fin_cases i <;>
  · simp [conjugate, dilateVector, realMatrix, SpecialLinearGroup.map_apply_coe, Tmat,
      Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    ring

lemma Tmat_inj (g : SL(2,ℤ)) (x : Fin 3 → ℚ) (h : Tmat g *ᵥ x = 0) : x = 0 := by
  have h1 := Tmat_real g x
  rw [h] at h1
  have h2 : conjugate (realMatrix g)⁻¹ (conjugate (realMatrix g) (dilateVector (fun i => (x i : ℝ)))) =
      dilateVector (fun i => (x i : ℝ)) := by
    rw [← conjugate_mul, inv_mul_cancel, conjugate_one]
  rw [h1] at h2
  funext i
  have h3 := congrFun h2 i
  fin_cases i <;>
  · simp [conjugate, dilateVector] at h3 ⊢
    first
      | exact_mod_cast h3
      | exact_mod_cast h3.symm
      | (have h4 : ((x 2 : ℚ) : ℝ) = 0 := by linarith
         exact_mod_cast h4)

open TernaryThetaRectangularVectorKernel TernaryThetaRectangularDual TernaryThetaRectangularCosetArithmetic in
/-- The points `conj σ⁻¹ (dilate (point M N s n))` form an affine rational family `c + A n`. -/
theorem exists_affine (M N : ℕ) [NeZero M] [NeZero N]
    (s : TernaryThetaRectangularDiscriminant.Residues M N) (σ : SL(2,ℤ)) :
    ∃ (c : Fin 3 → ℚ) (A : Matrix (Fin 3) (Fin 3) ℚ), A.det ≠ 0 ∧ ∀ n : Fin 3 → ℤ,
      conjugate (realMatrix σ⁻¹) (dilateVector (point M N s n)) =
        fun i => ((c + A *ᵥ (fun j => (n j : ℚ))) i : ℝ) := by
  set cq : Fin 3 → ℚ := parameter M N (representative M N s) with hcq
  set Dm : Matrix (Fin 3) (Fin 3) ℚ := Matrix.diagonal ![(M : ℚ), 1, (N : ℚ)] with hDm
  have hDinj : ∀ y, Dm *ᵥ y = 0 → y = 0 := by
    intro y hy
    have hM : (M : ℚ) ≠ 0 := by exact_mod_cast NeZero.ne M
    have hN : (N : ℚ) ≠ 0 := by exact_mod_cast NeZero.ne N
    funext i
    have := congrFun hy i
    fin_cases i <;> (simp [hDm, Matrix.mulVec_diagonal, hM, hN] at this; exact this)
  refine ⟨Tmat σ⁻¹ *ᵥ cq, Tmat σ⁻¹ * Dm, ?_, ?_⟩
  · intro h
    obtain ⟨v, hv, hv0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h
    rw [← Matrix.mulVec_mulVec] at hv0
    exact hv (hDinj v (Tmat_inj _ _ hv0))
  · intro n
    have hp : point M N s n = fun i => ((cq + Dm *ᵥ (fun j => (n j : ℚ))) i : ℝ) := by
      rw [point_eq_shift]
      funext i
      fin_cases i <;> simp [hDm, realParameter, hcq, Matrix.mulVec_diagonal]
    rw [hp, Tmat_real, ← Matrix.mulVec_mulVec, Matrix.mulVec_add]

end DirichletWeylBound.POS.CuspGeom
