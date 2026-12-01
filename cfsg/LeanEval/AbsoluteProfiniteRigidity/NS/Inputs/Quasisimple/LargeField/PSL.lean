module

public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.LargeField.Layers
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.LargeField.Sur
public import CFSG.LocalAnalysis.ComponentInitial.LinearHigherAutomorphismGeneration
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.LargeField.A.Assembly

/-!
# Node family `lf-A`: `PSL_n(K)`, `n ≥ 3` (pilot family)

Carrier `LinearFlag.projectiveSL n K`.  Corpus: `LinearFlag.automorphism_generation` gives
`α = conjAut A * fieldAut σ * dualAut ^ ε`.  Standard class `𝒜 = {fieldAut σ * dualAut ^ ε}`.
-/

public section

namespace NikolovSegal.Quasisimple.LargeField

open CFSG.LocalAnalysis.ComponentInitial CFSG.LocalAnalysis.ComponentInitial.LinearFlag

/-- Field × graph automorphisms of `PSL_n(K)`. -/
@[expose] def pslStd (n : ℕ) (K : Type) [Field K] : Set (MulAut (projectiveSL n K)) :=
  {γ | ∃ (σ : K ≃+* K) (ε : ℕ), ε ≤ 1 ∧ γ = fieldAut n K σ * dualAut n K ^ ε}

/-- The diagonal matrix `diag(t, 1, …, 1)` as an element of `GL_n(K)` (for `n = 0` it is `1`). -/
@[expose] def diagOne (n : ℕ) (K : Type) [Field K] (t : Kˣ) : GL (Fin n) K where
  val := Matrix.diagonal fun i : Fin n => if i.val = 0 then (t : K) else 1
  inv := Matrix.diagonal fun i : Fin n => if i.val = 0 then ((t⁻¹ : Kˣ) : K) else 1
  val_inv := by
    rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1; funext i; split_ifs <;> simp
  inv_val := by
    rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1; funext i; split_ifs <;> simp

theorem diagOne_det (n : ℕ) (hn : 0 < n) (K : Type) [Field K] (t : Kˣ) :
    (diagOne n K t : Matrix (Fin n) (Fin n) K).det = t := by
  change (Matrix.diagonal fun i : Fin n => if i.val = 0 then (t : K) else 1).det = t
  rw [Matrix.det_diagonal, Finset.prod_eq_single (⟨0, hn⟩ : Fin n)]
  · simp
  · intro i _ hi
    have : i.val ≠ 0 := fun h => hi (Fin.ext h)
    simp [this]
  · simp

/-- Diagonal automorphisms `conjAut diag(t,1,…,1)` times field × graph automorphisms of
`PSL_n(K)`: the standard class `𝒜`. -/
@[expose] def pslStdDiag (n : ℕ) (K : Type) [Field K] : Set (MulAut (projectiveSL n K)) :=
  {γ | ∃ (t : Kˣ) (σ : K ≃+* K) (ε : ℕ), ε ≤ 1 ∧
    γ = conjAut n K (diagOne n K t) * fieldAut n K σ * dualAut n K ^ ε}

/-- Conjugation by (the image in `GL_n` of) an element of `SL_n` is inner. -/
theorem conjAut_toGL (n : ℕ) (K : Type) [Field K] (S : Matrix.SpecialLinearGroup (Fin n) K) :
    conjAut n K (Matrix.SpecialLinearGroup.toGL S) = MulAut.conj (proj n K S) := by
  ext x
  obtain ⟨g, rfl⟩ := proj_surjective n K x
  rw [conjAut_proj, MulAut.conj_apply, ← map_mul, ← map_inv, ← map_mul]
  congr 1
  ext i j
  rw [coe_slConjugation]
  simp [Matrix.inv_def]

/-- Conjugation by a scalar matrix is trivial. -/
theorem conjAut_scalar (n : ℕ) (K : Type) [Field K] (c : Kˣ) (A : GL (Fin n) K)
    (hA : (A : Matrix (Fin n) (Fin n) K) = Matrix.scalar (Fin n) (c : K)) :
    conjAut n K A = 1 := by
  ext x
  obtain ⟨g, rfl⟩ := proj_surjective n K x
  rw [conjAut_proj]
  change _ = proj n K g
  congr 1
  ext i j
  have hinv : ((A⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) =
      Matrix.scalar (Fin n) ((c⁻¹ : Kˣ) : K) := by
    rw [Matrix.coe_units_inv, hA]
    refine Matrix.inv_eq_right_inv ?_
    rw [← map_mul, ← Units.val_mul, mul_inv_cancel]; simp
  rw [coe_slConjugation, hA, hinv]
  simp [Matrix.mul_apply, Matrix.scalar_apply, Matrix.diagonal_apply, mul_comm]

/-- (`lf-A-std`) Every automorphism is `conj g * γ` with `g` inner and `γ` a diagonal ×
field × graph automorphism (`conjAut diag(t,1,…,1) * fieldAut σ * dualAut ^ ε`). -/
theorem psl_std_form (n : ℕ) (hn : 3 ≤ n) (K : Type) [Field K] [Finite K]
    (β : MulAut (projectiveSL n K)) : ∃ γ ∈ pslStdDiag n K, ∃ g : projectiveSL n K,
      β = MulAut.conj g * γ := by
  obtain ⟨A, σ, ε, hε, h⟩ := (LinearFlag.automorphism_generation (K := K) hn).2 β
  have hn0 : 0 < n := by omega
  set t : Kˣ := Matrix.GeneralLinearGroup.det A with ht
  set d := diagOne n K t
  have hdU : Matrix.GeneralLinearGroup.det d = t :=
    Units.ext (by rw [Matrix.GeneralLinearGroup.val_det_apply]; exact diagOne_det n hn0 K t)
  have hU : Matrix.GeneralLinearGroup.det (A * d⁻¹) = 1 := by
    rw [map_mul, map_inv, hdU]; simp [ht]
  have hdet : ((A * d⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K).det = 1 := by
    have := congrArg Units.val hU
    rwa [Matrix.GeneralLinearGroup.val_det_apply] at this
  let S : Matrix.SpecialLinearGroup (Fin n) K := ⟨_, hdet⟩
  have hS : Matrix.SpecialLinearGroup.toGL S * d = A := by
    ext1; simp [S, Matrix.SpecialLinearGroup.toGL]
  refine ⟨conjAut n K d * fieldAut n K σ * dualAut n K ^ ε, ⟨t, σ, ε, hε, rfl⟩, proj n K S, ?_⟩
  rw [h, ← hS, map_mul, conjAut_toGL]
  simp only [mul_assoc]

/-- (`lf-A-core`) The mathematical core (NS2 Props 6.4, 6.7, 6.8 for type `A`, `q = 1`):
for large fields, any `M` automorphisms of the form `conjAut d * fieldAut σ * dualAut^ε`
can be corrected by *inner* automorphisms so that the twisted commutator sets cover. -/
theorem diag1_eq_diagOne (n : ℕ) (K : Type) [Field K] (t : Kˣ) :
    A.diag1 n K t = diagOne n K t := by
  apply Units.ext
  apply Matrix.ext
  intro a b
  simp only [A.diag1, A.diagGL, diagOne, Matrix.diagonal_apply]
  split_ifs <;> simp_all

theorem psl_core : ∃ K₀ M : ℕ, ∀ (n : ℕ), 3 ≤ n → ∀ (K : Type) [Field K] [Finite K],
    K₀ < Nat.card K → ∀ γ : Fin M → MulAut (projectiveSL n K), (∀ i, γ i ∈ pslStdDiag n K) →
    ∃ c : Fin M → projectiveSL n K, ∀ g : projectiveSL n K, ∃ x : Fin M → projectiveSL n K,
      g = prodFin fun i => twComm (MulAut.conj (c i) * γ i) (x i) := by
  obtain ⟨K₀, M, h⟩ := A.sl_core
  refine ⟨K₀, M, fun n hn K _ _ hK γ hγ => ?_⟩
  choose t σ ε hε hγe using hγ
  obtain ⟨c, hc⟩ := h n hn K hK t σ ε hε
  refine ⟨fun i => proj n K (c i), fun g => ?_⟩
  obtain ⟨x, hx⟩ := A.psl_cover_of_sl n M K
    (fun i => MulAut.conj (c i) * A.slStd n K (t i) (σ i) (ε i)) hc g
  refine ⟨x, ?_⟩
  rw [hx]
  congr 1
  funext i
  rw [map_mul, A.descend_conj, A.descend_slStd, hγe i, diag1_eq_diagOne]

theorem psl_autCover : ∃ K₀ M : ℕ, ∀ (n : ℕ), 3 ≤ n → ∀ (K : Type) [Field K] [Finite K],
    K₀ < Nat.card K → AutCover (projectiveSL n K) M := by
  obtain ⟨K₀, M, h⟩ := psl_core
  exact ⟨K₀, M, fun n hn K _ _ hK =>
    autCover_of_standard _ (fun β => by
      obtain ⟨γ, hγ, g, hg⟩ := psl_std_form n hn K β
      exact ⟨g, γ, hγ, hg⟩) M (h n hn K hK)⟩

end NikolovSegal.Quasisimple.LargeField
