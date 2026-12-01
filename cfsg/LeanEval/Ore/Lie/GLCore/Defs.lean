module

public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
public import Mathlib.FieldTheory.Minpoly.Field
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# glcore: cyclic factorisations `A = B * E` (definitions)

`CycFact f A`: `A = B * E` with `B` and `E⁻¹` cyclic (minimal polynomial = characteristic polynomial)
of the same characteristic polynomial `f`.  Then `B ~ E⁻¹` in `GL` (`Bridge.lean`), so
`A = B * (g B g⁻¹)⁻¹`, which is what every small-field consumer needs (PSL, Ω, PSp, ...).

`PhiFact φ f A c0 r0` adds the side conditions of the φ-peel induction (`Step.lean`):
`c0 ∉ range φ(B)` and `r0` does not vanish on `ker φ(E⁻¹)`.
See `tasks/glcore_proof.md`.
-/

public section

namespace CFSG.LeanEval.Ore.GLCore

open Matrix Polynomial

variable {K : Type*} [Field K] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- `B` is cyclic with characteristic polynomial `f`. -/
@[expose] def IsCyc (B : Matrix ι ι K) (f : K[X]) : Prop :=
  B.charpoly = f ∧ minpoly K B = f

/-- `A = B * E`, `E` invertible, `B` and `E⁻¹` cyclic with characteristic polynomial `f`. -/
@[expose] def CycFact (f : K[X]) (A : Matrix ι ι K) : Prop :=
  ∃ B E : Matrix ι ι K, IsUnit E.det ∧ A = B * E ∧ IsCyc B f ∧ IsCyc E⁻¹ f

/-- `CycFact` together with the φ-side conditions: `c0 ∉ range φ(B)`, and `r0` is nonzero on
`ker φ(E⁻¹)`. -/
@[expose] def PhiFact (φ f : K[X]) (A : Matrix ι ι K) (c0 r0 : ι → K) : Prop :=
  ∃ B E : Matrix ι ι K, IsUnit E.det ∧ A = B * E ∧ IsCyc B f ∧ IsCyc E⁻¹ f ∧
    (∀ v, aeval B φ *ᵥ v ≠ c0) ∧ (∃ v, aeval E⁻¹ φ *ᵥ v = 0 ∧ r0 ⬝ᵥ v ≠ 0)

theorem PhiFact.cycFact {φ f : K[X]} {A : Matrix ι ι K} {c0 r0 : ι → K}
    (h : PhiFact φ f A c0 r0) : CycFact f A := by
  obtain ⟨B, E, hE, hA, hB, hE', -, -⟩ := h
  exact ⟨B, E, hE, hA, hB, hE'⟩

@[expose] noncomputable def conjAE (P Pi : Matrix ι ι K) (h1 : P * Pi = 1) (h2 : Pi * P = 1) :
    Matrix ι ι K ≃ₐ[K] Matrix ι ι K where
  toFun M := P * M * Pi
  invFun M := Pi * M * P
  left_inv M := by
    show Pi * (P * M * Pi) * P = M
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, h2, Matrix.one_mul, Matrix.mul_assoc, h2, Matrix.mul_one]
  right_inv M := by
    show P * (Pi * M * P) * Pi = M
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, h1, Matrix.one_mul, Matrix.mul_assoc, h1, Matrix.mul_one]
  map_mul' a b := by
    show P * (a * b) * Pi = P * a * Pi * (P * b * Pi)
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Pi P, h2, Matrix.one_mul]
  map_add' a b := by
    show P * (a + b) * Pi = P * a * Pi + P * b * Pi
    rw [Matrix.mul_add, Matrix.add_mul]
  commutes' c := by
    show P * (algebraMap K _ c) * Pi = algebraMap K _ c
    rw [Algebra.algebraMap_eq_smul_one]
    simp [h1]

theorem conjAE_apply (P Pi : Matrix ι ι K) (h1 : P * Pi = 1) (h2 : Pi * P = 1) (M) :
    conjAE P Pi h1 h2 M = P * M * Pi := rfl

theorem isCyc_conjM {B : Matrix ι ι K} {f : K[X]} (P Pi : Matrix ι ι K) (h1 : P * Pi = 1)
    (h2 : Pi * P = 1) (h : IsCyc B f) : IsCyc (P * B * Pi) f := by
  obtain ⟨hc, hm⟩ := h
  refine ⟨?_, ?_⟩
  · have := Matrix.charpoly_units_conj (⟨P, Pi, h1, h2⟩ : (Matrix ι ι K)ˣ) B
    have hPi : P⁻¹ = Pi := Matrix.inv_eq_right_inv h1
    simpa [hc, hPi] using this
  · rw [← conjAE_apply P Pi h1 h2, minpoly.algEquiv_eq, hm]

theorem inv_conj (P Pi E : Matrix ι ι K) (h1 : P * Pi = 1) (h2 : Pi * P = 1)
    (hE : IsUnit E.det) : (P * E * Pi)⁻¹ = P * E⁻¹ * Pi := by
  apply Matrix.inv_eq_right_inv
  have := Matrix.mul_nonsing_inv E hE
  calc P * E * Pi * (P * E⁻¹ * Pi) = P * (E * (Pi * P) * E⁻¹) * Pi := by simp only [Matrix.mul_assoc]
    _ = 1 := by rw [h2, Matrix.mul_one, this, Matrix.mul_one, h1]

theorem isUnit_det_conj (P Pi E : Matrix ι ι K) (h1 : P * Pi = 1) (h2 : Pi * P = 1)
    (hE : IsUnit E.det) : IsUnit (P * E * Pi).det := by
  have hP : IsUnit P.det := isUnit_iff_exists_inv.2 ⟨Pi.det, by rw [← det_mul, h1, det_one]⟩
  have hPi : IsUnit Pi.det := isUnit_iff_exists_inv.2 ⟨P.det, by rw [← det_mul, h2, det_one]⟩
  rw [det_mul, det_mul]; exact (hP.mul hE).mul hPi

/-- Conjugation invariance (`P` invertible with inverse `Pi`). -/
theorem PhiFact.conj {φ f : K[X]} {A : Matrix ι ι K} {c0 r0 : ι → K}
    (P Pi : Matrix ι ι K) (h1 : P * Pi = 1) (h2 : Pi * P = 1)
    (h : PhiFact φ f A c0 r0) : PhiFact φ f (P * A * Pi) (P *ᵥ c0) (r0 ᵥ* Pi) := by
  obtain ⟨B, E, hE, hA, hB, hE', hc, v, hv, hr⟩ := h
  have key : ∀ M : Matrix ι ι K, aeval (P * M * Pi) φ = P * aeval M φ * Pi := fun M => by
    rw [← conjAE_apply P Pi h1 h2, ← AlgEquiv.coe_algHom, Polynomial.aeval_algHom_apply]; rfl
  have hi := inv_conj P Pi E h1 h2 hE
  refine ⟨P * B * Pi, P * E * Pi, isUnit_det_conj P Pi E h1 h2 hE, ?_, isCyc_conjM P Pi h1 h2 hB,
    ?_, ?_, P *ᵥ v, ?_, ?_⟩
  · rw [hA]; simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Pi P, h2, Matrix.one_mul]
  · rw [hi]; exact isCyc_conjM P Pi h1 h2 hE'
  · intro w hw
    apply hc (Pi *ᵥ w)
    have h3 : Pi *ᵥ (P *ᵥ c0) = c0 := by rw [Matrix.mulVec_mulVec, h2, Matrix.one_mulVec]
    rw [key] at hw
    rw [← h3, ← hw]
    simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Pi P, h2, Matrix.one_mul]
  · rw [hi, key, Matrix.mulVec_mulVec]
    have : P * aeval E⁻¹ φ * Pi * P = P * aeval E⁻¹ φ := by
      simp only [Matrix.mul_assoc]; rw [h2, Matrix.mul_one]
    rw [this, ← Matrix.mulVec_mulVec, hv, Matrix.mulVec_zero]
  · rw [Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, h2, Matrix.vecMul_one]
    exact hr

theorem CycFact.conj {f : K[X]} {A : Matrix ι ι K}
    (P Pi : Matrix ι ι K) (h1 : P * Pi = 1) (h2 : Pi * P = 1)
    (h : CycFact f A) : CycFact f (P * A * Pi) := by
  obtain ⟨B, E, hE, hA, hB, hE'⟩ := h
  refine ⟨P * B * Pi, P * E * Pi, isUnit_det_conj P Pi E h1 h2 hE, ?_, isCyc_conjM P Pi h1 h2 hB, ?_⟩
  · rw [hA]; simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Pi P, h2, Matrix.one_mul]
  · rw [inv_conj P Pi E h1 h2 hE]; exact isCyc_conjM P Pi h1 h2 hE'

theorem isCyc_reindex {κ : Type*} [Fintype κ] [DecidableEq κ] (e : ι ≃ κ) {B : Matrix ι ι K}
    {f : K[X]} (h : IsCyc B f) : IsCyc (Matrix.reindex e e B) f := by
  obtain ⟨hc, hm⟩ := h
  refine ⟨?_, ?_⟩
  · rw [Matrix.charpoly_reindex, hc]
  · have := minpoly.algEquiv_eq (Matrix.reindexAlgEquiv K K e) B
    simpa [Matrix.reindexAlgEquiv_apply, hm] using this

theorem reindex_inv {κ : Type*} [Fintype κ] [DecidableEq κ] (e : ι ≃ κ) (E : Matrix ι ι K) :
    (Matrix.reindex e e E)⁻¹ = Matrix.reindex e e E⁻¹ := by
  simp [Matrix.reindex_apply, Matrix.inv_submatrix_equiv]

theorem aeval_reindex {κ : Type*} [Fintype κ] [DecidableEq κ] (e : ι ≃ κ) (M : Matrix ι ι K)
    (p : K[X]) : aeval (Matrix.reindex e e M) p = Matrix.reindex e e (aeval M p) := by
  have := Polynomial.aeval_algHom_apply (Matrix.reindexAlgEquiv K K e).toAlgHom M p
  simpa [Matrix.reindexAlgEquiv_apply] using this

/-- Reindexing invariance. -/
theorem PhiFact.reindex {κ : Type*} [Fintype κ] [DecidableEq κ] (e : ι ≃ κ) {φ f : K[X]}
    {A : Matrix ι ι K} {c0 r0 : ι → K} (h : PhiFact φ f A c0 r0) :
    PhiFact φ f (Matrix.reindex e e A) (c0 ∘ e.symm) (r0 ∘ e.symm) := by
  obtain ⟨B, E, hE, hA, hB, hE', hc, v, hv, hr⟩ := h
  refine ⟨Matrix.reindex e e B, Matrix.reindex e e E, ?_, ?_, isCyc_reindex e hB, ?_, ?_,
    v ∘ e.symm, ?_, ?_⟩
  · simpa [Matrix.reindex_apply, Matrix.det_submatrix_equiv_self] using hE
  · rw [hA]; simp [Matrix.reindex_apply, Matrix.submatrix_mul_equiv]
  · rw [reindex_inv]; exact isCyc_reindex e hE'
  · intro w hw
    apply hc (w ∘ e)
    rw [aeval_reindex] at hw
    ext i
    have := congrFun hw (e i)
    simpa [Matrix.reindex_apply, Matrix.mulVec, dotProduct, Function.comp_def,
      ← e.sum_comp] using this
  · rw [reindex_inv, aeval_reindex]
    ext i
    have := congrFun hv (e.symm i)
    simpa [Matrix.reindex_apply, Matrix.mulVec, dotProduct, Function.comp_def,
      ← e.symm.sum_comp] using this
  · intro hz; apply hr
    have : (r0 ∘ e.symm) ⬝ᵥ (v ∘ e.symm) = r0 ⬝ᵥ v := by
      unfold dotProduct; exact Equiv.sum_comp e.symm (fun i => r0 i * v i)
    rw [← this]; exact hz

theorem CycFact.reindex {κ : Type*} [Fintype κ] [DecidableEq κ] (e : ι ≃ κ) {f : K[X]}
    {A : Matrix ι ι K} (h : CycFact f A) : CycFact f (Matrix.reindex e e A) := by
  obtain ⟨B, E, hE, hA, hB, hE'⟩ := h
  refine ⟨Matrix.reindex e e B, Matrix.reindex e e E, ?_, ?_, isCyc_reindex e hB, ?_⟩
  · simpa [Matrix.reindex_apply, Matrix.det_submatrix_equiv_self] using hE
  · rw [hA]; simp [Matrix.reindex_apply, Matrix.submatrix_mul_equiv]
  · rw [reindex_inv]; exact isCyc_reindex e hE'

end CFSG.LeanEval.Ore.GLCore
