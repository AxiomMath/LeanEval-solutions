module

public import Mathlib
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.LargeField.U.Std

/-!
# Elementary skew-hermitian matrices and the action of the standard automorphisms (node `lfU-terms`)
-/

public section

namespace NikolovSegal.Quasisimple.LargeField.U

open NikolovSegal.Quasisimple.Width.SU CFSG.ClassicalGroups.Unitary
open Matrix hiding J

variable {F : Type*} [Field F] {σ : F ≃+* F} {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- `x e_ab - σ(x) e_ba`. -/
@[expose] def offTerm (σ : F ≃+* F) (a b : ι) (x : F) : Matrix ι ι F :=
  Matrix.single a b x - Matrix.single b a (σ x)

/-- `x e_aa`. -/
@[expose] def diagTerm (a : ι) (x : F) : Matrix ι ι F := Matrix.single a a x

theorem offTerm_add (a b : ι) (x y : F) :
    offTerm σ a b (x + y) = offTerm σ a b x + offTerm σ a b y := by
  simp only [offTerm, map_add, Matrix.single_add]; abel

theorem offTerm_zero (a b : ι) : offTerm σ a b (0 : F) = 0 := by simp [offTerm]

theorem diagTerm_add (a : ι) (x y : F) : diagTerm a (x + y) = diagTerm a x + diagTerm a y := by
  simp only [diagTerm, Matrix.single_add]

theorem cj_offTerm (hσ : ∀ x, σ (σ x) = x) (a b : ι) (x : F) :
    cj σ (offTerm σ a b x) = - offTerm σ a b x := by
  ext p q
  simp only [cj, offTerm, Matrix.transpose_apply, Matrix.map_apply, Matrix.sub_apply,
    Matrix.single_apply, Matrix.neg_apply, apply_ite σ, map_zero, map_sub, hσ]
  simp only [and_comm]
  rw [neg_sub]

/-- `diag(d) · M^φ · diag(d)*`. -/
@[expose] def twM (σ : F ≃+* F) (d : ι → F) (φ : F ≃+* F) (M : Matrix ι ι F) : Matrix ι ι F :=
  diagonal d * M.map φ * cj σ (diagonal d)

theorem twM_apply (d : ι → F) (φ : F ≃+* F) (M : Matrix ι ι F) (p q : ι) :
    twM σ d φ M p q = d p * φ (M p q) * σ (d q) := by
  unfold twM
  rw [cj_diagonal, Matrix.mul_diagonal, Matrix.diagonal_mul]
  simp

theorem twM_add (d : ι → F) (φ : F ≃+* F) (M N : Matrix ι ι F) :
    twM σ d φ (M + N) = twM σ d φ M + twM σ d φ N := by
  ext p q; simp only [twM_apply, Matrix.add_apply, map_add]; ring

theorem twM_sub (d : ι → F) (φ : F ≃+* F) (M N : Matrix ι ι F) :
    twM σ d φ (M - N) = twM σ d φ M - twM σ d φ N := by
  ext p q; simp only [twM_apply, Matrix.sub_apply, map_sub]; ring

theorem twM_zero (d : ι → F) (φ : F ≃+* F) : twM σ d φ 0 = 0 := by
  ext p q; simp [twM_apply]

theorem twM_single (d : ι → F) (φ : F ≃+* F) (a b : ι) (x : F) :
    twM σ d φ (Matrix.single a b x) = Matrix.single a b (d a * φ x * σ (d b)) := by
  ext p q
  rw [twM_apply]
  by_cases h : a = p ∧ b = q
  · obtain ⟨rfl, rfl⟩ := h; simp
  · simp [Matrix.single_apply, h]

theorem twM_offTerm (hσ : ∀ x, σ (σ x) = x) (d : ι → F) (φ : F ≃+* F)
    (hφ : ∀ x, φ (σ x) = σ (φ x)) (a b : ι) (x : F) :
    twM σ d φ (offTerm σ a b x) = offTerm σ a b (d a * σ (d b) * φ x) := by
  unfold offTerm
  rw [twM_sub, twM_single, twM_single]
  congr 2
  · ring
  · simp only [map_mul, hσ, hφ]; ring

theorem twM_diagTerm (d : ι → F) (φ : F ≃+* F) (a : ι) (x : F) :
    twM σ d φ (diagTerm a x) = diagTerm a (d a * σ (d a) * φ x) := by
  unfold diagTerm
  rw [twM_single]
  congr 1; ring

/-- Additive version of `twM`. -/
@[expose] def twMHom (σ : F ≃+* F) (d : ι → F) (φ : F ≃+* F) : Matrix ι ι F →+ Matrix ι ι F where
  toFun := twM σ d φ
  map_zero' := twM_zero d φ
  map_add' := twM_add d φ

theorem twMHom_apply (d : ι → F) (φ : F ≃+* F) (M : Matrix ι ι F) :
    twMHom σ d φ M = twM σ d φ M := rfl

section Fin

variable {m : ℕ}

/-- The skew-hermitian matrix with strictly upper part `y`. -/
@[expose] def skewOff (σ : F ≃+* F) (y : Fin m → Fin m → F) : Matrix (Fin m) (Fin m) F :=
  Matrix.of fun p q => if p < q then y p q else if q < p then - σ (y q p) else 0

/-- Diagonal matrix. -/
@[expose] def skewDiag (z : Fin m → F) : Matrix (Fin m) (Fin m) F := Matrix.diagonal z

theorem skewOff_apply (y : Fin m → Fin m → F) (p q : Fin m) :
    skewOff σ y p q = if p < q then y p q else if q < p then - σ (y q p) else 0 := rfl

theorem skewOff_add (y y' : Fin m → Fin m → F) :
    skewOff σ (y + y') = skewOff σ y + skewOff σ y' := by
  ext p q
  simp only [skewOff_apply, Pi.add_apply, Matrix.add_apply, map_add]
  split_ifs <;> ring

theorem skewOff_zero : skewOff σ (0 : Fin m → Fin m → F) = 0 := by
  ext p q; simp [skewOff_apply]

/-- `skewOff` as an additive map. -/
@[expose] def skewOffHom (σ : F ≃+* F) : (Fin m → Fin m → F) →+ Matrix (Fin m) (Fin m) F where
  toFun := skewOff σ
  map_zero' := skewOff_zero
  map_add' := skewOff_add

theorem skewOff_sum {k : ℕ} (y : Fin k → Fin m → Fin m → F) :
    skewOff σ (∑ i, y i) = ∑ i, skewOff σ (y i) :=
  map_sum (skewOffHom σ) y Finset.univ

theorem skewDiag_add (z z' : Fin m → F) : skewDiag (z + z') = skewDiag z + skewDiag z' := by
  simp [skewDiag, Matrix.diagonal_add]

theorem skewDiag_zero : skewDiag (0 : Fin m → F) = 0 := by simp [skewDiag]

/-- `skewDiag` as an additive map. -/
@[expose] def skewDiagHom : (Fin m → F) →+ Matrix (Fin m) (Fin m) F where
  toFun := skewDiag
  map_zero' := skewDiag_zero
  map_add' := skewDiag_add

theorem skewDiag_sum {k : ℕ} (z : Fin k → Fin m → F) :
    skewDiag (∑ i, z i) = ∑ i, skewDiag (z i) :=
  map_sum skewDiagHom z Finset.univ

theorem cj_skewOff (hσ : ∀ x, σ (σ x) = x) (y : Fin m → Fin m → F) :
    cj σ (skewOff σ y) = - skewOff σ y := by
  ext p q
  simp only [cj, Matrix.transpose_apply, Matrix.map_apply, skewOff_apply, Matrix.neg_apply]
  rcases lt_trichotomy p q with h | h | h
  · simp [h, not_lt.mpr h.le, hσ]
  · subst h; simp
  · simp [h, not_lt.mpr h.le, hσ]

theorem cj_skewDiag (hσ : ∀ x, σ (σ x) = x) (z : Fin m → F) (hz : ∀ a, σ (z a) = - z a) :
    cj σ (skewDiag z) = - skewDiag z := by
  ext p q
  simp only [cj, Matrix.transpose_apply, Matrix.map_apply, skewDiag, Matrix.diagonal_apply,
    Matrix.neg_apply]
  by_cases h : q = p
  · subst h; simp [hz]
  · simp [h, Ne.symm h]

theorem twM_skewOff (hσ : ∀ x, σ (σ x) = x) (d : Fin m → F) (φ : F ≃+* F)
    (hφ : ∀ x, φ (σ x) = σ (φ x)) (y : Fin m → Fin m → F) :
    twM σ d φ (skewOff σ y) = skewOff σ (fun a b => d a * σ (d b) * φ (y a b)) := by
  ext p q
  rw [twM_apply, skewOff_apply, skewOff_apply]
  rcases lt_trichotomy p q with h | h | h
  · simp [h]; ring
  · subst h; simp
  · simp [h, not_lt.mpr h.le, hφ, hσ]; ring

theorem twM_skewDiag (d : Fin m → F) (φ : F ≃+* F) (z : Fin m → F) :
    twM σ d φ (skewDiag z) = skewDiag (fun a => d a * σ (d a) * φ (z a)) := by
  ext p q
  rw [twM_apply]
  simp only [skewDiag, Matrix.diagonal_apply]
  by_cases h : p = q
  · subst h; simp; ring
  · simp [h]

theorem skew_decomp (hσ : ∀ x, σ (σ x) = x) (S : Matrix (Fin m) (Fin m) F) (hS : cj σ S = -S) :
    S = skewOff σ (fun a b => S a b) + skewDiag (fun a => S a a) := by
  ext p q
  rw [Matrix.add_apply, skewOff_apply, skewDiag, Matrix.diagonal_apply]
  have hs : ∀ a b, σ (S b a) = - S a b := fun a b => by
    have := congrFun (congrFun hS a) b
    simpa [cj] using this
  rcases lt_trichotomy p q with h | h | h
  · simp [h, ne_of_lt h]
  · subst h; simp
  · simp [h, not_lt.mpr h.le, ne_of_gt h, hs]

end Fin

end NikolovSegal.Quasisimple.LargeField.U
