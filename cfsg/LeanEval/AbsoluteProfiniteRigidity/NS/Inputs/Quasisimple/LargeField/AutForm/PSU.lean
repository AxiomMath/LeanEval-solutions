module

public import CFSG.LocalAnalysis.ComponentInitial.UnitaryDiagonalOuterOrder

/-!
# Aut-form for `PSU_n(q)`, `n ≥ 3` (node `lf-autform`)

Model: `primeFormP h 1 = SU_n(K)/Z` for the identity Gram matrix (`≃* unitaryPSU h n` in corpus).
Corpus: `unitary_prime_form_full_semilinear_realization` — every automorphism is
`primeFormConjHom A * primeFormFieldHom φ` with `A ∈ GU_n`.
-/

public section

namespace NikolovSegal.Quasisimple.LargeField.AutForm

open Matrix CFSG.ClassicalGroups.UnitaryFlag CFSG.LocalAnalysis.ComponentInitial
  CFSG.LocalAnalysis.ComponentInitial.UnitaryHigher

variable {p f : ℕ} {K : Type} [Field K] {n : ℕ} (h : UnitaryFieldData p f K)

/-- The diagonal matrix `diag(u, 1, …, 1)`. -/
@[expose] def afDiagOne (n : ℕ) (u : K) : Matrix (Fin n) (Fin n) K :=
  Matrix.diagonal fun i : Fin n => if i.val = 0 then u else 1

/-- Standard automorphisms of `PSU_n(K)` (identity-form model): conjugation by
`diag(u,1,…,1) ∈ GU_n` (`N(u) = 1`) times a field automorphism. -/
@[expose] def psuStd (h : UnitaryFieldData p f K) (n : ℕ) :
    Set (MulAut (primeFormP h ((1 : GL (Fin n) K) : Matrix (Fin n) (Fin n) K))) :=
  {γ | ∃ (u : K) (A : primeFormUnitary h ((1 : GL (Fin n) K) : Matrix (Fin n) (Fin n) K))
      (φ : K ≃+* K), ((A : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) = afDiagOne n u ∧
      γ = primeFormConjHom h _ A * primeFormFieldHom h (isPrimeFormGram_one (n := n)) φ}

theorem af_psu_std_form (hn : 3 ≤ n) (hq : ¬(n = 3 ∧ p ^ f = 2))
    (α : MulAut (primeFormP h ((1 : GL (Fin n) K) : Matrix (Fin n) (Fin n) K))) :
    ∃ γ ∈ psuStd h n, ∃ g : primeFormP h ((1 : GL (Fin n) K) : Matrix (Fin n) (Fin n) K),
      α = MulAut.conj g * γ := by
  classical
  obtain ⟨-, -, -, -, h5, -⟩ := unitary_prime_form_full_semilinear_realization h
    (isPrimeFormGram_one (n := n)) hn hq
  obtain ⟨φ, ⟨A, hA⟩, -⟩ := h5 α
  set u : Kˣ := Matrix.GeneralLinearGroup.det (A : GL (Fin n) K) with hu
  have hnorm : h.norm (u : K) = 1 :=
    by rw [hu, Matrix.GeneralLinearGroup.val_det_apply]; exact norm_det_eq_one h 1 A.2
  have hn0 : 0 < n := by omega
  have hdetD : (afDiagOne n (u : K)).det = u := by
    rw [afDiagOne, Matrix.det_diagonal, Finset.prod_eq_single (⟨0, hn0⟩ : Fin n)]
    · simp
    · intro i _ hi
      have : i.val ≠ 0 := fun h0 => hi (Fin.ext h0)
      simp [this]
    · simp
  set D : GL (Fin n) K := Matrix.GeneralLinearGroup.mkOfDetNeZero (afDiagOne n (u : K))
    (by rw [hdetD]; exact u.ne_zero) with hDdef
  have hDm : (D : Matrix (Fin n) (Fin n) K) = afDiagOne n (u : K) := rfl
  have hD : D ∈ primeFormUnitary h ((1 : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) := by
    rw [mem_primeFormUnitary, hDm, afDiagOne, Matrix.diagonal_map (map_zero h.bar),
      Matrix.diagonal_transpose, Units.val_one, Matrix.mul_one, Matrix.diagonal_mul_diagonal,
      ← Matrix.diagonal_one]
    congr 1
    funext i
    by_cases hi : i.val = 0
    · simp only [hi, if_true]
      rw [mul_comm]; exact hnorm
    · simp [hi]
  set D' : primeFormUnitary h ((1 : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) := ⟨D, hD⟩
  set B' := A * D'⁻¹ with hB'
  have hB'det : ((B' : GL (Fin n) K) : Matrix (Fin n) (Fin n) K).det = 1 := by
    have : Matrix.GeneralLinearGroup.det (B' : GL (Fin n) K) = 1 := by
      rw [hB', Subgroup.coe_mul, Subgroup.coe_inv, map_mul, map_inv]
      have hD'u : Matrix.GeneralLinearGroup.det D = u := Units.ext (by
        rw [Matrix.GeneralLinearGroup.val_det_apply, hDm, hdetD])
      change u * (Matrix.GeneralLinearGroup.det D)⁻¹ = 1
      rw [hD'u, mul_inv_cancel]
    have := congrArg Units.val this
    rwa [Matrix.GeneralLinearGroup.val_det_apply] at this
  have hinn := (mem_inner_primeFormP h _ (primeFormConjHom h _ B')).2
    ⟨⟨(B' : GL (Fin n) K), B'.2, hB'det⟩, rfl⟩
  obtain ⟨g, hg⟩ := hinn
  refine ⟨primeFormConjHom h _ D' * primeFormFieldHom h (isPrimeFormGram_one (n := n)) φ,
    ⟨u, D', φ, hDm, rfl⟩, g, ?_⟩
  rw [hA, show A = B' * D' by rw [hB']; group, map_mul, mul_assoc]
  congr 1
  exact hg.symm

end NikolovSegal.Quasisimple.LargeField.AutForm
