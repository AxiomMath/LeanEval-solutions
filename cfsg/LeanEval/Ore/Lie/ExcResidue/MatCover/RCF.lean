module

public import LeanEval.Ore.Lie.ExcResidue.MatCover.RCFBasis
public import Mathlib.LinearAlgebra.Matrix.Basis
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-!
# Rational canonical form for matrices

Every square matrix over a field is conjugate to a block-diagonal matrix of companion matrices of prime
powers `pᵢ^eᵢ` of monic irreducibles (`rcf`), after relabelling blocks (`relabel_blocks`).  Used by the
matrix-cover certificates.
-/

open Polynomial Module CFSG.LeanEval.Ore.ExcResidue

public section
noncomputable section
variable {K : Type} [Field K]
namespace CFSG.LeanEval.Ore.ExcResidue

lemma relabel_blocks {ι' ι : Type} [Fintype ι'] [DecidableEq ι'] [Fintype ι] [DecidableEq ι]
    (τ : ι' → ι) (hτ : Function.Injective τ) {d : ι → ℕ}
    (hs : ∀ i, 0 < d i → i ∈ Set.range τ) (M : ∀ i, Matrix (Fin (d i)) (Fin (d i)) K) :
    ∃ θ : (Σ k, Fin (d (τ k))) ≃ (Σ i, Fin (d i)),
      Matrix.blockDiagonal' (fun k => M (τ k)) = (Matrix.blockDiagonal' M).submatrix θ θ := by
  have hb : Function.Bijective (fun x : (Σ k, Fin (d (τ k))) => (⟨τ x.1, x.2⟩ : Σ i, Fin (d i))) := by
    constructor
    · rintro ⟨k, a⟩ ⟨l, c⟩ h
      have h1 : τ k = τ l := congrArg Sigma.fst h
      obtain rfl := hτ h1
      simpa using h
    · rintro ⟨i, a⟩
      obtain ⟨k, rfl⟩ := hs i (lt_of_le_of_lt (Nat.zero_le _) a.isLt)
      exact ⟨⟨k, a⟩, rfl⟩
  refine ⟨Equiv.ofBijective _ hb, ?_⟩
  ext ⟨k, a⟩ ⟨l, c⟩
  simp only [Matrix.submatrix_apply, Equiv.ofBijective_apply]
  by_cases h : k = l
  · subst h
    simp
  · have : τ k ≠ τ l := fun h' => h (hτ h')
    rw [Matrix.blockDiagonal'_apply_ne _ _ _ h, Matrix.blockDiagonal'_apply_ne _ _ _ this]

/-- Rational canonical form. -/
theorem rcf {n : ℕ} (A : Matrix (Fin n) (Fin n) K) :
    ∃ (r : ℕ) (p : Fin r → K[X]) (e : Fin r → ℕ)
      (σ : Fin n ≃ Σ i : Fin r, Fin ((p i) ^ (e i)).natDegree) (P : (Matrix (Fin n) (Fin n) K)ˣ),
      (∀ i, Irreducible (p i) ∧ (p i).Monic ∧ 0 < e i) ∧
      (P : Matrix (Fin n) (Fin n) K) * A * (↑P⁻¹ : Matrix (Fin n) (Fin n) K) =
        (Matrix.blockDiagonal' fun i => compMat ((p i) ^ (e i))).submatrix σ σ := by
  classical
  obtain ⟨ι, hι, hdι, p, e, hp, b, hb⟩ := rcf_basis (Matrix.toLin' A)
  -- keep only the indices with positive exponent
  let ι' := {i : ι // 0 < e i}
  let τ0 : Fin (Fintype.card ι') ≃ ι' := (Fintype.equivFin ι').symm
  let τ : Fin (Fintype.card ι') → ι := fun k => (τ0 k).1
  have hτ : Function.Injective τ := fun k l h => τ0.injective (Subtype.ext h)
  have hs : ∀ i, 0 < ((p i) ^ (e i)).natDegree → i ∈ Set.range τ := by
    intro i hi
    have he : 0 < e i := by
      rcases Nat.eq_zero_or_pos (e i) with h | h
      · rw [h] at hi; simp at hi
      · exact h
    exact ⟨τ0.symm ⟨i, he⟩, by simp [τ]⟩
  obtain ⟨θ, hθ⟩ := relabel_blocks (K := K) τ hτ hs (fun i => compMat ((p i) ^ (e i)))
  set φ := Matrix.toLin' A with hφ
  let b' := b.reindex θ.symm
  have hb' : LinearMap.toMatrix b' b' φ = Matrix.blockDiagonal' (fun k => compMat ((p (τ k)) ^ (e (τ k)))) := by
    rw [hθ, ← hb]
    ext x y
    simp [b', LinearMap.toMatrix_apply, Basis.repr_reindex_apply]
  let s := Pi.basisFun K (Fin n)
  let σ0 := s.indexEquiv b'
  let c := b'.reindex σ0.symm
  have hc : LinearMap.toMatrix c c φ = (LinearMap.toMatrix b' b' φ).submatrix σ0 σ0 := by
    ext x y
    simp [c, LinearMap.toMatrix_apply, Basis.repr_reindex_apply]
  have hss : LinearMap.toMatrix s s φ = A := by
    rw [LinearMap.toMatrix_eq_toMatrix', hφ, LinearMap.toMatrix'_toLin']
  have h1 : c.toMatrix s * s.toMatrix c = 1 := Basis.toMatrix_mul_toMatrix_flip c s
  have h2 : s.toMatrix c * c.toMatrix s = 1 := Basis.toMatrix_mul_toMatrix_flip s c
  refine ⟨Fintype.card ι', fun k => p (τ k), fun k => e (τ k), σ0, ⟨c.toMatrix s, s.toMatrix c, h1, h2⟩,
    fun k => ⟨(hp _).1, (hp _).2, (τ0 k).2⟩, ?_⟩
  have := basis_toMatrix_mul_linearMap_toMatrix_mul_basis_toMatrix c s c s φ
  rw [hss, hc, hb'] at this
  exact this

end CFSG.LeanEval.Ore.ExcResidue
