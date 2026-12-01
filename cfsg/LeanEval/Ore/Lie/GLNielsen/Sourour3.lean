module

public import LeanEval.Ore.Lie.PSL.Sourour
public import LeanEval.Ore.Lie.GLCore.Defs
import Mathlib.LinearAlgebra.Matrix.Charpoly.Minpoly
import Mathlib.LinearAlgebra.Eigenspace.Minpoly
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.LinearAlgebra.Eigenspace.Basic

/-!
# Nielsen/Sourour: factorisations with prescribed diagonalisable cyclic classes (piece S3-ge4)

`sourour_cyc`: a nonscalar `M ∈ GL_n(K)` with `det M = ∏ βᵢ γᵢ`, `βᵢ`, `γᵢ` pairwise distinct and
nonzero, is `B * E` with `B`, `E` cyclic of characteristic polynomials `∏ (X - βᵢ)`, `∏ (X - γᵢ)`.
`s3_ge4` is the `3 × 3` case with `f`, `g` given as products of three distinct linear factors.
-/

public section

namespace CFSG.LeanEval.Ore.GLNielsen

open Matrix Polynomial CFSG.LeanEval.Ore.GLCore

variable {K : Type*} [Field K] {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem root_minpoly {A : Matrix ι ι K} {r : K} (h : A.charpoly.IsRoot r) :
    (minpoly K A).IsRoot r := by
  have h1 : r ∈ spectrum K A := Matrix.mem_spectrum_iff_isRoot_charpoly.2 h
  have h2 : r ∈ spectrum K (Matrix.toLinAlgEquiv' A) := by
    rw [AlgEquiv.spectrum_eq]; exact h1
  have h3 := Module.End.hasEigenvalue_iff_mem_spectrum.2 h2
  have h4 := Module.End.hasEigenvalue_iff_isRoot.1 h3
  rwa [minpoly.algEquiv_eq] at h4

theorem isCyc_of_charpoly_distinct {n : ℕ} {T : Matrix ι ι K} (d : Fin n → K)
    (hd : Function.Injective d) (hT : T.charpoly = ∏ i, (X - C (d i))) :
    IsCyc T (∏ i, (X - C (d i))) := by
  refine ⟨hT, ?_⟩
  have hdvd : (∏ i, (X - C (d i))) ∣ minpoly K T := by
    refine Finset.prod_dvd_of_coprime ?_ fun i _ => ?_
    · intro i _ j _ hij
      exact Polynomial.pairwise_coprime_X_sub_C hd hij
    · have hroot : T.charpoly.IsRoot (d i) := by
        rw [hT, Polynomial.IsRoot, Polynomial.eval_prod]
        exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
      exact Polynomial.dvd_iff_isRoot.2 (root_minpoly hroot)
  have hdvd' : minpoly K T ∣ ∏ i, (X - C (d i)) := hT ▸ Matrix.minpoly_dvd_charpoly T
  have hm : (∏ i, (X - C (d i))).Monic := Polynomial.monic_prod_of_monic _ _ fun i _ => monic_X_sub_C _
  exact (eq_of_monic_of_associated (minpoly.monic (Matrix.isIntegral T)) hm
    (associated_of_dvd_dvd hdvd' hdvd))

theorem charpoly_lower {n : ℕ} {L : Matrix (Fin n) (Fin n) K} (hL : L.IsLowerTriangular) :
    L.charpoly = ∏ i, (X - C (L i i)) := by
  rw [← Matrix.charpoly_transpose]
  have : Lᵀ.IsUpperTriangular := by
    intro i j h
    exact hL h
  rw [Matrix.charpoly_of_isUpperTriangular _ this]
  simp

theorem sourour_cyc {m : ℕ} (β γ : Fin (m + 1) → K) (hβi : Function.Injective β)
    (hγi : Function.Injective γ) (hβ : ∀ i, β i ≠ 0) (hγ : ∀ i, γ i ≠ 0)
    (M : Matrix (Fin (m + 1)) (Fin (m + 1)) K) (hM : m = 0 ∨ ∀ c : K, M ≠ c • 1)
    (hdet : ∏ i, β i * γ i = M.det) :
    ∃ B E : Matrix (Fin (m + 1)) (Fin (m + 1)) K, M = B * E ∧
      IsCyc B (∏ i, (X - C (β i))) ∧ IsCyc E (∏ i, (X - C (γ i))) := by
  obtain ⟨P, L, U, hL, hU, hLd, hUd, hM'⟩ := CFSG.LeanEval.Ore.sourour m M β γ hβ hγ hM hdet
  have hPi : (P : Matrix (Fin (m + 1)) (Fin (m + 1)) K) *
      ((P⁻¹ : (Matrix (Fin (m + 1)) (Fin (m + 1)) K)ˣ) : Matrix (Fin (m + 1)) (Fin (m + 1)) K)
      = 1 := Units.mul_inv P
  have hiP : ((P⁻¹ : (Matrix (Fin (m + 1)) (Fin (m + 1)) K)ˣ) :
      Matrix (Fin (m + 1)) (Fin (m + 1)) K) * (P : Matrix (Fin (m + 1)) (Fin (m + 1)) K)
      = 1 := Units.inv_mul P
  have hLc : L.charpoly = ∏ i, (X - C (β i)) := by
    rw [charpoly_lower hL]; simp [hLd]
  have hUc : U.charpoly = ∏ i, (X - C (γ i)) := by
    rw [Matrix.charpoly_of_isUpperTriangular _ (fun i j h => hU h)]; simp [hUd]
  have hLcyc := isCyc_of_charpoly_distinct β hβi hLc
  have hUcyc := isCyc_of_charpoly_distinct γ hγi hUc
  refine ⟨↑P * L * ↑P⁻¹, ↑P * U * ↑P⁻¹, ?_, isCyc_conjM _ _ hPi hiP hLcyc, isCyc_conjM _ _ hPi hiP hUcyc⟩
  rw [hM']
  calc (P : Matrix _ _ K) * (L * U) * ↑P⁻¹
      = ↑P * L * (↑P⁻¹ * ↑P) * U * ↑P⁻¹ := by rw [hiP]; simp [Matrix.mul_assoc]
    _ = _ := by simp [Matrix.mul_assoc]

theorem inj_three {a b c : K} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    Function.Injective (![a, b, c] : Fin 3 → K) := by
  intro i j h
  fin_cases i <;> fin_cases j <;> simp at h ⊢ <;> first | rfl | (exfalso; tauto) | skip

/-- **S3-ge4.** `3 × 3`, both target classes have three distinct nonzero roots in `K`. -/
theorem s3_ge4 {a b c a' b' c' : K} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hab' : a' ≠ b') (hac' : a' ≠ c') (hbc' : b' ≠ c')
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (ha' : a' ≠ 0) (hb' : b' ≠ 0) (hc' : c' ≠ 0)
    {f g : K[X]} (hf : f = (X - C a) * (X - C b) * (X - C c))
    (hg : g = (X - C a') * (X - C b') * (X - C c'))
    (M : Matrix (Fin 3) (Fin 3) K) (hM : ∀ x : K, M ≠ x • 1)
    (hdet : M.det = f.coeff 0 * g.coeff 0) :
    ∃ B E : Matrix (Fin 3) (Fin 3) K, M = B * E ∧ IsCyc B f ∧ IsCyc E g := by
  have h0 : ∀ (x y z : K), ((X - C x) * (X - C y) * (X - C z) : K[X]).coeff 0 = -(x * y * z) := by
    intro x y z
    simp [Polynomial.mul_coeff_zero]
  obtain ⟨B, E, hBE, hB, hE⟩ := sourour_cyc (m := 2) ![a, b, c] ![a', b', c'] (inj_three hab hac hbc)
    (inj_three hab' hac' hbc') (by intro i; fin_cases i <;> simpa) (by intro i; fin_cases i <;> simpa)
    M (Or.inr hM) (by
      rw [hdet, hf, hg, h0, h0]
      simp [Fin.prod_univ_three]; ring)
  refine ⟨B, E, hBE, ?_, ?_⟩
  · rw [hf]; simpa [Fin.prod_univ_three] using hB
  · rw [hg]; simpa [Fin.prod_univ_three] using hE

end CFSG.LeanEval.Ore.GLNielsen
