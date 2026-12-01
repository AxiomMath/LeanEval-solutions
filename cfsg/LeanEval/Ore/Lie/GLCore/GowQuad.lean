module

public import LeanEval.Ore.Lie.GLCore.Master
public import LeanEval.Ore.Lie.GLCore.SplitGe4
public import Mathlib.FieldTheory.ChevalleyWarning
public import Mathlib.LinearAlgebra.Matrix.Adjugate

/-!
# `gow_quad`: SL₂ over a finite field, factorisation with irreducible quadratic charpoly

Every `A ∈ SL₂(K)` with no eigenvalue in `K` (or `A = 1`) is `B * E` with `B`, `E⁻¹` of charpoly `φ`,
for every irreducible quadratic `φ`.  The existence of `B` is a conic with anisotropic quadratic
part; a point comes from Chevalley–Warning.
-/

public section

namespace CFSG.LeanEval.Ore.GLCore

open Matrix Polynomial

variable {K : Type*} [Field K]

open MvPolynomial in
theorem quad_nontrivial_zero [Finite K] (α β γ δ ε ζ : K) :
    ∃ v : Fin 3 → K, v ≠ 0 ∧
      α * v 0 ^ 2 + β * v 1 ^ 2 + γ * v 2 ^ 2 + δ * v 0 * v 1 + ε * v 0 * v 2 + ζ * v 1 * v 2 = 0 := by
  classical
  haveI := Fintype.ofFinite K
  obtain ⟨p, hp⟩ := CharP.exists K
  have hprime : p.Prime := CharP.char_is_prime K p
  let P : MvPolynomial (Fin 3) K :=
    MvPolynomial.C α * MvPolynomial.X 0 * MvPolynomial.X 0 + MvPolynomial.C β * MvPolynomial.X 1 * MvPolynomial.X 1 + MvPolynomial.C γ * MvPolynomial.X 2 * MvPolynomial.X 2 + MvPolynomial.C δ * MvPolynomial.X 0 * MvPolynomial.X 1 + MvPolynomial.C ε * MvPolynomial.X 0 * MvPolynomial.X 2 +
      MvPolynomial.C ζ * MvPolynomial.X 1 * MvPolynomial.X 2
  have hterm : ∀ (a : K) (i j : Fin 3), (MvPolynomial.C a * MvPolynomial.X i * MvPolynomial.X j : MvPolynomial (Fin 3) K).totalDegree ≤ 2 := by
    intro a i j
    calc (MvPolynomial.C a * MvPolynomial.X i * MvPolynomial.X j : MvPolynomial (Fin 3) K).totalDegree
        ≤ (MvPolynomial.C a * MvPolynomial.X i).totalDegree + (MvPolynomial.X j : MvPolynomial (Fin 3) K).totalDegree := totalDegree_mul _ _
      _ ≤ ((MvPolynomial.C a : MvPolynomial (Fin 3) K).totalDegree + (MvPolynomial.X i : MvPolynomial (Fin 3) K).totalDegree)
          + (MvPolynomial.X j : MvPolynomial (Fin 3) K).totalDegree := by
            gcongr; exact totalDegree_mul _ _
      _ ≤ 2 := by simp [MvPolynomial.totalDegree_C, MvPolynomial.totalDegree_X]
  have hadd : ∀ {p q : MvPolynomial (Fin 3) K}, p.totalDegree ≤ 2 → q.totalDegree ≤ 2 →
      (p + q).totalDegree ≤ 2 := fun hp hq => (totalDegree_add _ _).trans (max_le hp hq)
  have hP : P.totalDegree < Fintype.card (Fin 3) := by
    have : P.totalDegree ≤ 2 :=
      hadd (hadd (hadd (hadd (hadd (hterm _ _ _) (hterm _ _ _)) (hterm _ _ _)) (hterm _ _ _))
        (hterm _ _ _)) (hterm _ _ _)
    simp only [Fintype.card_fin]; omega
  have hdvd := char_dvd_card_solutions p hP
  have hpos : 0 < Fintype.card { x : Fin 3 → K // eval x P = 0 } := by
    apply Fintype.card_pos_iff.mpr
    exact ⟨⟨0, by simp [P]⟩⟩
  have hge : 2 ≤ Fintype.card { x : Fin 3 → K // eval x P = 0 } :=
    le_trans hprime.two_le (Nat.le_of_dvd hpos hdvd)
  obtain ⟨⟨x, hx⟩, ⟨y, hy⟩, hxy⟩ := Fintype.one_lt_card_iff.mp hge
  by_cases hx0 : x = 0
  · refine ⟨y, ?_, ?_⟩
    · rintro rfl; exact hxy (by subst hx0; rfl)
    · simpa [P, MvPolynomial.eval_add, MvPolynomial.eval_mul, pow_two, mul_assoc] using hy
  · refine ⟨x, hx0, ?_⟩
    simp only [P, map_add, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X] at hx
    linear_combination hx


theorem exists_B_entries [Finite K] (a b c d τ m : K) (hdet : a * d - b * c = 1)
    (hno : ∀ l : K, (a - l) * (d - l) - b * c ≠ 0) :
    ∃ p q r u : K, p + u = τ ∧ p * u - q * r = m ∧ d * p - b * r - c * q + a * u = τ := by
  have hc : c ≠ 0 := by
    intro h
    exact hno a (by rw [h]; ring)
  obtain ⟨v, hv, heq⟩ := quad_nontrivial_zero (-c * m) (-c) b (c * τ) ((1 - a) * τ) (-(d - a))
  have hz : v 0 ≠ 0 := by
    intro hz0
    rw [hz0] at heq
    have heq' : -c * v 1 ^ 2 + b * v 2 ^ 2 - (d - a) * v 1 * v 2 = 0 := by linear_combination heq
    by_cases hr : v 2 = 0
    · have hp : v 1 ≠ 0 := by
        intro hp
        apply hv
        ext i; fin_cases i <;> simp [hz0, hp, hr]
      rw [hr] at heq'
      exact hc (by
        have : c * v 1 ^ 2 = 0 := by linear_combination -heq'
        exact (mul_eq_zero.mp this).resolve_right (pow_ne_zero _ hp))
    · set x := v 1 / v 2 with hxdef
      have hx : c * x ^ 2 + (d - a) * x - b = 0 := by
        rw [hxdef]; field_simp; linear_combination -heq'
      exact hno (c * x + d) (by linear_combination c * hx)
  set p' := v 1 / v 0 with hp'
  set r' := v 2 / v 0 with hr'
  have hF : -c * m + (-c) * p' ^ 2 + b * r' ^ 2 + c * τ * p' + (1 - a) * τ * r'
      - (d - a) * p' * r' = 0 := by
    rw [hp', hr']; field_simp; linear_combination heq
  clear_value p' r'
  refine ⟨p', (d * p' - b * r' + a * (τ - p') - τ) / c, r', τ - p', by ring, ?_, ?_⟩
  · apply mul_left_cancel₀ hc
    field_simp
    linear_combination hF
  · field_simp
    ring


theorem det_ne_zero_of_two_le_rank (M : Matrix (Fin 2) (Fin 2) K) (h : 2 ≤ M.rank) :
    M.det ≠ 0 := by
  intro hd
  obtain ⟨v, hv, hMv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hd
  have hrn := LinearMap.finrank_range_add_finrank_ker (M.mulVecLin)
  have hk : 0 < Module.finrank K (LinearMap.ker M.mulVecLin) := by
    apply Module.finrank_pos_iff_exists_ne_zero.mpr
    exact ⟨⟨v, by simpa using hMv⟩, fun h0 => hv (by simpa using congrArg Subtype.val h0)⟩
  have : Module.finrank K (Fin 2 → K) = 2 := by simp
  have hr : M.rank = Module.finrank K (LinearMap.range M.mulVecLin) := rfl
  omega

theorem monic_quad_form {φ : K[X]} (hm : φ.Monic) (hd : φ.natDegree = 2) :
    φ = X ^ 2 - C (-φ.coeff 1) * X + C (φ.coeff 0) := by
  ext n
  have h2 : φ.coeff 2 = 1 := by
    have := hm.coeff_natDegree; rwa [hd] at this
  rcases n with _ | _ | _ | n
  · simp
  · simp [coeff_X, coeff_C]
  · simp [coeff_X, coeff_C, h2]
  · have : φ.coeff (n + 3) = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
    simp [this, coeff_X, coeff_C, coeff_X_pow]

theorem isCyc_fin_two {φ : K[X]} (hφ : Irreducible φ) (M : Matrix (Fin 2) (Fin 2) K) (τ m : K)
    (hφe : φ = X ^ 2 - C τ * X + C m) (htr : M.trace = τ) (hdet : M.det = m) : IsCyc M φ := by
  have hc : M.charpoly = φ := by rw [Matrix.charpoly_fin_two, htr, hdet, hφe]
  refine ⟨hc, ?_⟩
  have hmon : φ.Monic := by rw [← hc]; exact M.charpoly_monic
  have := minpoly.eq_of_irreducible_of_monic hφ (by rw [← hc]; exact Matrix.aeval_self_charpoly M) hmon
  exact this.symm

theorem cycFact_of_pair {φ : K[X]} (A B : Matrix (Fin 2) (Fin 2) K) (hA : A.det = 1)
    (hB : IsUnit B.det) (hBc : IsCyc B φ) (hFc : IsCyc (A⁻¹ * B) φ) : CycFact φ A := by
  have hAu : IsUnit A.det := by rw [hA]; exact isUnit_one
  have hAA : A * A⁻¹ = 1 := Matrix.mul_nonsing_inv _ hAu
  have hAA' : A⁻¹ * A = 1 := Matrix.nonsing_inv_mul _ hAu
  have hBB : B * B⁻¹ = 1 := Matrix.mul_nonsing_inv _ hB
  have hBB' : B⁻¹ * B = 1 := Matrix.nonsing_inv_mul _ hB
  refine ⟨B, B⁻¹ * A, ?_, ?_, hBc, ?_⟩
  · have : (B⁻¹ * A) * (A⁻¹ * B) = 1 := by
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc A, hAA, Matrix.one_mul, hBB']
    have h := congrArg Matrix.det this
    rw [Matrix.det_mul, Matrix.det_one] at h
    exact IsUnit.of_mul_eq_one _ h
  · rw [← Matrix.mul_assoc, hBB, Matrix.one_mul]
  · rw [Matrix.mul_inv_rev, Matrix.nonsing_inv_nonsing_inv _ hB]; exact hFc

theorem gow_quad [Finite K] {φ : K[X]} (hφ : Irreducible φ) (hm : φ.Monic) (hd : φ.natDegree = 2)
    (A : Matrix (Fin 2) (Fin 2) K) (hA : A.det = 1) (hG : GoodG A) : CycFact φ A := by
  set τ : K := -φ.coeff 1 with hτ
  set m : K := φ.coeff 0 with hmdef
  have hφe := monic_quad_form hm hd
  have hm0 : m ≠ 0 := coeff_zero_ne_of_irred hφ hd (le_refl 2)
  have hdetA : A 0 0 * A 1 1 - A 0 1 * A 1 0 = 1 := by rw [← hA, Matrix.det_fin_two]
  have hinv : A⁻¹ = A.adjugate := by
    rw [Matrix.inv_def, hA]; simp
  -- reduce to existence of B
  suffices hB : ∃ B : Matrix (Fin 2) (Fin 2) K, B.trace = τ ∧ B.det = m ∧ (A⁻¹ * B).trace = τ by
    obtain ⟨B, h1, h2, h3⟩ := hB
    have hdF : (A⁻¹ * B).det = m := by
      rw [Matrix.det_mul, hinv, Matrix.det_adjugate, hA]; simp [h2]
    exact cycFact_of_pair A B hA (by rw [h2]; exact isUnit_iff_ne_zero.mpr hm0)
      (isCyc_fin_two hφ B τ m hφe h1 h2) (isCyc_fin_two hφ _ τ m hφe h3 hdF)
  rcases hG with rfl | hno
  · refine ⟨!![0, -m; 1, τ], ?_, ?_, ?_⟩ <;> simp [Matrix.trace_fin_two, Matrix.det_fin_two]
  · have hno' : ∀ l : K, (A 0 0 - l) * (A 1 1 - l) - A 0 1 * A 1 0 ≠ 0 := by
      intro l
      have := det_ne_zero_of_two_le_rank _ (hno l)
      rw [Matrix.det_fin_two] at this
      simpa [Matrix.one_apply] using this
    obtain ⟨p, q, r, u, h1, h2, h3⟩ :=
      exists_B_entries (A 0 0) (A 0 1) (A 1 0) (A 1 1) τ m hdetA hno'
    refine ⟨!![p, q; r, u], ?_, ?_, ?_⟩
    · simpa [Matrix.trace_fin_two] using h1
    · rw [Matrix.det_fin_two]; simpa using h2
    · rw [hinv, Matrix.adjugate_fin_two]
      simp [Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two]
      linear_combination h3

end CFSG.LeanEval.Ore.GLCore
