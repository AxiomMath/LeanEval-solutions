module

public import LeanEval.Ore.Lie.TrialityD4.RoutePTwQ3Field

/-!
# ³D₄(3) route P: the diagonalising data over a finite splitting field (`q3_field_data`)
-/

public noncomputable section

namespace CFSG.LeanEval.Ore.TrialityD4Core.Q3

open Matrix Polynomial CFSG.LieType.Chevalley
open scoped Kronecker

variable {K : Type} [Field K] [Finite K]

theorem deg_quad (t : K) : (X ^ 2 - C t * X - 1 : K[X]).degree = 2 := by compute_degree!

theorem deg_quad' : (X ^ 2 + 1 : K[X]).degree = 2 := by compute_degree!

theorem coe_mem_pair {L : Type} [Field L] {u d : Lˣ} (hd : d ∈ ({u, -u⁻¹} : Set Lˣ)) :
    ∃ i : Fin 2, (d : L) = ![(u : L), -(u : L)⁻¹] i := by
  rcases hd with rfl | rfl
  · exact ⟨0, rfl⟩
  · exact ⟨1, by simp⟩

/-- **Diagonalising data.** -/
theorem q3_field_data (σ : K →+* K) (hneg : ¬ IsSquare (-1 : K)) (h2 : (2 : K) ≠ 0)
    {M : Matrix (Fin 2) (Fin 2) K} (hM : M.det = -1) (hfpf : Q3FpfM σ M)
    {A : Matrix.SpecialLinearGroup (Fin 2) K}
    (hA : (A : Matrix (Fin 2) (Fin 2) K) = !![-1, 0; 0, 1] * M) :
    ∃ (L : Type) (_ : Field L) (_ : Finite L) (f : K →+* L) (μ : Lˣ)
      (Q0 Q1 Q3 : Matrix.SpecialLinearGroup (Fin 2) L) (ν0 ν1 ν3 : Lˣ),
      (2 : L) ≠ 0 ∧ μ * μ = -1 ∧
      HSL μ * Matrix.SpecialLinearGroup.map f A = Q0 * HSL ν0 * Q0⁻¹ ∧
      HSL μ * Matrix.SpecialLinearGroup.map (f.comp σ) A = Q1 * HSL ν1 * Q1⁻¹ ∧
      HSL μ * Matrix.SpecialLinearGroup.map (f.comp (σ.comp σ)) A = Q3 * HSL ν3 * Q3⁻¹ ∧
      FpfTriple (-(μ⁻¹ * ν0)) (-(μ⁻¹ * ν1)) (-(μ⁻¹ * ν3)) := by
  set M1 := M.map σ
  set M3 := M1.map σ
  set q0 : K[X] := X ^ 2 - C M.trace * X - 1
  set q1 : K[X] := X ^ 2 - C M1.trace * X - 1
  set q3 : K[X] := X ^ 2 - C M3.trace * X - 1
  set q2 : K[X] := X ^ 2 + 1
  set p := q2 * q0 * q1 * q3
  have hne : ∀ q : K[X], q.degree = 2 → q ≠ 0 := fun q hq h => by
    rw [h, degree_zero] at hq; exact absurd hq (by decide)
  have hp : p ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero (hne _ deg_quad') (hne _ (deg_quad _)))
    (hne _ (deg_quad _))) (hne _ (deg_quad _))
  set L := p.SplittingField
  haveI : Finite L := Module.finite_of_finite K
  set f := algebraMap K L
  obtain ⟨m, hm⟩ := quad_root hp deg_quad' (((dvd_mul_right q2 q0).mul_right q1).mul_right q3)
  obtain ⟨a0, ha0⟩ := quad_root hp (deg_quad _) (((dvd_mul_left q0 q2).mul_right q1).mul_right q3)
  obtain ⟨a1, ha1⟩ := quad_root hp (deg_quad _) ((dvd_mul_left q1 (q2 * q0)).mul_right q3)
  obtain ⟨a3, ha3⟩ := quad_root hp (deg_quad _) (dvd_mul_left q3 _)
  simp only [q0, q1, q2, q3, Polynomial.map_sub, Polynomial.map_add, Polynomial.map_pow,
    Polynomial.map_mul, Polynomial.map_one, map_X, map_C, eval_sub, eval_add, eval_pow, eval_mul,
    eval_X, eval_C, eval_one] at hm ha0 ha1 ha3
  have hm0 : m ≠ 0 := by rintro rfl; exact one_ne_zero (by linear_combination hm : (1 : L) = 0)
  set μ : Lˣ := Units.mk0 m hm0
  have hμ : μ * μ = -1 := Units.ext (by simp [μ]; linear_combination hm)
  have h2L : (2 : L) ≠ 0 := fun h => h2 ((map_eq_zero f).1 (by rw [map_ofNat]; exact h))
  have hdetσ : ∀ X : Matrix (Fin 2) (Fin 2) K, X.det = -1 → (X.map σ).det = -1 := fun X hX => by
    rw [← RingHom.mapMatrix_apply, ← RingHom.map_det, hX, map_neg, map_one]
  have hdetf : ∀ X : Matrix (Fin 2) (Fin 2) K, X.det = -1 → (X.map f).det = -1 := fun X hX => by
    rw [← RingHom.mapMatrix_apply, ← RingHom.map_det, hX, map_neg, map_one]
  have htr : ∀ X : Matrix (Fin 2) (Fin 2) K, (X.map f).trace = f X.trace := fun X => by
    simp [Matrix.trace_fin_two]
  have hg : ∀ φ : K →+* L, ((Matrix.SpecialLinearGroup.map φ A : Matrix.SpecialLinearGroup (Fin 2) L) :
      Matrix (Fin 2) (Fin 2) L) = !![-1, 0; 0, 1] * M.map φ := fun φ => by
    change (A : Matrix (Fin 2) (Fin 2) K).map φ = _
    rw [hA, Matrix.map_mul]
    congr 1
    ext i j; fin_cases i <;> fin_cases j <;> simp
  have hM1 : M.map (f.comp σ) = M1.map f := by rw [Matrix.map_map]; rfl
  have hM3 : M.map (f.comp (σ.comp σ)) = M3.map f := by
    simp only [M3, M1, Matrix.map_map]; rfl
  obtain ⟨Q0, ν0, e0, u0, d0⟩ := step_diag hμ (hg f) (hdetf _ hM)
    (by rw [htr]; exact ha0) (sq_ne_neg_one f hneg h2 ha0)
  obtain ⟨Q1, ν1, e1, u1, d1⟩ := step_diag hμ ((hg _).trans (by rw [hM1]))
    (hdetf _ (hdetσ _ hM)) (by rw [htr]; exact ha1) (sq_ne_neg_one f hneg h2 ha1)
  obtain ⟨Q3, ν3, e3, u3, d3⟩ := step_diag hμ ((hg _).trans (by rw [hM3]))
    (hdetf _ (hdetσ _ (hdetσ _ hM))) (by rw [htr]; exact ha3) (sq_ne_neg_one f hneg h2 ha3)
  refine ⟨L, inferInstance, inferInstance, f, μ, Q0, Q1, Q3, ν0, ν1, ν3, h2L, hμ, e0, e1, e3, ?_⟩
  have hdet : ((M.map f ⊗ₖ M1.map f) ⊗ₖ M3.map f - 1).det ≠ 0 := by
    rw [← map_kron3, ← RingHom.mapMatrix_apply, ← RingHom.map_det]
    exact fun h => hfpf ((map_eq_zero f).1 h)
  have hk := kron_fpf Q0.2 Q1.2 Q3.2 d0 d1 d3 hdet
  intro x hx y hy z hz hxyz
  obtain ⟨i, hi⟩ := coe_mem_pair hx
  obtain ⟨j, hj⟩ := coe_mem_pair hy
  obtain ⟨k, hk'⟩ := coe_mem_pair hz
  apply hk i j k
  rw [← u0, ← u1, ← u3, ← hi, ← hj, ← hk']
  simpa using congrArg (fun v : Lˣ => (v : L)) hxyz

end CFSG.LeanEval.Ore.TrialityD4Core.Q3
