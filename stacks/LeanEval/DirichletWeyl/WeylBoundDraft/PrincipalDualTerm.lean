module

public import LeanEval.DirichletWeyl.WeylBoundDraft.LocalZProduct
public import LeanEval.DirichletWeyl.WeylBoundDraft.DualLRatio
public import LeanEval.DirichletWeyl.WeylBoundDraft.TotientLoss

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section

namespace DirichletWeylBound.PrincipalDualTerm

open Complex LocalZProduct

/-- The principal-character expression with the genuine local series and L-ratio.
Its identification with the original global series is a separate CRT obligation. -/
def term {q : ℕ} [NeZero q] (χ : Family q) (η : Factor q → Fin 4 → ℕ → ℂ)
    (s : Fin 4 → ℂ) : ℂ :=
  (q.totient : ℂ)⁻¹ * LocalZProduct.product (fun _ => 1) χ η s * DualLRatio.ratio (1 : DirichletCharacter ℂ q) s

/-- The principal numerator has exactly the four indicated possible polar hyperplanes. -/
theorem differentiableAt_ratio {q : ℕ} [NeZero q] (s : Fin 4 → ℂ)
    (hs : ∀ i, s i ≠ 1) (hd : 1 < (s 0+s 3).re) :
    DifferentiableAt ℂ (DualLRatio.ratio (1 : DirichletCharacter ℂ q)) s := by
  have hi (i : Fin 4) : DifferentiableAt ℂ (fun z : Fin 4 → ℂ => (1 : DirichletCharacter ℂ q).LFunction (z i)) s := by
    have ho : DifferentiableAt ℂ (1 : DirichletCharacter ℂ q).LFunction (s i) :=
      DirichletCharacter.differentiableAt_LFunction _ _ (.inl (hs i))
    have he : DifferentiableAt ℂ (fun z : Fin 4 → ℂ => z i) s := by fun_prop
    simpa only [Function.comp_def] using ho.comp s he
  have hsum : s 0+s 3 ≠ 1 := by intro h; rw [h] at hd; norm_num at hd
  have hden : DifferentiableAt ℂ (fun z : Fin 4 → ℂ => (1 : DirichletCharacter ℂ q).LFunction (z 0+z 3)) s := by
    have ho : DifferentiableAt ℂ (1 : DirichletCharacter ℂ q).LFunction (s 0+s 3) :=
      DirichletCharacter.differentiableAt_LFunction _ _ (.inl hsum)
    have he : DifferentiableAt ℂ (fun z : Fin 4 → ℂ => z 0+z 3) s := by fun_prop
    simpa only [Function.comp_def] using ho.comp s he
  unfold DualLRatio.ratio DualLProduct.product
  simp only [inv_one]
  have h0 := hi 0; have h1 := hi 1; have h2 := hi 2; have h3 := hi 3
  have hne := DualLRatio.denominator_ne_zero (q := q) hd
  fun_prop

/-- Away from s_i=1, the principal expression is jointly holomorphic in Re(s_i)>1/2. -/
theorem differentiableAt_term {q : ℕ} [NeZero q] (hq : q.IsCubeFree')
    (χ : Family q) (hχ : ∀ r, (χ r).IsPrimitive)
    (η : Factor q → Fin 4 → ℕ → ℂ) (hη0 : ∀ r i, η r i 0 = 1)
    (hη : ∀ r i n, ‖η r i n‖ ≤ 1) (s : Fin 4 → ℂ)
    (hs : ∀ i, 1/2 < (s i).re) (hpole : ∀ i, s i ≠ 1) :
    DifferentiableAt ℂ (term χ η) s := by
  exact ((differentiableAt_product hq (fun _ => 1) χ hχ η hη0 hη s hs).const_mul _).mul
    (differentiableAt_ratio s hpole (by simp only [Complex.add_re]; linarith [hs 0, hs 3]))

/-- All four principal L-factors and the reciprocal denominator are uniformly bounded on the strong half-plane. -/
theorem norm_ratio_le {q : ℕ} [NeZero q] (σ : ℝ) (hσ : 1 < σ)
    (s : Fin 4 → ℂ) (hs : ∀ i, σ ≤ (s i).re) :
    ‖DualLRatio.ratio (1 : DirichletCharacter ℂ q) s‖ ≤
      rightLineMajorant (2*σ) * (rightLineMajorant σ)^4 := by
  apply (DualLRatio.norm_ratio_le 1 (by linarith : 1/2 < σ) s
    (by simp only [Complex.add_re]; linarith [hs 0, hs 3])).trans
  apply mul_le_mul_of_nonneg_left _ (rightLineMajorant_nonneg _)
  unfold DualLProduct.product
  simp only [inv_one, norm_mul]
  have hi (i : Fin 4) := norm_LFunction_le_rightLineMajorant hσ (1 : DirichletCharacter ℂ q) (hs i)
  calc
    _ ≤ rightLineMajorant σ * rightLineMajorant σ * rightLineMajorant σ * rightLineMajorant σ := by
      have hM := rightLineMajorant_nonneg σ
      gcongr <;> first | positivity | exact hi _
    _ = _ := by ring

/-- The principal expression has q^ε growth, with no finite-field cancellation assumption. -/
theorem exists_term_bound (σ ε : ℝ) (hσ : 1 < σ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) [NeZero q], q.IsCubeFree' →
      ∀ χ : Family q, (∀ r, (χ r).IsPrimitive) →
      ∀ η : Factor q → Fin 4 → ℕ → ℂ, (∀ r i, η r i 0 = 1) →
      (∀ r i n, ‖η r i n‖ ≤ 1) → ∀ s : Fin 4 → ℂ, (∀ i, σ ≤ (s i).re) →
      ‖term χ η s‖ ≤ C * (q : ℝ)^ε := by
  obtain ⟨D,hD,hprod⟩ := exists_principal_product_bound σ (ε/2) hσ (by positivity)
  obtain ⟨E,hE,htot⟩ := TotientLoss.exists_reciprocal_totient_bound (ε/2) (by positivity)
  let M := rightLineMajorant (2*σ) * (rightLineMajorant σ)^4
  have hM : 0 ≤ M := mul_nonneg (rightLineMajorant_nonneg _) (pow_nonneg (rightLineMajorant_nonneg _) _)
  refine ⟨E*D*(M+1), by positivity, ?_⟩
  intro q _ hq χ hχ η hη0 hη s hs
  have hq0 : (0 : ℝ) < q := Nat.cast_pos.mpr (NeZero.pos q)
  have he : (q : ℝ)^(ε/2-1) * (q : ℝ)^(1+ε/2) = (q : ℝ)^ε := by
    rw [← Real.rpow_add hq0]; congr 1; ring
  rw [term, norm_mul, norm_mul, norm_inv, Complex.norm_natCast]
  calc
    _ ≤ (E*(q : ℝ)^(ε/2-1)) * (D*(q : ℝ)^(1+ε/2)) * M := by
      gcongr
      · exact htot q (NeZero.ne q)
      · exact hprod q hq χ hχ η hη0 hη s hs
      · exact norm_ratio_le σ hσ s hs
    _ = (E*D*M)*(q : ℝ)^ε := by
      calc
        _ = (E*D*M)*((q : ℝ)^(ε/2-1)*(q : ℝ)^(1+ε/2)) := by ring
        _ = _ := by rw [he]
    _ ≤ _ := by gcongr; linarith

end DirichletWeylBound.PrincipalDualTerm
