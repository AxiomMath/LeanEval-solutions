module

public import LeanEval.DirichletWeyl.WeylBoundDraft.LocalZProduct
public import LeanEval.DirichletWeyl.WeylBoundDraft.DualMomentTransfer

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section

namespace DirichletWeylBound.DualLocalMoment

open Complex MeasureTheory LocalZProduct DualLProduct

/-- Explicit finite average of actual local Euler products times actual four-L ratios.
The local-family identification with global CRT characters is kept separate. -/
def expression {q : ℕ} [NeZero q] (phase : Nonprincipal q → ℂ) (Ψ : Nonprincipal q → Family q) (χ : Family q)
    (η : Nonprincipal q → Factor q → Fin 4 → ℕ → ℂ) (s : Fin 4 → ℂ) : ℂ :=
  DualMomentTransfer.average (fun ψ z => phase ψ * LocalZProduct.product (Ψ ψ) χ (η ψ) z) s

/-- Actual local products are continuous on every allowed vertical slice. -/
theorem continuous_product_slice {q : ℕ} (hq : q.IsCubeFree')
    (ψ χ : Family q) (hχ : ∀ r, (χ r).IsPrimitive)
    (η : Factor q → Fin 4 → ℕ → ℂ) (hη0 : ∀ r i, η r i 0 = 1)
    (hη : ∀ r i n, ‖η r i n‖ ≤ 1) (σ v : Fin 4 → ℝ) (hσ : ∀ i, 1/2 < σ i) :
    Continuous (fun t : ℝ => LocalZProduct.product ψ χ η (verticalSlice σ v t)) := by
  apply continuous_iff_continuousAt.mpr
  intro t
  have hd := differentiableAt_product hq ψ χ hχ η hη0 hη (verticalSlice σ v t)
    (by intro i; fin_cases i <;> simpa [verticalSlice] using hσ _)
  exact hd.continuousAt.comp (by unfold verticalSlice; fun_prop)

/-- Joint holomorphy of the full nonprincipal finite expression. -/
theorem differentiableAt_expression {q : ℕ} [NeZero q] (hq : q.IsCubeFree')
    (phase : Nonprincipal q → ℂ) (Ψ : Nonprincipal q → Family q) (χ : Family q) (hχ : ∀ r, (χ r).IsPrimitive)
    (η : Nonprincipal q → Factor q → Fin 4 → ℕ → ℂ) (hη0 : ∀ ψ r i, η ψ r i 0 = 1)
    (hη : ∀ ψ r i n, ‖η ψ r i n‖ ≤ 1) (s : Fin 4 → ℂ) (hs : ∀ i, 1/2 < (s i).re) :
    DifferentiableAt ℂ (expression phase Ψ χ η) s := by
  have hd : 1 < (s 0+s 3).re := by simp only [Complex.add_re]; linarith [hs 0, hs 3]
  have hi (ψ : Nonprincipal q) : DifferentiableAt ℂ
      (fun z => (phase ψ * LocalZProduct.product (Ψ ψ) χ (η ψ) z) * DualLRatio.ratio ψ.val z) s :=
    ((differentiableAt_product hq (Ψ ψ) χ hχ (η ψ) (hη0 ψ) (hη ψ) s hs).const_mul (phase ψ)).mul
      (DualLRatio.differentiableAt_ratio ψ hd)
  unfold expression DualMomentTransfer.average
  exact (DifferentiableAt.fun_sum (fun ψ _ => hi ψ)).const_mul _

/-- Genuine q^(3/2+ε) shifted mean for the local-product expression.
Every analytic coefficient hypothesis is discharged. Only the finite-field estimate
and the separate identification of this expression with the global series remain. -/
theorem exists_expression_moment_bound {A : ℝ} (hA : 2 ≤ A)
    (hprime : PrimeFieldCharacterSumBound A) (a ε : ℝ) (ha : 1/2 < a) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) [NeZero q], q.IsCubeFree' → ∀ T : ℝ, 1 ≤ T →
      ∀ σ v : Fin 4 → ℝ, (∀ i, a ≤ σ i) →
      ∀ phase : Nonprincipal q → ℂ, (∀ ψ, ‖phase ψ‖ ≤ 1) →
      ∀ Ψ : Nonprincipal q → Family q, ∀ χ : Family q, (∀ r, (χ r).IsPrimitive) →
      ∀ η : Nonprincipal q → Factor q → Fin 4 → ℕ → ℂ,
      (∀ ψ r i, η ψ r i 0 = 1) → (∀ ψ r i n, ‖η ψ r i n‖ ≤ 1) →
      (∫ t in -T..T, ‖expression phase Ψ χ η (verticalSlice σ v t)‖) ≤
        C * (q : ℝ)^(3/2+ε) * (T+∑ i : Fin 4, |v i|)^(1+ε) := by
  obtain ⟨D,hD,hprod⟩ := exists_product_bound hA hprime a (ε/3) ha (by positivity)
  obtain ⟨C,hC,htrans⟩ := DualMomentTransfer.exists_arithmetic_transfer a ε ha hε
  refine ⟨C*D,mul_pos hC hD,?_⟩
  intro q _ hq T hT σ v hσ phase hphase Ψ χ hχ η hη0 hη
  apply htrans q T hT σ v hσ (fun ψ z => phase ψ * LocalZProduct.product (Ψ ψ) χ (η ψ) z)
    (fun ψ => (continuous_product_slice hq (Ψ ψ) χ hχ (η ψ) (hη0 ψ) (hη ψ) σ v
      (fun i => ha.trans_le (hσ i))).const_mul (phase ψ)) D hD.le
  intro ψ t _
  rw [norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (hphase ψ)).trans
    (hprod q hq (Ψ ψ) χ hχ (η ψ) (hη0 ψ) (hη ψ) (verticalSlice σ v t)
      (by intro i; fin_cases i <;> simpa [verticalSlice] using hσ _))

end DirichletWeylBound.DualLocalMoment
