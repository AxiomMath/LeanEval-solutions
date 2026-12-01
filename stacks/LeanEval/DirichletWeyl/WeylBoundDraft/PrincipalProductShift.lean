module

public import LeanEval.DirichletWeyl.WeylBoundDraft.StratumCoordinate
public import LeanEval.DirichletWeyl.WeylBoundDraft.StratumPole

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.PrincipalProductShift
open Complex Real MeasureTheory ProductMellin PrincipalResidueStrata
open scoped ContDiff
variable {q : ℕ} [NeZero q]

/-- Exact identification of the true stratum integrand after splitting off its moving coordinate. -/
theorem integrand_insert (χ : DirichletCharacter ℂ q) (f : Space 4 → ℂ)
    (S : Finset (Fin 4)) (j : Fin 4) (hj : j ∉ S) (σ : Fin 4 → ℝ)
    (u x : ℝ) (y : Remaining (Insert.insert j S)) :
    integrand χ f S (Function.update σ j u) (StratumCoordinate.insert S j hj x y) =
      StratumPole.filled χ f (line (Insert.insert j S) σ y) j
        (denominator (Insert.insert j S) (line (Insert.insert j S) σ y))
        ((u : ℂ)+(x : ℂ)*I) / (((u : ℂ)+(x : ℂ)*I)-1) := by
  rw [integrand,StratumCoordinate.line_insert,StratumCoordinate.denominator_update S j hj]
  simp only [StratumPole.filled,div_eq_mul_inv,mul_inv_rev]
  ring

/-- At the pole the filled coordinate numerator is exactly the next residue-stratum integrand. -/
theorem filled_one (χ : DirichletCharacter ℂ q) (f : Space 4 → ℂ)
    (S : Finset (Fin 4)) (j : Fin 4) (σ : Fin 4 → ℝ)
    (y : Remaining (Insert.insert j S)) :
    StratumPole.filled χ f (line (Insert.insert j S) σ y) j
      (denominator (Insert.insert j S) (line (Insert.insert j S) σ y)) 1 =
      integrand χ f (Insert.insert j S) σ y := by
  have he : Function.update (line (Insert.insert j S) σ y) j 1 = line (Insert.insert j S) σ y := by
    rw [← line_mem (Insert.insert j S) σ y (Finset.mem_insert_self j S),Function.update_eq_self]
  simp only [StratumPole.filled,he,integrand]

/-- Pointwise exact residue identity on the genuine remaining-coordinate space. -/
theorem inner_residue (hq : q.IsCubeFree') (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive)
    {f : Space 4 → ℂ} {a b : Fin 4 → ℝ} (hf : ContDiff ℝ ∞ f)
    (ha : ∀ i, 0 < a i) (hsupp : Function.support f ⊆ box a b)
    {c : ℝ} (hc : 0 < c) (hc' : c < 1/2)
    (S : Finset (Fin 4)) (j : Fin 4) (hj : j ∉ S) (σ : Fin 4 → ℝ)
    (hσ : ∀ i, 1-c ≤ σ i) (y : Remaining (Insert.insert j S)) :
    (∫ x : ℝ, integrand χ f S (Function.update σ j (1+c)) (StratumCoordinate.insert S j hj x y)) -
    (∫ x : ℝ, integrand χ f S (Function.update σ j (1-c)) (StratumCoordinate.insert S j hj x y)) =
      (2*π : ℂ)*integrand χ f (Insert.insert j S) σ y := by
  have hs : ∀ i, 1-c ≤ (line (Insert.insert j S) σ y i).re := by
    intro i
    by_cases hi : i ∈ Insert.insert j S
    · rw [line_mem _ _ _ hi,Complex.one_re]; linarith
    · rw [line_free _ _ _ ⟨i,hi⟩]
      simpa using hσ i
  have h := StratumPole.vertical_residue hq χ hχ hf ha hsupp hc hc'
    (line (Insert.insert j S) σ y) hs j (denominator (Insert.insert j S) (line (Insert.insert j S) σ y))
  rw [filled_one] at h
  have hp (x : ℝ) : (((1+c : ℝ):ℂ)+(x : ℂ)*I)-1 = (c : ℂ)+(x : ℂ)*I := by push_cast; ring
  have hn (x : ℝ) : (((1-c : ℝ):ℂ)+(x : ℂ)*I)-1 = -(c : ℂ)+(x : ℂ)*I := by push_cast; ring
  simpa only [integrand_insert,hp,hn] using h

/-- Moving a free coordinate from 1+c to 1-c gives +2*pi times its actual residue stratum. -/
theorem coordinate_residue (hq : q.IsCubeFree') (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive)
    {f : Space 4 → ℂ} {a b : Fin 4 → ℝ} (hf : ContDiff ℝ ∞ f)
    (ha : ∀ i, 0 < a i) (hsupp : Function.support f ⊆ box a b)
    {c : ℝ} (hc : 0 < c) (hc' : c < 1/2)
    (S : Finset (Fin 4)) (j : Fin 4) (hj : j ∉ S) (σ : Fin 4 → ℝ)
    (hσ : ∀ i, 1-c ≤ σ i) (hp : ∀ i : Free (Insert.insert j S), c ≤ |σ i-1|) :
    integral χ f S (Function.update σ j (1+c)) =
      integral χ f S (Function.update σ j (1-c)) +
        (2*π : ℂ)*integral χ f (Insert.insert j S) σ := by
  have hi (u : ℝ) (hu : u=1+c ∨ u=1-c) : Integrable (integrand χ f S (Function.update σ j u)) := by
    refine integrable_integrand hq χ hχ hf ha hsupp S _ ?_ hc ?_
    · intro i
      by_cases hij : i=j
      · subst i; rw [Function.update_self]; rcases hu with rfl | rfl <;> linarith
      · rw [Function.update_of_ne hij]; linarith [hσ i]
    · intro i
      by_cases hij : i.val=j
      · rw [hij,Function.update_self]
        rcases hu with rfl | rfl
        · simp only [add_sub_cancel_left,abs_of_pos hc,le_refl]
        · have he : 1-c-1 = -c := by ring
          simp only [he,abs_neg,abs_of_pos hc,le_refl]
      · rw [Function.update_of_ne hij]
        exact hp ⟨i.val,by simp [hij,i.property]⟩
  have hplus := hi (1+c) (Or.inl rfl)
  have hminus := hi (1-c) (Or.inr rfl)
  apply sub_eq_iff_eq_add'.mp
  unfold PrincipalResidueStrata.integral
  rw [StratumCoordinate.integral_eq_insert S j hj hplus,
    StratumCoordinate.integral_eq_insert S j hj hminus,
    ← integral_sub (StratumCoordinate.integrable_inner S j hj hplus)
      (StratumCoordinate.integrable_inner S j hj hminus),← integral_const_mul]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall (inner_residue hq χ hχ hf ha hsupp hc hc' S j hj σ hσ)

end DirichletWeylBound.PrincipalProductShift
