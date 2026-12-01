module

public import LeanEval.DirichletWeyl.WeylBoundDraft.PrincipalResidueExpansion

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.PrincipalResidueAmbient
open Complex Real MeasureTheory ProductMellin PrincipalResidueStrata
open scoped ContDiff
variable {q : ℕ} [NeZero q]

/-- No indices are removed at the initial stratum. -/
def emptyIndex : Free ∅ ≃ Fin 4 where
  toFun i := i.val
  invFun i := ⟨i,Finset.notMem_empty i⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Exact initial-stratum Euclidean coordinate equivalence. -/
def emptySpace : Remaining ∅ ≃ᵐ Space 4 :=
  (MeasurableEquiv.piCongrLeft (fun _ : Fin 4 => ℝ) emptyIndex).trans
    (MeasurableEquiv.toLp 2 (Fin 4 → ℝ))

theorem measurePreserving_emptySpace : MeasurePreserving emptySpace :=
  (PiLp.volume_preserving_toLp (Fin 4)).comp
    (volume_measurePreserving_piCongrLeft (fun _ : Fin 4 => ℝ) emptyIndex)

theorem line_empty (σ : Fin 4 → ℝ) (y : Remaining ∅) :
    line ∅ σ y = verticalLine σ (emptySpace y) := by
  funext i
  rw [line_free ∅ σ y ⟨i,Finset.notMem_empty i⟩]
  rfl

theorem denominator_empty (s : Fin 4 → ℂ) : denominator ∅ s = PrincipalDualRegularization.polarFactor s := by
  apply Fintype.prod_equiv emptyIndex
  intro i
  rfl

/-- The true initial-stratum integrand is precisely the original principal Mellin integrand. -/
theorem integrand_empty (χ : DirichletCharacter ℂ q) (f : Space 4 → ℂ)
    (σ : Fin 4 → ℝ) (hσ : ∀ i, σ i ≠ 1) (y : Remaining ∅) :
    integrand χ f ∅ σ y = verticalSpectrum f σ (emptySpace y) *
      DualAllPrimes.principal χ (verticalLine σ (emptySpace y)) := by
  have hp : ∀ i, verticalLine σ (emptySpace y) i ≠ 1 := by
    intro i he
    have h := congrArg Complex.re he
    exact hσ i (by simpa [verticalLine] using h)
  rw [integrand,line_empty,PrincipalDualRegularization.principal_eq_div χ _ hp,denominator_empty]
  simp only [verticalSpectrum,mul_div_assoc]

/-- Exact identification with product Euclidean volume, with no omitted Jacobian. -/
theorem integral_empty (χ : DirichletCharacter ℂ q) (f : Space 4 → ℂ)
    (σ : Fin 4 → ℝ) (hσ : ∀ i, σ i ≠ 1) :
    PrincipalResidueStrata.integral χ f ∅ σ =
      ∫ t : Space 4, verticalSpectrum f σ t * DualAllPrimes.principal χ (verticalLine σ t) := by
  rw [← measurePreserving_emptySpace.integral_comp' (fun t : Space 4 =>
    verticalSpectrum f σ t * DualAllPrimes.principal χ (verticalLine σ t))]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall (integrand_empty χ f σ hσ)

/-- Full sixteen-subset residue expansion of the genuine ambient principal Mellin integral. -/
theorem principal_full_expansion (hq : q.IsCubeFree') (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive)
    {f : Space 4 → ℂ} {a b : Fin 4 → ℝ} (hf : ContDiff ℝ ∞ f)
    (ha : ∀ i, 0 < a i) (hsupp : Function.support f ⊆ box a b)
    {c : ℝ} (hc : 0 < c) (hc' : c < 1/2) :
    (∫ t : Space 4, verticalSpectrum f (fun _ => 1+c) t *
      DualAllPrimes.principal χ (verticalLine (fun _ => 1+c) t)) =
        ∑ S : Finset (Fin 4), (2*π : ℂ)^S.card *
          PrincipalResidueStrata.integral χ f S (fun _ => 1-c) := by
  rw [← integral_empty χ f (fun _ => 1+c) (fun _ => by linarith)]
  exact PrincipalResidueExpansion.full_expansion hq χ hχ hf ha hsupp hc hc'

end DirichletWeylBound.PrincipalResidueAmbient
