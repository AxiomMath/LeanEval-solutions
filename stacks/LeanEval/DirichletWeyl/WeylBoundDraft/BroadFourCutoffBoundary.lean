module

public import LeanEval.DirichletWeyl.WeylBoundDraft.BroadFourCutoff

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
open Real Set
namespace DirichletWeylBound.BroadFourCutoffBoundary
open ProductMellin

def frequencyBroad (N : Fin 4 → ℕ) (x : Space 4) : ℝ :=
  ∏i : Fin 3,BroadIntegerCutoff.scalar (N i.castSucc) (x i.castSucc)
def frequencyOriginal (N : Fin 4 → ℕ) (x : Space 4) : ℝ :=
  ∏i : Fin 3,PositiveIntegerCutoff.scalar (N i.castSucc) (x i.castSucc)

lemma broad_eq (N : Fin 4 → ℕ) (x : Space 4) : BroadFourCutoff.value N x=
    frequencyBroad N x*BroadIntegerCutoff.scalar (N 3) (x 3) := by
  simp only [BroadFourCutoff.value,frequencyBroad,Fin.prod_univ_four,Fin.prod_univ_three]
  rfl

lemma original_eq (N : Fin 4 → ℕ) (x : Space 4) : PositiveFourCutoff.value N x=
    frequencyOriginal N x*PositiveIntegerCutoff.scalar (N 3) (x 3) := by
  simp only [PositiveFourCutoff.value,frequencyOriginal,Fin.prod_univ_four,Fin.prod_univ_three]
  rfl

/-- The frequency boundary is weighted by the broad modulus cutoff; the modulus boundary
retains the exact original finite frequency cutoff, enabling original Poisson reconstruction. -/
theorem split (N : Fin 4 → ℕ) (x : Space 4) : BroadFourCutoff.error N x=
    BroadIntegerCutoff.scalar (N 3) (x 3)*(frequencyBroad N x-frequencyOriginal N x)+
      frequencyOriginal N x*BroadIntegerCutoff.error (N 3) (x 3) := by
  rw [BroadFourCutoff.error,broad_eq,original_eq,BroadIntegerCutoff.error]
  ring

lemma frequency_nonneg (N : Fin 4 → ℕ) (x : Space 4) : 0≤frequencyOriginal N x :=
  Finset.prod_nonneg (fun _i _=>PositiveIntegerCutoff.nonneg _ _)

lemma frequency_le (N : Fin 4 → ℕ) (x : Space 4) : frequencyOriginal N x≤frequencyBroad N x :=
  Finset.prod_le_prod₀ (fun _i _=>PositiveIntegerCutoff.nonneg _ _) (fun _i _=>BroadIntegerCutoff.original_le _ _)

lemma frequency_error_bounds (N : Fin 4 → ℕ) (x : Space 4) :
    0≤frequencyBroad N x-frequencyOriginal N x ∧ frequencyBroad N x-frequencyOriginal N x≤1 := by
  refine ⟨sub_nonneg.mpr (frequency_le N x),?_⟩
  apply (sub_le_self _ (frequency_nonneg N x)).trans
  exact Finset.prod_le_one₀ (fun i _=>BroadIntegerCutoff.nonneg _ _) (fun i _=>BroadIntegerCutoff.le_one _ _)

lemma frequency_error_zero {N : Fin 4 → ℕ} {x : Space 4} (hx : ∀i : Fin 3,x i.castSucc≤N i.castSucc) :
    frequencyBroad N x-frequencyOriginal N x=0 := by
  apply sub_eq_zero.mpr
  exact Finset.prod_congr rfl (fun i _=>BroadIntegerCutoff.eq_original (hx i))

lemma modulus_error_support {N : ℕ} {r : ℝ} (hr : BroadIntegerCutoff.error N r≠0) :
    (N:ℝ)<r ∧ r≤2*((N:ℝ)+1) := by
  have hb : BroadIntegerCutoff.scalar N r≠0 := by
    intro he
    have hl := BroadIntegerCutoff.original_le N r
    rw [he] at hl
    have hz := le_antisymm hl (PositiveIntegerCutoff.nonneg N r)
    exact hr (by simp [BroadIntegerCutoff.error,he,hz])
  refine ⟨?_,(BroadIntegerCutoff.support N hb).2⟩
  by_contra h
  exact hr (BroadIntegerCutoff.error_zero (le_of_not_gt h))

end DirichletWeylBound.BroadFourCutoffBoundary
