module

public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.FrickePairConjugacy

@[expose] public section

namespace Submission.Section7CharacterRigidity

open Matrix
open Submission.Section7TraceNormalization
open Submission.FrickePairConjugacy

universe u

noncomputable section

abbrev SL2 (K : Type u) [CommRing K] :=
  Matrix.SpecialLinearGroup (Fin 2) K

def modelAMatrix {K : Type u} [Field K] :
    Matrix (Fin 2) (Fin 2) K :=
  !![0, -1; 1, 1]

def modelBMatrix {K : Type u} [Field K] (w : K) :
    Matrix (Fin 2) (Fin 2) K :=
  !![-w, -w; 1, w]

def modelCMatrix {K : Type u} [Field K] (w : K) :
    Matrix (Fin 2) (Fin 2) K :=
  !![w - 1, w - 1; 1, 1 - w]

lemma modelAMatrix_det {K : Type u} [Field K] :
    (modelAMatrix (K := K)).det = 1 := by
  simp [modelAMatrix, Matrix.det_fin_two]

lemma modelBMatrix_det {K : Type u} [Field K] (w : K)
    (hw : w ^ 2 - w + 1 = 0) :
    (modelBMatrix w).det = 1 := by
  simp [modelBMatrix, Matrix.det_fin_two]
  linear_combination (-1) * hw

lemma modelCMatrix_det {K : Type u} [Field K] (w : K)
    (hw : w ^ 2 - w + 1 = 0) :
    (modelCMatrix w).det = 1 := by
  simp [modelCMatrix, Matrix.det_fin_two]
  linear_combination (-1) * hw

lemma one_sub_root {K : Type u} [Field K] {t : K}
    (ht : t ^ 2 - t + 1 = 0) :
    (1 - t) ^ 2 - (1 - t) + 1 = 0 := by
  linear_combination ht

/-- The explicit normalized model has the six fixed trace coordinates, and
its triple trace is the other Eisenstein root. -/
theorem model_trace_coordinates {K : Type u} [Field K] (w : K)
    (hw : w ^ 2 - w + 1 = 0) :
    (modelAMatrix (K := K)).trace = 1 ∧
    (modelBMatrix w).trace = 0 ∧
    (modelCMatrix w).trace = 0 ∧
    (modelAMatrix (K := K) * modelBMatrix w).trace = -1 ∧
    (modelAMatrix (K := K) * modelCMatrix w).trace = -1 ∧
    (modelBMatrix w * modelCMatrix w).trace = 1 ∧
    (modelAMatrix (K := K) * modelBMatrix w *
      modelCMatrix w).trace = 1 - w := by
  have hwNeg : -(w ^ 2 - w + 1) = 0 := by rw [hw]; simp
  ring_nf at hwNeg
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [modelAMatrix, Matrix.trace_fin_two]
  · simp [modelBMatrix, Matrix.trace_fin_two]
  · simp [modelCMatrix, Matrix.trace_fin_two]
  · simp [modelAMatrix, modelBMatrix, Matrix.trace_fin_two,
      Matrix.mul_apply, Fin.sum_univ_two]
  · simp [modelAMatrix, modelCMatrix, Matrix.trace_fin_two,
      Matrix.mul_apply, Fin.sum_univ_two]
  · simp [modelBMatrix, modelCMatrix, Matrix.trace_fin_two,
      Matrix.mul_apply, Fin.sum_univ_two]
    ring_nf
    linear_combination 2 * hwNeg
  · simp [modelAMatrix, modelBMatrix, modelCMatrix,
      Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two]
    ring_nf
    linear_combination hwNeg

/-- Every normalized triple on the Eisenstein Fricke component is
simultaneously conjugate to the explicit model whose parameter is the
conjugate root of its triple trace. -/
theorem exists_linearEquiv_conjugating_eisenstein_normalized_triple
    {K : Type u} [Field K] [CharZero K]
    (A B C : SL2 K)
    (htA : slTrace A = 1)
    (htB : slTrace B = 0)
    (htC : slTrace C = 0)
    (htAB : slTrace (A * B) = -1)
    (htAC : slTrace (A * C) = -1)
    (htBC : slTrace (B * C) = 1)
    (htABC :
      let t := slTrace (A * B * C)
      t ^ 2 - t + 1 = 0) :
    let t := slTrace (A * B * C)
    ∃ T : (Fin 2 → K) ≃ₗ[K] (Fin 2 → K),
      (LinearEquiv.conjAlgEquiv K T)
          (Matrix.toLinAlgEquiv' (modelAMatrix (K := K))) =
        Matrix.toLinAlgEquiv' (A : Matrix (Fin 2) (Fin 2) K) ∧
      (LinearEquiv.conjAlgEquiv K T)
          (Matrix.toLinAlgEquiv' (modelBMatrix (1 - t))) =
        Matrix.toLinAlgEquiv' (B : Matrix (Fin 2) (Fin 2) K) ∧
      (LinearEquiv.conjAlgEquiv K T)
          (Matrix.toLinAlgEquiv' (modelCMatrix (1 - t))) =
        Matrix.toLinAlgEquiv' (C : Matrix (Fin 2) (Fin 2) K) := by
  dsimp only at htABC ⊢
  let t : K := slTrace (A * B * C)
  let w : K := 1 - t
  have hw : w ^ 2 - w + 1 = 0 := one_sub_root htABC
  let A₀ : SL2 K := ⟨modelAMatrix, modelAMatrix_det⟩
  let B₀ : SL2 K := ⟨modelBMatrix w, modelBMatrix_det w hw⟩
  let C₀ : SL2 K := ⟨modelCMatrix w, modelCMatrix_det w hw⟩
  rcases model_trace_coordinates w hw with
    ⟨htA₀, htB₀, htC₀, htAB₀, htAC₀, htBC₀, htABC₀⟩
  have htABC₀' : slTrace (A₀ * B₀ * C₀) = slTrace (A * B * C) := by
    change (modelAMatrix * modelBMatrix w * modelCMatrix w).trace =
      slTrace (A * B * C)
    rw [htABC₀]
    simp [w, t]
  obtain ⟨T, hA, hB, hC⟩ :=
    exists_linearEquiv_conjugating_normalized_triples
      A₀ B₀ C₀ A B C
      (by exact htA₀) (by exact htB₀) (by exact htAB₀)
      htA htB htAB
      (htC₀.trans htC.symm)
      (htAC₀.trans htAC.symm)
      (htBC₀.trans htBC.symm)
      htABC₀'
  exact ⟨T, hA, hB, hC⟩

end

end Submission.Section7CharacterRigidity
