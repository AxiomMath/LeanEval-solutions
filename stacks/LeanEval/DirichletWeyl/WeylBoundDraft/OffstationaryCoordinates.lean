module

public import LeanEval.DirichletWeyl.WeylBoundDraft.TriplePhaseIntegral

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
open Complex Set MeasureTheory
open scoped ContDiff
namespace DirichletWeylBound.OffstationaryCoordinates
open ProductMellin TriplePhaseGeometry TriplePhaseNonstationary TriplePhaseIntegral CoordinateIntegral

lemma contDiff_insert (j : Fin 3) (y : Fin 2 → ℝ) : ContDiff ℝ ∞ (fun u => CoordinateIntegral.insert j u y) :=
  (coordinateLinearEquiv j).toContinuousLinearEquiv.contDiff.comp
    (contDiff_id.prodMk (contDiff_const : ContDiff ℝ ∞ (fun _ : ℝ => y)))

lemma insert_mem (j : Fin 3) (u : ℝ) (y : Fin 2 → ℝ) :
    CoordinateIntegral.insert j u y ∈ unitBox ↔ u ∈ Icc (1/2 : ℝ) 2 ∧ y ∈ crossBox := by
  simp only [unitBox,box,Set.mem_ofPred_eq,crossBox,Set.mem_Icc,Pi.le_def]
  rw [j.forall_iff_succAbove]
  simp only [CoordinateIntegral.insert,PiLp.toLp_apply,Fin.insertNth_apply_same,Fin.insertNth_apply_succAbove]
  aesop

lemma phase_insert (j : Fin 3) (s H : ℝ) (m : Fin 3 → ℝ) (y : Fin 2 → ℝ) {u : ℝ}
    (hu : u ∈ Icc (1/2 : ℝ) 2) :
    phase (s*H) m (CoordinateIntegral.insert j u y)=slicePhase s H (Real.sqrt (y 0*y 1)) (m j)
      (m (j.succAbove 0)*y 0+m (j.succAbove 1)*y 1) u := by
  have hp : (CoordinateIntegral.insert j u y) 0*(CoordinateIntegral.insert j u y) 1*(CoordinateIntegral.insert j u y) 2=u*(y 0*y 1) := by
    have hh := Fin.prod_insertNth j u y
    simpa [Fin.prod_univ_succ,CoordinateIntegral.insert,mul_assoc] using hh
  have hm : ∑ i, m i*(CoordinateIntegral.insert j u y) i =
      m j*u + (m (j.succAbove 0)*y 0+m (j.succAbove 1)*y 1) := by
    rw [Fin.sum_univ_succAbove _ j]
    simp [CoordinateIntegral.insert,Fin.sum_univ_succ]
  simp only [phase,height,slicePhase,hp,hm]
  rw [TriplePhaseCoefficients.root_eq (by linarith [hu.1]),
    Real.sqrt_mul (by linarith [hu.1] : 0≤u)]
  ring

lemma insert_affine (j : Fin 3) (u : ℝ) (y : Fin 2 → ℝ) :
    CoordinateIntegral.insert j u y = CoordinateIntegral.insert j 0 y + u • PiLp.single 2 j (1 : ℝ) := by
  apply PiLp.ext
  rw [j.forall_iff_succAbove]
  constructor
  · simp [CoordinateIntegral.insert]
  · intro i
    simp [CoordinateIntegral.insert,Fin.succAbove_ne]

/-- A coordinate slice has a norm-one tangent, so its scalar jets are bounded by full jets. -/
lemma norm_slice_deriv_le (F : Vector → ℂ) (hF : ContDiff ℝ ∞ F)
    (j : Fin 3) (y : Fin 2 → ℝ) (u : ℝ) (n : ℕ) :
    ‖iteratedDeriv n (fun t => F (CoordinateIntegral.insert j t y)) u‖ ≤
      ‖iteratedFDeriv ℝ n F (CoordinateIntegral.insert j u y)‖ := by
  let L : ℝ →L[ℝ] Vector := (ContinuousLinearMap.id ℝ ℝ).smulRight (PiLp.single 2 j (1 : ℝ))
  let G : Vector → ℂ := fun p => F (CoordinateIntegral.insert j 0 y+p)
  have hG : ContDiff ℝ ∞ G := hF.comp (contDiff_const.add contDiff_id)
  have he : (fun t => F (CoordinateIntegral.insert j t y))=G ∘ L := by
    funext t
    simp only [Function.comp_apply,G,L,ContinuousLinearMap.smulRight_apply,ContinuousLinearMap.id_apply]
    rw [insert_affine]
  rw [he,iteratedDeriv,L.iteratedFDeriv_comp_right hG u (by simp)]
  simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply]
  have hg : iteratedFDeriv ℝ n G (L u)=iteratedFDeriv ℝ n F (CoordinateIntegral.insert j u y) := by
    dsimp [G]
    rw [iteratedFDeriv_comp_add_left]
    congr 1
    exact (insert_affine j u y).symm
  rw [hg]
  exact ((iteratedFDeriv ℝ n F (CoordinateIntegral.insert j u y)).le_opNorm _).trans_eq (by simp [L])

end DirichletWeylBound.OffstationaryCoordinates
