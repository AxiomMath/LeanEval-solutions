module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AllCuspNegativeSchwartz

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.AllCuspScatteringL2Coefficients
open Classical Complex MeasureTheory AllCuspLogPackets SchwartzAngularEnergy
open AllCuspNegativeSchwartz AllCuspPositiveSchwartzData SchwartzCompactCutoff
open scoped ComplexConjugate
variable {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)

/-- The literal row-i,column-j reflected original scattering coefficient. -/
def term (i j : SingularCusp χ) (h : SchwartzMap ℝ ℂ) (t : ℝ) : ℂ :=
  AllCuspBoundaryMatrix.matrix χ (-t) i j * transform h (-t)

lemma continuous_term (i j : SingularCusp χ) (h : SchwartzMap ℝ ℂ) :
    Continuous (term χ i j h) := by
  exact ((AllCuspBoundaryPolynomial.continuous_entry χ i j).comp continuous_neg).mul
    (by unfold transform; fun_prop)

lemma term_bound (i j : SingularCusp χ) (h : SchwartzMap ℝ ℂ) (t : ℝ) :
    ‖term χ i j h t‖ ≤ (AllCuspWeightedMatrix.bound χ * 2^14) *
      (‖transform h (-t)‖ + ‖transform (jet 15 h) (-t)‖) := by
  have hp : (1+|t|)^15 ≤ (2:ℝ)^14*(1+|t|^15) := by
    simpa using add_pow_le (show (0:ℝ)≤1 by positivity) (abs_nonneg t) 15
  rw [term,norm_mul,norm_transform_jet,abs_neg]
  calc
    _ ≤ (AllCuspWeightedMatrix.bound χ*(1+|t|)^15)*‖transform h (-t)‖ := by
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
      simpa only [abs_neg] using AllCuspWeightedMatrix.bound_entry χ (-t) i j
    _ ≤ (AllCuspWeightedMatrix.bound χ*((2:ℝ)^14*(1+|t|^15)))*‖transform h (-t)‖ := by
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp
        (AllCuspWeightedMatrix.bound_pos χ).le) (norm_nonneg _)
    _ = _ := by ring

lemma memLp_reflected_transform (h : SchwartzMap ℝ ℂ) :
    MemLp (fun t=>transform h (-t)) 2 volume := by
  have hm := (angularMap h).memLp 2 (volume : Measure ℝ)
  have hr := hm.comp_measurePreserving (Measure.measurePreserving_neg (volume : Measure ℝ))
  simpa only [Function.comp_def,angularMap_apply] using hr

lemma memLp_term (i j : SingularCusp χ) (h : SchwartzMap ℝ ℂ) :
    MemLp (term χ i j h) 2 volume := by
  apply ((memLp_reflected_transform h).norm.add
    (memLp_reflected_transform (jet 15 h)).norm).of_le_mul
      (continuous_term χ i j h).aestronglyMeasurable
  filter_upwards [] with t
  simpa only [Pi.add_apply,Real.norm_eq_abs,abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
    using term_bound χ i j h t

def termL2 (i j : SingularCusp χ) (h : SchwartzMap ℝ ℂ) : PositiveHalfLineL2.H :=
  (memLp_term χ i j h).toLp (term χ i j h)

lemma termL2_ae (i j : SingularCusp χ) (h : SchwartzMap ℝ ℂ) :
    (termL2 χ i j h : ℝ→ℂ)=ᵐ[volume] term χ i j h :=
  (memLp_term χ i j h).coeFn_toLp

lemma term_zero_nonpositive (i j : SingularCusp χ) (h : SchwartzMap ℝ ℂ)
    (hh : Negative h) (t : ℝ) (ht : t≤0) : term χ i j h t=0 := by
  rw [term,hh (-t) (by linarith),mul_zero]

lemma termL2_mem_space (i j : SingularCusp χ) (h : SchwartzMap ℝ ℂ) (hh : Negative h) :
    termL2 χ i j h ∈ PositiveHalfLineL2.space := by
  apply (PositiveHalfLineL2.mem_space_iff _).mpr
  filter_upwards [termL2_ae χ i j h] with t ht
  intro hle
  exact ht.trans (term_zero_nonpositive χ i j h hh t hle)

/-- The actual finite matrix action on the reflected original Schwartz amplitudes. -/
def matrixData (h : SingularCusp χ→SchwartzMap ℝ ℂ) (t : ℝ) (i : SingularCusp χ) : ℂ :=
  ∑ j,term χ i j (h j) t

lemma memLp_matrixData (h : SingularCusp χ→SchwartzMap ℝ ℂ) (i : SingularCusp χ) :
    MemLp (fun t=>matrixData χ h t i) 2 volume := by
  exact memLp_finsetSum _ (fun j _=>memLp_term χ i j (h j))

/-- Genuine positive-half-line L2 data, retaining every original cusp coordinate. -/
def data (h : SingularCusp χ→SchwartzMap ℝ ℂ) (hh : ∀ j,Negative (h j)) :
    AllCuspPositiveL2Data.H χ :=
  WithLp.toLp 2 (fun i=>∑ j,(⟨termL2 χ i j (h j),termL2_mem_space χ i j (h j) (hh j)⟩ :
    PositiveHalfLineL2.space))

lemma data_ae (h : SingularCusp χ→SchwartzMap ℝ ℂ) (hh : ∀ j,Negative (h j))
    (i : SingularCusp χ) : ((data χ h hh i).val : ℝ→ℂ)=ᵐ[volume] fun t=>matrixData χ h t i := by
  have he : (data χ h hh i).val=∑ j,termL2 χ i j (h j) := by
    exact map_sum PositiveHalfLineL2.space.subtype _ _
  rw [he]
  filter_upwards [Lp.coeFn_finsetSum Finset.univ (fun j=>termL2 χ i j (h j)),
    ae_all_iff.mpr (fun j=>termL2_ae χ i j (h j))] with t ht hall
  simp only [Finset.sum_apply] at ht
  exact ht.trans (Finset.sum_congr rfl (fun j _=>hall j))

end DirichletWeylBound.AllCuspScatteringL2Coefficients
