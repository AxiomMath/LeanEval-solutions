module

public import LeanEval.DirichletWeyl.WeylBoundDraft.BinaryPrimitiveVerticalBounds
public import LeanEval.DirichletWeyl.WeylBoundDraft.AllCuspColumnSpatial

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.AllCuspColumnVerticalBounds
open AllCuspCellCode
open Classical Complex UpperHalfPlane Set
open AllCuspLogPackets AllCuspPrimitiveContinuation AllCuspNormalizedContinuation
open scoped ComplexConjugate
variable {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)

lemma row_bound (i j : SingularCusp χ) {K : Set ℍ} (hK : IsCompact K) :
    ∃ C : ℝ,0≤C ∧ ∀ z∈K,∀ s : ℂ,1/2≤s.re→s.re≤3/2→1≤|s.im|→
      ‖row χ i j z s‖≤C*((1+|s.im|)^13*Real.exp (Real.pi*|s.im|)) := by
  choose C hC hc using fun ψ : DirichletCharacter ℂ q=>
    BinaryPrimitiveVerticalBounds.continued_bound q (AllCuspBinaryEpstein.coefficient χ i j ψ) ψ hK
  refine ⟨∑ ψ,C ψ,Finset.sum_nonneg (fun ψ _=>hC ψ),?_⟩
  intro z hz s hs hsu ht
  unfold row
  apply (norm_sum_le _ _).trans
  rw [Finset.sum_mul]
  exact Finset.sum_le_sum (fun ψ _=>hc ψ z hz s hs hsu ht)

lemma factor_bound (j : SingularCusp χ) {s : ℂ} (hs : 0≤s.re) :
    ‖factor χ j s‖≤‖(width χ j:ℂ)/((2:ℂ)*q)‖ := by
  unfold factor
  rw [norm_mul]
  have hp : ‖(width χ j:ℂ)^(-s)‖≤1 := by
    change ‖(((width χ j:ℕ):ℝ):ℂ)^(-s)‖≤1
    rw [Complex.norm_cpow_eq_rpow_re_of_pos (Nat.cast_pos.mpr (width χ j).pos)]
    exact Real.rpow_le_one_of_one_le_of_nonpos
      (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (width χ j).ne_zero) (by simpa using neg_nonpos.mpr hs)
  exact (mul_le_mul_of_nonneg_left hp (norm_nonneg _)).trans_eq (mul_one _)

/-- The literal original normalized column has exponential times polynomial growth, uniformly on
compact spatial sets and the full strip from the critical line to the absolute-convergence region. -/
lemma column_bound (j : SingularCusp χ) {K : Set ℍ} (hK : IsCompact K) :
    ∃ C : ℝ,0≤C ∧ ∀ z∈K,∀ s : ℂ,1/2≤s.re→s.re≤3/2→1≤|s.im|→
      ‖column χ j z s‖≤C*((1+|s.im|)^13*Real.exp (Real.pi*|s.im|)) := by
  let M := (RationalCuspAtlas.matrix j.val)⁻¹
  have hM : Continuous (fun z : ℍ=>M • z) :=
    continuous_const_smul (Matrix.SpecialLinearGroup.mapGL ℝ M)
  obtain ⟨C,hC,hc⟩ := row_bound χ j j (hK.image hM)
  refine ⟨‖(width χ j:ℂ)/((2:ℂ)*q)‖*C,by positivity,?_⟩
  intro z hz s hs hsu ht
  have hr := hc (M • z) (mem_image_of_mem _ hz) (conj s)
    (by simpa only [conj_re] using hs) (by simpa only [conj_re] using hsu)
    (by simpa only [conj_im,abs_neg] using ht)
  simp only [conj_im,abs_neg] at hr
  unfold column global corrected
  rw [norm_mul,norm_conj]
  exact (mul_le_mul (factor_bound χ j (by linarith)) hr (norm_nonneg _) (norm_nonneg _)).trans_eq (by ring)

end DirichletWeylBound.AllCuspColumnVerticalBounds
