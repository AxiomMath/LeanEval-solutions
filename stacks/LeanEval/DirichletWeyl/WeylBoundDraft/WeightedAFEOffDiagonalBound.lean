module

public import LeanEval.DirichletWeyl.WeylBoundDraft.WeightedAFEOffDiagonalSeries
public import LeanEval.DirichletWeyl.WeylBoundDraft.FullSingleSignOffDiagonal

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.WeightedAFEOffDiagonalBound
open Complex WeightedAFERawTerms WeightedAFEOffDiagonalSeries
open scoped ComplexConjugate

/-- One harmless absolute constant controls both exact spectral normalizations. -/
def factorBound : ℝ := max ‖factor false‖ ‖factor true‖+1

lemma factorBound_pos : 0<factorBound := by
  have h := le_max_left ‖factor false‖ ‖factor true‖
  have hn := norm_nonneg (factor false)
  unfold factorBound
  linarith

lemma norm_factor_le (b : Bool) : ‖factor b‖≤factorBound := by
  unfold factorBound
  cases b
  · exact (le_max_left _ _).trans (by linarith)
  · exact (le_max_right _ _).trans (by linarith)

/-- True separate-sign LOW estimates; the prime-field cancellation premise remains explicit. -/
lemma exists_bound {A : ℝ} (hA : 2≤A) (hprime : PrimeFieldCharacterSumBound A)
    {η : ℝ} (hη : 0<η) : ∃Q₀ K : ℝ,1≤Q₀ ∧ 0<K ∧
    ∀q : ℕ,∀[NeZero q],2≤q → q.IsCubeFree' → Q₀≤(q:ℝ) →
    ∀χ : DirichletCharacter ℂ q,χ.IsPrimitive → ∀T : ℝ,1≤T → T≤q → ∀b : Bool,
      ‖∑'p : EisensteinAFE.CubicIndex q,if b then WeightedAFEGeometryDecomposition.minus T χ p
        else WeightedAFEGeometryDecomposition.plus T χ p‖≤K*T^38*(q:ℝ)^η := by
  obtain ⟨Q,K,hQ,hK,hb⟩ := FullSingleSignOffDiagonal.exists_bound hA hprime hη
  refine ⟨Q,factorBound*K,hQ,mul_pos factorBound_pos hK,?_⟩
  intro q _ hq hc hQq χ hχ T hT hTq b
  rw [WeightedAFEOffDiagonalSeries.identity T χ hT,norm_mul,norm_conj]
  calc
    _ ≤ factorBound*(K*T^38*(q:ℝ)^η) :=
      mul_le_mul (norm_factor_le b) (hb q hq hc hQq χ hχ T hT hTq b)
        (norm_nonneg _) factorBound_pos.le
    _ = _ := by ring

/-- The actual entire geometric side, including the true diagonal, has the required polynomial height scale. -/
lemma exists_geometry_bound {A : ℝ} (hA : 2≤A) (hprime : PrimeFieldCharacterSumBound A)
    {η : ℝ} (hη : 0<η) : ∃Q₀ K : ℝ,1≤Q₀ ∧ 0<K ∧
    ∀q : ℕ,∀[NeZero q],2≤q → q.IsCubeFree' → Q₀≤(q:ℝ) →
    ∀χ : DirichletCharacter ℂ q,χ.IsPrimitive → ∀T : ℝ,1≤T → T≤q →
      ‖∑'p : EisensteinAFE.CubicIndex q,InfiniteWeightedAFEConvergence.geometry T χ p‖≤
        K*(q:ℝ)^η*T^38 := by
  obtain ⟨Q,K,hQ,hK,hb⟩ := exists_bound hA hprime hη
  obtain ⟨D,hD,hd⟩ := WeightedAFEDiagonalBound.exists_bound η hη
  refine ⟨Q,D+2*K,hQ,by positivity,?_⟩
  intro q _ hq hc hQq χ hχ T hT hTq
  have hTp : 0<T := lt_of_lt_of_le zero_lt_one hT
  have hp := hb q hq hc hQq χ hχ T hT hTq false
  have hm := hb q hq hc hQq χ hχ T hT hTq true
  simp only [Bool.false_eq_true,ite_false,ite_true] at hp hm
  have hdiag := (norm_tsum_le_tsum_norm (hd q χ T hT).1).trans (hd q χ T hT).2
  have hpow : T^3≤T^38 := pow_le_pow_right₀ hT (by norm_num)
  rw [WeightedAFEGeometryDecomposition.tsum_identity T hTp χ hT]
  calc
    _ ≤ ‖∑'p,WeightedAFEDiagonalBound.term T χ p‖+
        ‖∑'p,WeightedAFEGeometryDecomposition.plus T χ p‖+
        ‖∑'p,WeightedAFEGeometryDecomposition.minus T χ p‖ :=
      (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ ≤ D*(q:ℝ)^η*T^38+K*T^38*(q:ℝ)^η+K*T^38*(q:ℝ)^η := by
      exact add_le_add (add_le_add (hdiag.trans (by gcongr)) hp) hm
    _ = _ := by ring

end DirichletWeylBound.WeightedAFEOffDiagonalBound
