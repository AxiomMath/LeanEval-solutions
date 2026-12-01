module

public import LeanEval.DirichletWeyl.WeylBoundDraft.WeightedShortAFEOffDiagonalPoisson
public import LeanEval.DirichletWeyl.WeylBoundDraft.AdmissibleShortHFullFamily

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.WeightedShortAFEOffDiagonalTails
open Complex WeightedShortAFERawTerms WeightedShortAFEOffDiagonalSeries
open scoped ComplexConjugate
variable (T Δ : ℝ) {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)

/-- Literal finite Poisson approximation, with the actual spectral sign factor and conjugation. -/
def finiteSign (b : Bool) (M : ℕ) : ℂ := factor b*conj (AdmissibleShortFiniteRestriction.finite χ b T Δ M)

/-- Actual difference from the finite Poisson family; modulus, dyadic/d and frequency tails remain explicit. -/
def remainder (b : Bool) (M : ℕ) : ℂ :=
  factor b*conj (raw T Δ χ b-AdmissibleShortFiniteRestriction.finite χ b T Δ M)

/-- The complete zero-frequency contribution, including every nonempty zero-coordinate pattern. -/
def zeroPart (b : Bool) (M : ℕ) : ℂ := factor b*conj (AdmissibleShortHFullFamily.zeroResidual χ b T Δ M)

/-- The eight literal H profile families, retaining all original finite d/dyadic cutoffs. -/
def hPart (b : Bool) (M : ℕ) : ℂ := factor b*conj
  (∑v∈AdmissibleShortDyadicWindow.good ((q:ℝ)*T),∑e : HOctantPoisson.Signs,∑'z : GlobalHSeries.Index,
    HSeriesMellin.weightedTerm χ (AdmissibleShortHProfile.twist q b e)
      (AdmissibleShortHFullFamily.profile χ b T Δ M v e) z)

lemma sign_identity (hΔ : 1≤Δ) (hDT : Δ≤T) (b : Bool) (M : ℕ) :
    (∑'p:EisensteinAFE.CubicIndex q,if b then WeightedShortAFEGeometryDecomposition.minus T Δ χ p
      else WeightedShortAFEGeometryDecomposition.plus T Δ χ p)=finiteSign T Δ χ b M+remainder T Δ χ b M := by
  rw [WeightedShortAFEOffDiagonalSeries.identity T Δ χ hΔ hDT]
  simp only [finiteSign,remainder,map_sub]
  ring

/-- Exact actual finite Poisson-to-H identity; the profile factor contains original2/d and d-coprimality. -/
lemma finite_H (hχ : χ.IsPrimitive) (hQ : 0≤(q:ℝ)*T) (b : Bool) (M : ℕ) :
    finiteSign T Δ χ b M=zeroPart T Δ χ b M+hPart T Δ χ b M := by
  rw [finiteSign,AdmissibleShortHFullFamily.finite_eq χ hχ b T Δ M hQ]
  simp only [map_add,zeroPart,hPart]
  ring

lemma sign_H_identity (hχ : χ.IsPrimitive) (hΔ : 1≤Δ) (hDT : Δ≤T) (b : Bool) (M : ℕ) :
    (∑'p:EisensteinAFE.CubicIndex q,if b then WeightedShortAFEGeometryDecomposition.minus T Δ χ p
      else WeightedShortAFEGeometryDecomposition.plus T Δ χ p)=
      zeroPart T Δ χ b M+hPart T Δ χ b M+remainder T Δ χ b M := by
  rw [sign_identity T Δ χ hΔ hDT,finite_H T Δ χ hχ (by have hT:=hΔ.trans hDT;positivity)]

/-- Full actual NEWshort geometry now connects to the genuine finite H families and explicit tails. -/
lemma geometry_H_identity (hχ : χ.IsPrimitive) (hΔ : 1≤Δ) (hT : Δ^2≤T) (M : ℕ) :
    (∑'p,InfiniteWeightedShortAFEConvergence.geometry T Δ χ p)=
      (∑'p,WeightedShortAFEDiagonalBound.term T Δ χ p)+
      (zeroPart T Δ χ false M+hPart T Δ χ false M+remainder T Δ χ false M)+
      (zeroPart T Δ χ true M+hPart T Δ χ true M+remainder T Δ χ true M) := by
  rw [WeightedShortAFEGeometryDecomposition.tsum_identity T Δ hΔ hT χ]
  have hp := sign_H_identity T Δ χ hχ hΔ (by nlinarith) false M
  have hm := sign_H_identity T Δ χ hχ hΔ (by nlinarith) true M
  simp only [Bool.false_eq_true,ite_false,ite_true] at hp hm
  rw [hp,hm]

lemma norm_factor_le (b : Bool) : ‖factor b‖≤2/Real.pi := by
  cases b
  · simp only [factor,Bool.false_eq_true,ite_false,norm_div,norm_one,Complex.norm_real,
      Real.norm_eq_abs,abs_of_pos Real.pi_pos]
    exact div_le_div_of_nonneg_right (by norm_num) Real.pi_pos.le
  · simp only [factor,ite_true,norm_div,norm_ofNat,Complex.norm_real,Real.norm_eq_abs,abs_of_pos Real.pi_pos,le_refl]

/-- The actual spectral tail keeps the existing explicit cutoffs and arbitrary Q-saving. -/
theorem exists_remainder_bound (M : ℕ) : ∃C : ℝ,0<C ∧
    ∀(q : ℕ)[NeZero q](χ : DirichletCharacter ℂ q)(T Δ : ℝ),1≤Δ → Δ^2≤T → 2≤(q:ℝ)*T → ∀b : Bool,
      ‖remainder T Δ χ b M‖≤C*((q:ℝ)*T)^(-(M:ℝ)) := by
  obtain ⟨A,hA,hb⟩ := AdmissibleShortFiniteRestriction.exists_error M
  refine ⟨(2/Real.pi)*A,by positivity,?_⟩
  intro q inst χ T Δ hΔ hDT hQ b
  rw [remainder,norm_mul,norm_conj]
  have h := hb q χ T Δ hΔ hDT hQ b
  change ‖raw T Δ χ b-AdmissibleShortFiniteRestriction.finite χ b T Δ M‖≤_ at h
  exact (mul_le_mul (norm_factor_le b) h (norm_nonneg _) (by positivity)).trans_eq (by ring)

end DirichletWeylBound.WeightedShortAFEOffDiagonalTails
