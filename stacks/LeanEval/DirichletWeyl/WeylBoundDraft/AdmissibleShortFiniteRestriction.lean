module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AdmissibleShortAssemblyModulus
public import LeanEval.DirichletWeyl.WeylBoundDraft.AdmissibleShortFiniteBlocks

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.AdmissibleShortFiniteRestriction
open AdmissibleShortAssembly AdmissibleShortDyadicWindow DyadicTailModuli AdmissibleShortFiniteBlocks

/-- Explicit modulus exponent 4M+65 from the actual full primal tail. -/
def modulusOrder (M : ℕ) : ℝ := (ShortModulusScalar.cutoffExponent M:ℝ)

/-- Explicit integer exponent for the complete three-coordinate Fourier cube. -/
def frequencyExponent (M : ℕ) : ℕ := frequencyOrder (M:ℝ) (modulusOrder M)

/-- Literal finite approximation with modulus, d, dyadic and full-frequency restrictions. -/
def finite {q : ℕ}[NeZero q](χ : DirichletCharacter ℂ q)(b : Bool)(T Δ : ℝ)(M : ℕ) : ℂ :=
  ∑r∈moduli q ((q:ℝ)*T) (modulusOrder M),∑v∈good ((q:ℝ)*T),
    finiteBlock (r:=r+1) χ T Δ (frequencyExponent M) b v

/-- The entire genuine newtest primal assembly has arbitrary polynomially small finite-restriction error.
All original coefficients, d-coprimality, both signs and all frequency zero patterns are retained. -/
theorem exists_error (M : ℕ) : ∃C : ℝ,0<C ∧
    ∀(q : ℕ)[NeZero q](χ : DirichletCharacter ℂ q)(T Δ : ℝ),1≤Δ → Δ^2≤T → 2≤(q:ℝ)*T → ∀b : Bool,
    ‖(∑'v,AdmissibleShortPrimal.term χ b T Δ v)-finite χ b T Δ M‖≤C*((q:ℝ)*T)^(-(M:ℝ)) := by
  have hL : 0≤modulusOrder M := Nat.cast_nonneg _
  obtain ⟨A,hA,ha⟩ := AdmissibleShortModulus.exists_tail_bound
  obtain ⟨B,hB,hb⟩ := AdmissibleShortAssemblyTail.exists_finite_error ((M:ℝ)+1) (modulusOrder M) (by positivity) hL
  obtain ⟨C,hC,hc⟩ := exists_frequency_error (M:ℝ) (modulusOrder M) hL
  refine ⟨A+B+C,by positivity,?_⟩
  intro q _ χ T Δ hΔ hDT hQ b
  have hDT' : Δ≤T := by nlinarith
  have hmod := (ha M χ b T Δ hΔ hDT').2
  rw [AdmissibleShortAssemblyModulus.restriction_eq χ b hΔ hDT' M] at hmod
  have hdy := hb q χ T Δ hΔ hDT hQ b
  have hfr := hc q χ T Δ hΔ hDT hQ b
  have hdy' : ‖(∑r∈moduli q ((q:ℝ)*T) (modulusOrder M),∑'v,block (r:=r+1) χ T Δ b v)-
      ∑r∈moduli q ((q:ℝ)*T) (modulusOrder M),∑v∈good ((q:ℝ)*T),block (r:=r+1) χ T Δ b v‖≤B*((q:ℝ)*T)^(-(M:ℝ)) :=
    hdy.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)) hB.le)
  have htriangle  := dist_triangle (∑'v,AdmissibleShortPrimal.term χ b T Δ v)
    (∑r∈moduli q ((q:ℝ)*T) (modulusOrder M),∑'v,block (r:=r+1) χ T Δ b v) (finite χ b T Δ M)
  have htriangle'  := dist_triangle
    (∑r∈moduli q ((q:ℝ)*T) (modulusOrder M),∑'v,block (r:=r+1) χ T Δ b v)
    (∑r∈moduli q ((q:ℝ)*T) (modulusOrder M),∑v∈good ((q:ℝ)*T),block (r:=r+1) χ T Δ b v)
    (finite χ b T Δ M)
  simp only [dist_eq_norm] at htriangle htriangle'
  change ‖_ - finite χ b T Δ M‖≤_ at hfr
  change ‖_ - (∑r∈moduli q ((q:ℝ)*T) (modulusOrder M),∑'v,block (r:=r+1) χ T Δ b v)‖≤_ at hmod
  nlinarith

/-- Both signed full assemblies can be truncated simultaneously with the same explicit cutoffs. -/
theorem exists_signed_error (M : ℕ) : ∃C : ℝ,0<C ∧
    ∀(q : ℕ)[NeZero q](χ : DirichletCharacter ℂ q)(T Δ : ℝ),1≤Δ → Δ^2≤T → 2≤(q:ℝ)*T →
    ‖((∑'v,AdmissibleShortPrimal.term χ false T Δ v)+(∑'v,AdmissibleShortPrimal.term χ true T Δ v))-
      (finite χ false T Δ M+finite χ true T Δ M)‖≤C*((q:ℝ)*T)^(-(M:ℝ)) := by
  obtain ⟨C,hC,hb⟩ := exists_error M
  refine ⟨2*C,by positivity,?_⟩
  intro q _ χ T Δ hΔ hDT hQ
  have hp := hb q χ T Δ hΔ hDT hQ false
  have hm := hb q χ T Δ hΔ hDT hQ true
  rw [show ((∑'v,AdmissibleShortPrimal.term χ false T Δ v)+(∑'v,AdmissibleShortPrimal.term χ true T Δ v))-
      (finite χ false T Δ M+finite χ true T Δ M)=
      ((∑'v,AdmissibleShortPrimal.term χ false T Δ v)-finite χ false T Δ M)+
      ((∑'v,AdmissibleShortPrimal.term χ true T Δ v)-finite χ true T Δ M) by ring]
  exact (norm_add_le _ _).trans (by nlinarith)

end DirichletWeylBound.AdmissibleShortFiniteRestriction
