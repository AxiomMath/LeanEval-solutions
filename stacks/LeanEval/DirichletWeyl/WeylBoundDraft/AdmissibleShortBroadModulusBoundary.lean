module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AdmissibleShortModulusBoundary
public import LeanEval.DirichletWeyl.WeylBoundDraft.ModulusBoundaryScale
public import LeanEval.DirichletWeyl.WeylBoundDraft.BroadFourCutoffBoundary
public import LeanEval.DirichletWeyl.WeylBoundDraft.AdmissibleShortHFullFamily

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.AdmissibleShortBroadModulusBoundary
open Complex Real AdmissibleShortAssembly AdmissibleShortDyadicWindow DyadicTailModuli AdmissibleShortFiniteBlocks
open AdmissibleShortFiniteRestriction AdmissibleShortHFullFamily

/-- The actual broad-minus-original modulus mask, indexed by r+1. -/
def mask (q : ℕ) (T : ℝ) (M r : ℕ) : ℝ :=
  BroadIntegerCutoff.error (modulusCutoff q T M) ((r+1:ℕ):ℝ)

lemma abs_mask_le (q : ℕ) (T : ℝ) (M r : ℕ) : |mask q T M r|≤1 := by
  rw [mask,abs_of_nonneg (BroadIntegerCutoff.error_nonneg _ _)]
  exact BroadIntegerCutoff.error_le_one _ _

lemma lower {q : ℕ} [NeZero q] {T : ℝ} {M r : ℕ} (hQ : 0≤(q:ℝ)*T)
    (hr : mask q T M r≠0) : ((q:ℝ)*T)^ShortModulusScalar.cutoffExponent M<((q*(r+1):ℕ):ℝ) := by
  have hs := (BroadFourCutoffBoundary.modulus_error_support hr).1
  have hnat : modulusCutoff q T M<r+1 := by exact_mod_cast hs
  have h := ModulusBoundaryScale.lower (q:=(q:ℝ)) (Q:=(q:ℝ)*T) (L:=modulusOrder M)
    (by exact_mod_cast (NeZero.pos q)) hQ hnat
  simpa only [modulusCutoff,modulusOrder,Nat.cast_mul,Real.rpow_natCast] using h

lemma support {q : ℕ} [NeZero q] {T : ℝ} {M r : ℕ} (hT : 1≤T) (hQ : 2≤(q:ℝ)*T)
    (hr : mask q T M r≠0) : r∈moduli q ((q:ℝ)*T) (modulusOrder M+2) := by
  have hs := (BroadFourCutoffBoundary.modulus_error_support hr).2
  have hnat : r+1≤2*(modulusCutoff q T M+1) := by exact_mod_cast hs
  have hL : 1≤modulusOrder M := by
    unfold modulusOrder ShortModulusScalar.cutoffExponent
    push_cast
    have hM : (0:ℝ)≤M := Nat.cast_nonneg M
    linarith
  have hqL : (q:ℝ)≤((q:ℝ)*T)^modulusOrder M := by
    calc
      (q:ℝ)≤(q:ℝ)*T := le_mul_of_one_le_right (Nat.cast_nonneg q) hT
      _ = ((q:ℝ)*T)^(1:ℝ) := (Real.rpow_one _).symm
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by linarith) hL
  apply (mem_moduli (NeZero.one_le : 1≤q) (by linarith)).mpr
  simpa only [Nat.cast_mul] using ModulusBoundaryScale.upper (q:=(q:ℝ))
    (Q:=(q:ℝ)*T) (L:=modulusOrder M) (by exact_mod_cast (NeZero.pos q)) hQ hqL hnat

/-- Genuine broad modulus correction with the ORIGINAL full finite Fourier cube.
The fixed 182 loss can be absorbed by increasing the original cutoff parameter M. -/
theorem exists_finite_bound (M : ℕ) : ∃C : ℝ,0<C ∧
    ∀(q : ℕ)[NeZero q](χ : DirichletCharacter ℂ q)(T Δ : ℝ),1≤Δ → Δ^2≤T → 2≤(q:ℝ)*T →
      ∀b : Bool,‖∑r∈moduli q ((q:ℝ)*T) (modulusOrder M+2),(mask q T M r:ℂ)*
        ∑v∈good ((q:ℝ)*T),finiteBlock (r:=r+1) χ T Δ (frequencyExponent M) b v‖≤
          C*((q:ℝ)*T)^(182-(M:ℝ)) := by
  obtain ⟨C,hC,hb⟩ := AdmissibleShortModulusBoundary.exists_bound M
  refine ⟨C,hC,?_⟩
  intro q _ χ T Δ hΔ hDT hQ b
  exact hb q χ T Δ hΔ hDT hQ b (mask q T M) (abs_mask_le q T M)
    (fun r _ hr=>lower (by linarith) hr)

/-- The same actual boundary over all positive complementary moduli, indexed by r+1.
No projection or removal of zero Fourier coordinates occurs in this estimate. -/
theorem exists_tsum_bound (M : ℕ) : ∃C : ℝ,0<C ∧
    ∀(q : ℕ)[NeZero q](χ : DirichletCharacter ℂ q)(T Δ : ℝ),1≤Δ → Δ^2≤T → 2≤(q:ℝ)*T →
      ∀b : Bool,‖∑'r : ℕ,(mask q T M r:ℂ)*
        ∑v∈good ((q:ℝ)*T),finiteBlock (r:=r+1) χ T Δ (frequencyExponent M) b v‖≤
          C*((q:ℝ)*T)^(182-(M:ℝ)) := by
  obtain ⟨C,hC,hb⟩ := exists_finite_bound M
  refine ⟨C,hC,?_⟩
  intro q _ χ T Δ hΔ hDT hQ b
  rw [tsum_eq_sum (s:=moduli q ((q:ℝ)*T) (modulusOrder M+2))]
  · exact hb q χ T Δ hΔ hDT hQ b
  · intro r hr
    have hz : mask q T M r=0 := by
      by_contra h
      exact hr (support (by nlinarith : 1≤T) hQ h)
    rw [hz,Complex.ofReal_zero,zero_mul]

end DirichletWeylBound.AdmissibleShortBroadModulusBoundary
