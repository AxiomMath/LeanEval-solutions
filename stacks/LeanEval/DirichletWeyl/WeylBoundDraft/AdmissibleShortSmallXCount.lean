module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AdmissibleShortOuterMass

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.AdmissibleShortSmallXCount
open Real

lemma card_initial (N : ℕ) : (PositiveFourReindex.initial N).card=N := by
  rw [PositiveFourReindex.initial,Finset.card_image_of_injective,Finset.card_range]
  intro i j h
  have hh := congrArg PNat.val h
  exact Nat.succ.inj hh

lemma card_box (N : Fin 4→ℕ) : (PositiveFourReindex.box N).card=N 0*N 1*N 2*N 3 := by
  simp only [PositiveFourReindex.box,Finset.product_eq_sprod,Finset.card_product,card_initial]
  ring

/-- Explicit polynomial cost of the original four finite cutoff coordinates. -/
def exponent (M : ℕ) : ℝ := 3*(AdmissibleShortFiniteRestriction.frequencyExponent M:ℝ)+
  AdmissibleShortFiniteRestriction.modulusOrder M

lemma exponent_nonneg (M : ℕ) : 0≤exponent M := by
  unfold exponent AdmissibleShortFiniteRestriction.modulusOrder
  positivity

lemma cutoff_card_bound {q : ℕ}[NeZero q]{T : ℝ}(hQ : 0<(q:ℝ)*T)(M : ℕ) :
    ((PositiveFourReindex.box (AdmissibleShortHFullFamily.cutoffs q T M)).card:ℝ)≤((q:ℝ)*T)^exponent M := by
  have hq : (1:ℝ)≤q := by exact_mod_cast (NeZero.one_le : 1≤q)
  have hq0 : (0:ℝ)<q := by linarith
  have hf : (AdmissibleShortHFullFamily.frequencyCutoff q T M:ℝ)≤
      ((q:ℝ)*T)^(AdmissibleShortFiniteRestriction.frequencyExponent M:ℝ) := Nat.floor_le (by positivity)
  have hm : (AdmissibleShortHFullFamily.modulusCutoff q T M:ℝ)≤
      ((q:ℝ)*T)^AdmissibleShortFiniteRestriction.modulusOrder M := by
    exact (Nat.floor_le (by positivity : 0≤((q:ℝ)*T)^AdmissibleShortFiniteRestriction.modulusOrder M/(q:ℝ))).trans
      (div_le_self (by positivity) hq)
  rw [card_box]
  simp only [Nat.cast_mul]
  change (AdmissibleShortHFullFamily.frequencyCutoff q T M:ℝ)*
    (AdmissibleShortHFullFamily.frequencyCutoff q T M:ℝ)*(AdmissibleShortHFullFamily.frequencyCutoff q T M:ℝ)*
      (AdmissibleShortHFullFamily.modulusCutoff q T M:ℝ)≤_
  calc
    _ ≤ (((q:ℝ)*T)^(AdmissibleShortFiniteRestriction.frequencyExponent M:ℝ))*
        (((q:ℝ)*T)^(AdmissibleShortFiniteRestriction.frequencyExponent M:ℝ))*
        (((q:ℝ)*T)^(AdmissibleShortFiniteRestriction.frequencyExponent M:ℝ))*
        ((q:ℝ)*T)^AdmissibleShortFiniteRestriction.modulusOrder M := by gcongr
    _ = (((q:ℝ)*T)^(AdmissibleShortFiniteRestriction.frequencyExponent M:ℝ))^3*
        ((q:ℝ)*T)^AdmissibleShortFiniteRestriction.modulusOrder M := by ring
    _ = _ := by
      rw [←Real.rpow_natCast,←Real.rpow_mul hQ.le,←Real.rpow_add hQ]
      congr 1
      unfold exponent
      ring

/-- The true retained spatial box costs only Q^5 after its square-root Jacobian. -/
lemma volume_bound {Q : ℝ}(hQ : 2≤Q){v : DyadicTailSummation.Index}
    (hv : v∈AdmissibleShortDyadicWindow.good Q) : Real.sqrt (NormalizedMinusEstimate.volumeScale v.2)≤Q^5 := by
  have h := AdmissibleShortDyadicWindow.inside_bounds hQ ((AdmissibleShortDyadicWindow.mem_good hQ v).mp hv)
  have h0 : DyadicPoisson.scales v.2 0≤Q^3 := h.2.1
  have h1 : DyadicPoisson.scales v.2 1≤Q^3 := h.2.2.1
  have h2 : DyadicPoisson.scales v.2 2≤Q^3 := h.2.2.2
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity,?_⟩
  calc
    NormalizedMinusEstimate.volumeScale v.2≤Q^3*Q^3*Q^3 := by
      unfold NormalizedMinusEstimate.volumeScale
      exact mul_le_mul (mul_le_mul h0 h1 (DyadicPoisson.scales_pos _ _).le (by positivity)) h2
        (DyadicPoisson.scales_pos _ _).le (by positivity)
    _ = Q^9 := by ring
    _ ≤ Q^10 := pow_le_pow_right₀ (by linarith) (by decide)
    _ = (Q^5)^2 := by ring

end DirichletWeylBound.AdmissibleShortSmallXCount
