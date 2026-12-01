module

public import LeanEval.DirichletWeyl.WeylBoundDraft.TernaryThetaRamifiedOddRegularity
public import LeanEval.DirichletWeyl.WeylBoundDraft.TernaryThetaCosetTauRegularity

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.TernaryThetaRamifiedOddTauRegularity
open UpperHalfPlane Complex Set EisensteinSpatialKernel
open TernaryThetaPartialDerivatives TernaryThetaCosetKernel TernaryThetaMajorant
open scoped ContDiff
variable {q : ℕ} [NeZero q]

def jet (χ : DirichletCharacter ℂ q) (z : ℍ) (w : Fin 3→ℤ) (j k : ℕ) (p : ℝ×ℝ) : ℂ :=
  χ (w 0:ZMod q)*(TernaryThetaOddSchwartz.negative z (point (q*q) 0 w):ℂ)*
    TernaryThetaCosetTauRegularity.jet (q*q) 0 z w j k p

omit [NeZero q] in
lemma hasMixedDerivatives (χ : DirichletCharacter ℂ q) (z : ℍ) :
    PlaneJetSeries.HasMixedDerivatives (jet χ z) := by
  intro w j k p hp
  have h := (TernaryThetaCosetTauRegularity.hasMixedDerivatives (q*q) 0 z w j k p hp).const_mul
    (χ (w 0:ZMod q)*(TernaryThetaOddSchwartz.negative z (point (q*q) 0 w):ℂ))
  refine (h.congr_fderiv ?_).congr_of_eventuallyEq (Filter.Eventually.of_forall fun a => ?_)
  · apply ContinuousLinearMap.ext
    intro a
    simp only [jet,gradient_apply,smul_apply,smul_eq_mul]
    ring
  · rfl

lemma bandBounds (χ : DirichletCharacter ℂ q) (z : ℍ) :
    PlaneJetSeries.HasSummableBandBounds (jet χ z) := by
  intro j k δ _ hδ
  obtain ⟨c,hc,hcl⟩ := TernaryThetaCoercivity.compact_lower (isCompact_singleton (x:=z))
  obtain ⟨C,hC,hCu⟩ := TernaryThetaCoercivity.compact_upper (isCompact_singleton (x:=z))
  let A := 2*Real.pi*δ*c
  let D := 2*Real.pi*C
  let E := 2*Real.sqrt C
  have hA : 0<A := by dsimp [A];positivity
  have hD : 0≤D := by dsimp [D];positivity
  have hE : 0≤E := by dsimp [E];positivity
  refine ⟨(fun w => E*D^(k+j)*((1+‖point (q*q) 0 w‖)^(2*(k+j)+1)*Real.exp (-A*‖point (q*q) 0 w‖^2))),
    (TernaryThetaCosetZRegularity.summable_point_polynomial (q*q) 0 hA (2*(k+j)+1)).mul_left _,?_⟩
  intro w p hp
  have hu : ‖uFactor (point (q*q) 0 w)‖≤D*‖point (q*q) 0 w‖^2 :=
    (norm_uFactor_le z _).trans (by dsimp [D];nlinarith [hCu z (mem_singleton z) (point (q*q) 0 w),Real.pi_pos])
  have hv : ‖vFactor z (point (q*q) 0 w)‖≤D*‖point (q*q) 0 w‖^2 := by
    rw [norm_vFactor]
    dsimp [D]
    nlinarith [hCu z (mem_singleton z) (point (q*q) 0 w),Real.pi_pos]
  have hgauss : Real.exp (-(2*Real.pi*p.2)*majorant z (point (q*q) 0 w))≤
      Real.exp (-A*‖point (q*q) 0 w‖^2) := by
    apply Real.exp_le_exp.mpr
    have h1 := mul_le_mul_of_nonneg_left (hcl z (mem_singleton z) (point (q*q) 0 w))
      (show 0≤2*Real.pi*δ by positivity)
    have h2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp.1
      (show 0≤2*Real.pi by positivity)) (nonneg z (point (q*q) 0 w))
    dsimp [A]
    nlinarith
  have hn : ‖(TernaryThetaOddSchwartz.negative z (point (q*q) 0 w):ℂ)‖≤E*(1+‖point (q*q) 0 w‖) := by
    rw [Complex.norm_real,Real.norm_eq_abs]
    exact (TernaryThetaOddVectorBounds.negative_bound hC.le z _ (hCu z (mem_singleton z) _)).trans
      (mul_le_mul_of_nonneg_left (by linarith [norm_nonneg (point (q*q) 0 w)]) hE)
  have ht : ‖TernaryThetaCosetTauRegularity.jet (q*q) 0 z w j k p‖≤
      D^(k+j)*(1+‖point (q*q) 0 w‖)^(2*(k+j))*Real.exp (-A*‖point (q*q) 0 w‖^2) := by
    rw [TernaryThetaCosetTauRegularity.jet,norm_mul,norm_mul,norm_pow,norm_pow,
      TernaryThetaCosetTauRegularity.norm_scalarTerm]
    calc
      _ ≤ ((D*‖point (q*q) 0 w‖^2)^k*(D*‖point (q*q) 0 w‖^2)^j)*Real.exp (-A*‖point (q*q) 0 w‖^2) :=
        mul_le_mul (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hv k)
          (pow_le_pow_left₀ (norm_nonneg _) hu j) (by positivity) (by positivity)) hgauss (by positivity) (by positivity)
      _ = D^(k+j)*‖point (q*q) 0 w‖^(2*(k+j))*Real.exp (-A*‖point (q*q) 0 w‖^2) := by
        rw [←pow_add,mul_pow,←pow_mul]
      _ ≤ _ := by gcongr;linarith [norm_nonneg (point (q*q) 0 w)]
  rw [jet,norm_mul,norm_mul]
  calc
    _ ≤ (1*(E*(1+‖point (q*q) 0 w‖)))*
        (D^(k+j)*(1+‖point (q*q) 0 w‖)^(2*(k+j))*Real.exp (-A*‖point (q*q) 0 w‖^2)) :=
      mul_le_mul (mul_le_mul (DirichletCharacter.norm_le_one χ _) hn (norm_nonneg _) zero_le_one)
        ht (norm_nonneg _) (by positivity)
    _ = _ := by rw [pow_succ];ring_nf

lemma raw_eq_sumJet (χ : DirichletCharacter ℂ q) (z τ : ℍ) :
    TernaryThetaRamifiedOddFinite.raw χ z τ=PlaneJetSeries.sumJet (jet χ z) 0 0 (τ.re,τ.im) := by
  rw [TernaryThetaRamifiedOddBounds.raw_eq]
  unfold PlaneJetSeries.sumJet
  apply tsum_congr
  intro w
  rw [TernaryThetaRamifiedOddRegularity.indexed_formula]
  simp only [jet,TernaryThetaCosetTauRegularity.jet,pow_zero,one_mul,TernaryThetaCosetKernel.term]
  ring

lemma contDiffOn_sumJet (χ : DirichletCharacter ℂ q) (z : ℍ) (j k : ℕ) :
    ContDiffOn ℝ ∞ (PlaneJetSeries.sumJet (jet χ z) j k) PlaneJetSeries.upper :=
  PlaneJetSeries.contDiffOn_sumJet (bandBounds χ z) (hasMixedDerivatives χ z) j k

lemma sumJet_derivatives (χ : DirichletCharacter ℂ q) (z : ℍ) :
    ∀j k p,0<p.2 → HasFDerivAt (PlaneJetSeries.sumJet (jet χ z) j k)
      (gradient (PlaneJetSeries.sumJet (jet χ z) (j+1) k p)
        (PlaneJetSeries.sumJet (jet χ z) j (k+1) p)) p := by
  intro j k p hp
  exact PlaneJetSeries.hasFDerivAt_sumJet (bandBounds χ z) (hasMixedDerivatives χ z) j k hp

lemma summable_jet (χ : DirichletCharacter ℂ q) (z : ℍ) (j k : ℕ) (u v : ℝ) (hv : 0<v) :
    Summable (fun w => jet χ z w j k (u,v)) :=
  (PlaneJetSeries.summable_norm (bandBounds χ z) j k (p:=(u,v)) hv).of_norm

end DirichletWeylBound.TernaryThetaRamifiedOddTauRegularity
