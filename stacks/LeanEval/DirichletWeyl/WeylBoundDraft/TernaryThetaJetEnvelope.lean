module

public import LeanEval.DirichletWeyl.WeylBoundDraft.TernaryThetaCuspJets
public import LeanEval.DirichletWeyl.WeylBoundDraft.TernaryThetaDomainPairing
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.TernaryThetaJetEnvelope
open UpperHalfPlane Complex MeasureTheory Set
open TernaryThetaMajorant TernaryThetaDiscriminant TernaryThetaCosetKernel
open TernaryThetaCosetTauRegularity TernaryThetaPartialDerivatives

lemma measurable_jet (N : ℕ) (r : Residues N) (w : Fin 3 → ℤ) (j k : ℕ) (p : ℝ × ℝ) :
    Measurable (fun z : ℍ => jet N r z w j k p) := by
  have hR : Continuous (fun z : ℍ => majorant z (point N r w)) :=
    (TernaryThetaCoercivity.continuous_majorant.comp (f := fun z : ℍ => (z,point N r w)) (continuous_id.prodMk continuous_const))
  have hv : Continuous (fun z : ℍ => vFactor z (point N r w)) :=
    Complex.continuous_ofReal.comp (continuous_const.mul hR)
  exact (((hv.pow k).mul continuous_const).mul
    ((continuous_const.add (hv.mul continuous_const)).cexp)).measurable

lemma measurable_sumJet (N : ℕ) (r : Residues N) (j k : ℕ) (p : ℝ × ℝ) :
    Measurable (fun z : ℍ => PlaneJetSeries.sumJet (jet N r z) j k p) :=
  Measurable.tsum (fun w => measurable_jet N r w j k p)

lemma term_pure (N : ℕ) (r : Residues N) (z τ : ℍ) (hτ : τ.re = 0) (w : Fin 3 → ℤ) :
    term N r z τ w = (‖term N r z τ w‖ : ℂ) := by
  rw [norm_term]
  unfold term scalarTerm
  rw [hτ,Complex.ofReal_zero,mul_zero,zero_add]
  rw [vFactor,←Complex.ofReal_mul,←Complex.ofReal_exp]
  congr 2
  ring

lemma norm_raw_pure (N : ℕ) [NeZero N] (r : Residues N) (z τ : ℍ) (hτ : τ.re = 0) :
    (∑' w, ‖term N r z τ w‖) = ‖raw N r z τ‖ := by
  have he : raw N r z τ = ((∑' w, ‖term N r z τ w‖ : ℝ) : ℂ) := by
    calc
      raw N r z τ = ∑' w, (‖term N r z τ w‖ : ℂ) := tsum_congr (term_pure N r z τ hτ)
      _ = _ := (Complex.ofRealCLM.map_tsum (TernaryThetaCosetKernel.summable_norm N r z τ)).symm
  rw [he,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (tsum_nonneg (fun _ => norm_nonneg _))]

/-- Uniform in the full horizontal variable and a positive height band, every actual
mixed jet is dominated by a fixed positive-height genuine theta kernel. -/
lemma sumJet_bound (N : ℕ) [NeZero N] (r : Residues N) {δ : ℝ} (hδ : 0 < δ) (j k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ τ : ℍ, ∀ z : ℍ, ∀ p : ℝ × ℝ, δ ≤ p.2 →
      ‖PlaneJetSeries.sumJet (jet N r z) j k p‖ ≤ C * ‖normalized N r z τ‖ := by
  let τ : ℍ := ⟨(⟨0,δ/2⟩ : ℂ),by dsimp; positivity⟩
  let D := (2*Real.pi)^(k+j) * ((k+j).factorial:ℝ)/(Real.pi*δ)^(k+j)
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hsqrt : 0 < Real.sqrt τ.im := Real.sqrt_pos.mpr τ.im_pos
  refine ⟨D / Real.sqrt τ.im,by positivity,τ,?_⟩
  intro z p hp
  have hs := PlaneJetSeries.summable_norm (bandBounds N r z) j k (hδ.trans_le hp)
  have hb (w : Fin 3 → ℤ) : ‖jet N r z w j k p‖ ≤ D*‖term N r z τ w‖ := by
    let R := majorant z (point N r w)
    have hR : 0 ≤ R := nonneg _ _
    have hpol : R^(k+j)*Real.exp (-(Real.pi*δ)*R) ≤ ((k+j).factorial:ℝ)/(Real.pi*δ)^(k+j) :=
      TernaryThetaCuspJets.polynomial_exp_bound (by positivity) hR _
    have hexp : Real.exp (-(2*Real.pi*p.2)*R) ≤
        Real.exp (-(Real.pi*δ)*R)*Real.exp (-(Real.pi*δ)*R) := by
      rw [←Real.exp_add]
      apply Real.exp_le_exp.mpr
      nlinarith [Real.pi_pos,mul_nonneg (sub_nonneg.mpr hp) hR]
    calc
      _ ≤ ((2*Real.pi)*R)^k*((2*Real.pi)*R)^j * Real.exp (-(2*Real.pi*p.2)*R) := by
        rw [jet,norm_mul,norm_mul,norm_pow,norm_pow,norm_scalarTerm,norm_vFactor]
        gcongr
        exact norm_uFactor_le _ _
      _ ≤ (2*Real.pi)^(k+j)*(R^(k+j)*Real.exp (-(Real.pi*δ)*R))*Real.exp (-(Real.pi*δ)*R) := by
        calc
          _ ≤ ((2*Real.pi)*R)^k*((2*Real.pi)*R)^j *
              (Real.exp (-(Real.pi*δ)*R)*Real.exp (-(Real.pi*δ)*R)) :=
            mul_le_mul_of_nonneg_left hexp (by positivity)
          _ = _ := by rw [←pow_add,mul_pow];ring
      _ ≤ D*‖term N r z τ w‖ := by
        rw [norm_term]
        have he : -(2*Real.pi*τ.im)*majorant z (point N r w) = -(Real.pi*δ)*R := by dsimp [τ,R];ring
        rw [he]
        exact mul_le_mul_of_nonneg_right
          (by simpa only [D,mul_div_assoc] using mul_le_mul_of_nonneg_left hpol (by positivity : 0 ≤ (2*Real.pi)^(k+j))) (by positivity)
  calc
    _ ≤ ∑' w, ‖jet N r z w j k p‖ := norm_tsum_le_tsum_norm hs
    _ ≤ ∑' w, D*‖term N r z τ w‖ := hs.tsum_le_tsum hb ((TernaryThetaCosetKernel.summable_norm N r z τ).mul_left D)
    _ = D*‖raw N r z τ‖ := by rw [tsum_mul_left,norm_raw_pure N r z τ rfl]
    _ = _ := by rw [normalized,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hsqrt];field_simp

end DirichletWeylBound.TernaryThetaJetEnvelope
