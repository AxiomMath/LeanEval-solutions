module
public import LeanEval.DirichletWeyl.WeylBoundDraft.TernaryThetaCuspBound
public import LeanEval.DirichletWeyl.WeylBoundDraft.TernaryThetaCosetTauRegularity
import all LeanEval.DirichletWeyl.WeylBoundDraft.PlaneJetSeries

set_option maxSynthPendingDepth 3

@[expose] public section
noncomputable section
namespace DirichletWeylBound.TernaryThetaCuspJets
open Matrix UpperHalfPlane TernaryThetaMajorant TernaryThetaDiscriminant
open TernaryThetaCosetKernel TernaryThetaCosetTauRegularity TernaryThetaPartialDerivatives
open TernaryThetaGaussianScale
open scoped MatrixGroups

lemma polynomial_exp_bound {a x : ℝ} (ha : 0 < a) (hx : 0 ≤ x) (n : ℕ) :
    x^n * Real.exp (-a*x) ≤ (n.factorial:ℝ)/a^n := by
  have hf : 0 < (n.factorial:ℝ) := by positivity
  have hp := (div_le_iff₀ hf).mp (Real.pow_div_factorial_le_exp (a*x) (mul_nonneg ha.le hx) n)
  have hh := mul_le_mul_of_nonneg_right hp (Real.exp_pos (-a*x)).le
  have he : Real.exp (a*x)*(n.factorial:ℝ)*Real.exp (-a*x) = (n.factorial:ℝ) := by
    rw [mul_right_comm,←Real.exp_add]
    simp
  rw [he,mul_pow] at hh
  apply (le_div_iff₀ (pow_pos ha n)).mpr
  nlinarith only [hh]

/-- Every genuine mixed tau derivative has the same polynomial cusp-height envelope;
its polynomial in the majorant is absorbed into half of the actual Gaussian. -/
lemma jet_bound (N : ℕ) [NeZero N] (r : Residues N) (σ : SL(2,ℤ))
    {δ : ℝ} (hδ : 0 < δ) (j k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z : ℍ, |z.re| ≤ 1/2 → 1 ≤ z.im →
      ∀ p : ℝ × ℝ, δ ≤ p.2 → ∀ w : Fin 3 → ℤ,
        ‖jet N r (σ • z) w j k p‖ ≤ C*z.im^6*tripleWeight w := by
  obtain ⟨C,hC,h⟩ := TernaryThetaCuspBound.summand_bound N r σ (show 0 < δ/2 by positivity)
  let D := (2*Real.pi)^(k+j) * ((k+j).factorial:ℝ)/(Real.pi*δ)^(k+j)
  have hD : 0 ≤ D := by dsimp [D]; positivity
  refine ⟨D*C,mul_nonneg hD hC,?_⟩
  intro z hx hy p hp w
  let R := majorant (σ • z) (point N r w)
  have hR : 0 ≤ R := nonneg _ _
  have hu : ‖uFactor (point N r w)‖ ≤ (2*Real.pi)*R := norm_uFactor_le _ _
  have hv : ‖vFactor (σ • z) (point N r w)‖ = (2*Real.pi)*R := norm_vFactor _ _
  have hvp : 0 < p.2 := hδ.trans_le hp
  let τ : ℍ := ⟨(⟨p.1,p.2/2⟩ : ℂ),by dsimp; positivity⟩
  have ht := h z hx hy τ (by change δ/2 ≤ p.2/2; linarith) w
  have hg : Real.exp (-(2*Real.pi*p.2)*R) =
      Real.exp (-(Real.pi*p.2)*R) * Real.exp (-(Real.pi*p.2)*R) := by
    rw [←Real.exp_add]
    congr 1
    ring
  have hpol : R^(k+j)*Real.exp (-(Real.pi*p.2)*R) ≤
      ((k+j).factorial:ℝ)/(Real.pi*δ)^(k+j) := by
    calc
      _ ≤ R^(k+j)*Real.exp (-(Real.pi*δ)*R) := by
        gcongr
      _ ≤ _ := polynomial_exp_bound (by positivity) hR (k+j)
  have he : Real.exp (-(Real.pi*p.2)*R) = ‖term N r (σ • z) τ w‖ := by
    rw [norm_term]
    dsimp [τ,R]
    congr 1
    ring
  calc
    ‖jet N r (σ • z) w j k p‖ ≤
        ((2*Real.pi)*R)^k * ((2*Real.pi)*R)^j * Real.exp (-(2*Real.pi*p.2)*R) := by
      rw [jet,norm_mul,norm_mul,norm_pow,norm_pow,norm_scalarTerm,hv]
      gcongr
    _ = (2*Real.pi)^(k+j) * (R^(k+j)*Real.exp (-(Real.pi*p.2)*R)) *
        Real.exp (-(Real.pi*p.2)*R) := by
      rw [←pow_add,mul_pow,hg]
      ring
    _ ≤ D * ‖term N r (σ • z) τ w‖ := by
      dsimp only [D]
      rw [←he]
      exact mul_le_mul_of_nonneg_right (by
        simpa only [mul_div_assoc] using mul_le_mul_of_nonneg_left hpol (by positivity : 0 ≤ (2*Real.pi)^(k+j))) (Real.exp_pos _).le
    _ ≤ D * (C*z.im^6*tripleWeight w) := mul_le_mul_of_nonneg_left ht hD
    _ = _ := by ring

lemma sumJet_bound (N : ℕ) [NeZero N] (r : Residues N) (σ : SL(2,ℤ))
    {δ : ℝ} (hδ : 0 < δ) (j k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z : ℍ, |z.re| ≤ 1/2 → 1 ≤ z.im →
      ∀ p : ℝ × ℝ, δ ≤ p.2 →
        ‖PlaneJetSeries.sumJet (jet N r (σ • z)) j k p‖ ≤ C*z.im^6 := by
  obtain ⟨C,hC,h⟩ := jet_bound N r σ hδ j k
  refine ⟨C*(∑' w,tripleWeight w),mul_nonneg hC (tsum_nonneg tripleWeight_nonneg),?_⟩
  intro z hx hy p hp
  have hs := PlaneJetSeries.summable_norm (bandBounds N r (σ • z)) j k (hδ.trans_le hp)
  calc
    _ ≤ ∑' w, ‖jet N r (σ • z) w j k p‖ := norm_tsum_le_tsum_norm hs
    _ ≤ ∑' w, C*z.im^6*tripleWeight w := hs.tsum_le_tsum (h z hx hy p hp) (summable_tripleWeight.mul_left _)
    _ = _ := by rw [tsum_mul_left]; ring

end DirichletWeylBound.TernaryThetaCuspJets
