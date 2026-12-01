module

public import LeanEval.DirichletWeyl.WeylBoundDraft.OriginalMaassCentralReality
public import LeanEval.DirichletWeyl.WeylBoundDraft.OriginalFiniteCubicMoment

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.OriginalRealCubicMoment
open Complex OriginalCubicSpectralBasis OriginalFiniteCubicMoment
local notation "conj" => starRingEnd ℂ
variable {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}

lemma term_real (hχ : χ.IsPrimitive) (b : Basis χ) (w : ℝ→ℝ) (i : b.ι) :
    multiplier b (fun lam => (w lam:ℂ)) i*b.central i^3=
      ((‖OriginalHeckeCoefficients.coefficient χ (b.vector i) (b.lam i) (b.he i) 1‖^2*
        w (b.lam i)*(b.central i).re^3:ℝ):ℂ) := by
  have hc := congrArg (fun z : ℂ => z^3) (OriginalMaassCentralReality.central_eq_real hχ b i)
  rw [hc,multiplier]
  push_cast
  rfl

lemma term_im (hχ : χ.IsPrimitive) (b : Basis χ) (w : ℝ→ℝ) (i : b.ι) :
    (multiplier b (fun lam => (w lam:ℂ)) i*b.central i^3).im=0 := by
  rw [term_real hχ b w i]
  rfl

lemma moment_real (hχ : χ.IsPrimitive) (b : Basis χ) (w : ℝ→ℝ) (L : ℝ) (hL : 0≤L) :
    moment b L hL (fun lam => (w lam:ℂ))=
      ((∑i∈b.evenCutoff L hL,‖OriginalHeckeCoefficients.coefficient χ (b.vector i) (b.lam i) (b.he i) 1‖^2*
        w (b.lam i)*(b.central i).re^3:ℝ):ℂ) := by
  rw [moment]
  push_cast
  apply Finset.sum_congr rfl
  intro i hi
  simpa only [ofReal_mul,ofReal_pow] using term_real hχ b w i

lemma moment_conjugate (hχ : χ.IsPrimitive) (b : Basis χ) (w : ℝ→ℝ) (L : ℝ) (hL : 0≤L) :
    conj (moment b L hL (fun lam => (w lam:ℂ)))=moment b L hL (fun lam => (w lam:ℂ)) := by
  rw [moment_real hχ b w L hL,conj_ofReal]

lemma moment_im (hχ : χ.IsPrimitive) (b : Basis χ) (w : ℝ→ℝ) (L : ℝ) (hL : 0≤L) :
    (moment b L hL (fun lam => (w lam:ℂ))).im=0 :=
  Complex.conj_eq_iff_im.mp (moment_conjugate hχ b w L hL)

lemma term_zero_of_odd (b : Basis χ) (w : ℝ→ℝ) (i : b.ι) (hi : b.parity i= -1) :
    multiplier b (fun lam => (w lam:ℂ)) i*b.central i^3=0 := by
  rw [b.central_odd i hi,zero_pow (by norm_num : (3:ℕ)≠0),mul_zero]

lemma term_zero_of_rho1_zero (b : Basis χ) (w : ℝ→ℝ) (i : b.ι)
    (hρ : OriginalHeckeCoefficients.coefficient χ (b.vector i) (b.lam i) (b.he i) 1=0) :
    multiplier b (fun lam => (w lam:ℂ)) i*b.central i^3=0 := by
  simp [multiplier,hρ]

/-- A strictly positive harmonic factor preserves the unresolved sign of the actual central value. -/
lemma term_nonnegative_iff (hχ : χ.IsPrimitive) (b : Basis χ) (w : ℝ→ℝ) (i : b.ι)
    (hw : 0<w (b.lam i))
    (hρ : OriginalHeckeCoefficients.coefficient χ (b.vector i) (b.lam i) (b.he i) 1≠0) :
    0≤(multiplier b (fun lam => (w lam:ℂ)) i*b.central i^3).re ↔0≤(b.central i).re := by
  rw [term_real hχ b w i,ofReal_re]
  rw [mul_nonneg_iff_of_pos_left (mul_pos (pow_pos (norm_pos_iff.mpr hρ) 2) hw)]
  exact (by decide : Odd (3:ℕ)).pow_nonneg_iff

end DirichletWeylBound.OriginalRealCubicMoment
