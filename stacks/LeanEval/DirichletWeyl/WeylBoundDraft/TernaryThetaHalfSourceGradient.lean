module

public import LeanEval.DirichletWeyl.WeylBoundDraft.TernaryThetaHalfZDifferential
public import LeanEval.DirichletWeyl.WeylBoundDraft.TernaryThetaHalfJetEnvelope
public import LeanEval.DirichletWeyl.WeylBoundDraft.TernaryThetaOddSourceGradient

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.TernaryThetaHalfSourceGradient
open UpperHalfPlane Complex Set Filter
open TernaryThetaHalfSummandDifferential TernaryThetaHalfZRegularity
open TernaryThetaHalfZDifferential TernaryThetaSelectedDilation TernaryThetaCoordinates
open TernaryThetaRectangularDiscriminant
open scoped ContDiff

def dx (odd : Bool) (x y u v : ℝ) (w : Fin 3 → ℝ) : ℂ :=
  if odd then TernaryThetaOddSourceGradient.dx (2*Real.pi) x y u v w
  else TernaryThetaSummandDifferential.dx (2*Real.pi) x y u v w

def dy (odd : Bool) (x y u v : ℝ) (w : Fin 3 → ℝ) : ℂ :=
  if odd then TernaryThetaOddSourceGradient.dy (2*Real.pi) x y u v w
  else TernaryThetaSummandDifferential.dy (2*Real.pi) x y u v w

lemma first_x (odd : Bool) (M R : ℕ) [NeZero M] [NeZero R] (r : Residues M R)
    (τ : ℍ) (x y : ℝ) (hy : 0 < y) :
    deriv (fun t => ordinary odd M R r τ (t,y)) x =
      ∑' w, dx odd x y τ.re τ.im (physicalPoint M R r w) := by
  have hc : DifferentiableAt ℝ (fun t : ℝ => (t,Real.log y)) x :=
    differentiableAt_id.prodMk (differentiableAt_const _)
  simp_rw [ordinary_eq_tsum]
  rw [CompactSmoothSeriesCurve.deriv_comp (logTerm_smooth odd M R r τ) (logTerm_bounds odd M R r τ) hc]
  apply tsum_congr
  intro w
  have he : logTerm odd M R r τ w ∘ (fun t : ℝ => (t,Real.log y)) =
      fun t => summand odd M R r w t y τ.re τ.im :=
    funext (fun t => logTerm_eq_summand odd M R r τ w t y hy)
  rw [he]
  cases odd
  · exact (TernaryThetaSummandDifferential.derivative_x _ _ _ _ _ _).deriv
  · exact (TernaryThetaOddSourceGradient.derivative_x _ _ _ _ _ _).deriv

lemma first_y (odd : Bool) (M R : ℕ) [NeZero M] [NeZero R] (r : Residues M R)
    (τ : ℍ) (x y : ℝ) (hy : 0 < y) :
    deriv (fun t => ordinary odd M R r τ (x,t)) y =
      ∑' w, dy odd x y τ.re τ.im (physicalPoint M R r w) := by
  have hc : DifferentiableAt ℝ (fun t : ℝ => (x,Real.log t)) y :=
    (differentiableAt_const _).prodMk (Real.differentiableAt_log hy.ne')
  simp_rw [ordinary_eq_tsum]
  rw [CompactSmoothSeriesCurve.deriv_comp (logTerm_smooth odd M R r τ) (logTerm_bounds odd M R r τ) hc]
  apply tsum_congr
  intro w
  have he : logTerm odd M R r τ w ∘ (fun t : ℝ => (x,Real.log t)) =ᶠ[nhds y]
      fun t => summand odd M R r w x t τ.re τ.im := by
    filter_upwards [isOpen_Ioi.mem_nhds hy] with t ht
    exact logTerm_eq_summand odd M R r τ w x t ht
  apply he.deriv_eq.trans
  cases odd
  · exact (TernaryThetaSummandDifferential.derivative_y _ _ _ _ _ _ hy.ne').deriv
  · exact (TernaryThetaOddSourceGradient.derivative_y _ _ _ _ _ _ hy.ne').deriv

lemma scaled_envelope (odd : Bool) (τ : ℍ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ z : ℍ, ∀ w : Fin 3 → ℝ,
    z.im*‖dx odd z.re z.im τ.re τ.im w‖ ≤ C*Real.exp (-(Real.pi*τ.im)*TernaryThetaMajorant.majorant z w) ∧
    z.im*‖dy odd z.re z.im τ.re τ.im w‖ ≤ C*Real.exp (-(Real.pi*τ.im)*TernaryThetaMajorant.majorant z w) := by
  cases odd
  · let A := 2*(2*Real.pi)*τ.im*Real.sqrt τ.im
    let b := Real.pi*τ.im
    have hA : 0 ≤ A := by dsimp [A]; positivity
    have hb : 0 < b := by dsimp [b]; positivity
    refine ⟨A/b, by positivity, fun z w => ?_⟩
    have h := TernaryThetaOddSourceGradient.even_first_bound z τ w
    have hpol := TernaryThetaCuspPairing.polynomial_exp_bound hb 1 (TernaryThetaMajorant.nonneg z w)
    simp only [pow_one,Nat.factorial_one,Nat.cast_one] at hpol
    have hd : (2*(2*Real.pi)*τ.im*TernaryThetaMajorant.majorant z w)*
        ‖TernaryThetaSummandDifferential.kernel (2*Real.pi) z.re z.im τ.re τ.im w‖ ≤
          A/b*Real.exp (-b*TernaryThetaMajorant.majorant z w) := by
      rw [TernaryThetaSummandDifferential.kernel_eq_scalarTerm,norm_mul,Complex.norm_real,
        Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _),TernaryThetaCosetTauRegularity.norm_scalarTerm]
      calc
        _ = A*(TernaryThetaMajorant.majorant z w*Real.exp (-b*TernaryThetaMajorant.majorant z w))*
            Real.exp (-b*TernaryThetaMajorant.majorant z w) := by
          rw [mul_assoc A, mul_assoc (TernaryThetaMajorant.majorant z w),←Real.exp_add]
          dsimp [A,b]
          have he : -(Real.pi*τ.im)*TernaryThetaMajorant.majorant z w +
              -(Real.pi*τ.im)*TernaryThetaMajorant.majorant z w =
                -(2*Real.pi*τ.im)*TernaryThetaMajorant.majorant z w := by ring
          rw [he]
          ring
        _ ≤ _ := by simpa only [div_eq_mul_inv,one_mul] using
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpol hA) (Real.exp_pos _).le
    exact ⟨h.1.trans hd,h.2.trans hd⟩
  · exact TernaryThetaOddSourceGradient.scaled_envelope τ

/-- Both genuine source derivatives have a polynomial envelope on every ORIGINAL cusp tile. -/
lemma cusp_first_bound (odd : Bool) (M R : ℕ) [NeZero M] [NeZero R] (r : Residues M R)
    (σ : Matrix.SpecialLinearGroup (Fin 2) ℤ) (τ : ℍ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z : ℍ, |z.re| ≤ 1/2 → 1 ≤ z.im →
      (σ • z).im*‖deriv (fun t => ordinary odd M R r τ (t,(σ • z).im)) (σ • z).re‖ ≤ C*z.im^6 ∧
      (σ • z).im*‖deriv (fun t => ordinary odd M R r τ ((σ • z).re,t)) (σ • z).im‖ ≤ C*z.im^6 := by
  obtain ⟨A,hA,hg⟩ := scaled_envelope odd τ
  let t : ℍ := ⟨(⟨0,τ.im/2⟩:ℂ),by dsimp; positivity⟩
  obtain ⟨C,hC,hraw⟩ := TernaryThetaHalfCuspBounds.even_raw_bound M R r σ t.im_pos
  refine ⟨A*C,mul_nonneg hA hC,?_⟩
  intro z hx hy
  have h (F : (Fin 3 → ℤ) → ℂ)
      (hF : ∀ w, (σ • z).im*‖F w‖ ≤ A*Real.exp (-(Real.pi*τ.im)*
        TernaryThetaMajorant.majorant (σ • z) (physicalPoint M R r w))) :
      (σ • z).im*‖∑' w, F w‖ ≤ A*C*z.im^6 := by
    have hb (w : Fin 3 → ℤ) : (σ • z).im*‖F w‖ ≤
        A*‖TernaryThetaRectangularEvenKernel.term M R r (halfSource (σ • z)) t w‖ := by
      apply (hF w).trans_eq
      rw [TernaryThetaRectangularEvenRegularity.norm_term,physicalPoint,majorant_dilate]
      congr 2
      dsimp [t]
      ring
    have hs := (TernaryThetaRectangularEvenKernel.summable M R r (halfSource (σ • z)) t).norm.mul_left A
    have ht := TernaryThetaCosetGradient.scaled_tsum_bound F _ hs (σ • z).im (σ • z).im_pos.le hb
    rw [tsum_mul_left,TernaryThetaHalfJetEnvelope.norm_even_raw_pure M R r (halfSource (σ • z)) t rfl] at ht
    exact ht.trans (by simpa only [mul_assoc] using mul_le_mul_of_nonneg_left (hraw z hx hy t le_rfl) hA)
  rw [first_x odd M R r τ _ _ (σ • z).im_pos,first_y odd M R r τ _ _ (σ • z).im_pos]
  exact ⟨h _ (fun w => (hg (σ • z) (physicalPoint M R r w)).1),
    h _ (fun w => (hg (σ • z) (physicalPoint M R r w)).2)⟩

end DirichletWeylBound.TernaryThetaHalfSourceGradient
