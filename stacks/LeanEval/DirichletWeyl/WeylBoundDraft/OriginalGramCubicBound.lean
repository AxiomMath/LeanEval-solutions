module

public import LeanEval.DirichletWeyl.WeylBoundDraft.UniversalKernelCubicBound
public import LeanEval.DirichletWeyl.WeylBoundDraft.CommonSeedKernelScaling
public import LeanEval.DirichletWeyl.WeylBoundDraft.PrimalBlockSupport

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.OriginalGramCubicBound
open Real MeasureTheory Set UniversalKernelCubicBound

lemma scaling_bound {A z C K : ℝ} (hz : 0<z) (hC : 0<C) (hs : z^2=A) :
    z⁻¹*(K*(z/C)^3)=K*A/C^3 := by
  rw [←hs]
  field_simp

/-- The literal common-seed Gram integral is cubically small in the modulus. -/
theorem norm_gram_le (F G : ℝ→ℂ) (hFm : Integrable (momentDensity F)) {CG : ℝ}
    (hG : ∀s,‖G s‖≤CG*exp s) (n m : ℕ) (hn : 0<n) (hm : 0<m) {C : ℝ} (hC : 0<C) :
    ‖∫y in Ioi (0:ℝ),∫v:ℝ,PoincareGram.gramKernel (n:ℤ) (m:ℤ)
      (PoincareBesselScaling.seed n (LogSchwartzSeed.seed F))
      (PoincareBesselScaling.seed m (LogSchwartzSeed.seed G)) C y v‖≤
      constant F CG*((n:ℝ)*m)/C^3 := by
  have hp : (0:ℝ)<(n:ℝ)*m := mul_pos (by exact_mod_cast hn) (by exact_mod_cast hm)
  have hs := Real.sqrt_pos.mpr hp
  rw [CommonSeedKernelScaling.integral_scale n m hn hm _ _ hC,norm_mul,norm_inv,
    Complex.norm_real,Real.norm_eq_abs,abs_of_pos hs]
  exact (mul_le_mul_of_nonneg_left (norm_value_le F G hFm (div_pos hs hC) hG)
    (inv_nonneg.mpr hs.le)).trans_eq (scaling_bound hs hC (Real.sq_sqrt hp.le))

/-- The genuine compact cutoffs have the same modulus bound, uniformly in k. -/
theorem norm_cutoff_gram_le (F G : ℝ→ℂ) (hFm : Integrable (momentDensity F)) {CG : ℝ}
    (hG : ∀s,‖G s‖≤CG*exp s) (n m : ℕ) (hn : 0<n) (hm : 0<m) {C : ℝ} (hC : 0<C) (k : ℕ) :
    ‖∫y in Ioi (0:ℝ),∫v:ℝ,PoincareGram.gramKernel (n:ℤ) (m:ℤ)
      (PoincareBesselScaling.seed n (PositiveSeedApproximation.approximation k (LogSchwartzSeed.seed F)))
      (PoincareBesselScaling.seed m (PositiveSeedApproximation.approximation k (LogSchwartzSeed.seed G))) C y v‖≤
      constant F CG*((n:ℝ)*m)/C^3 := by
  have hp : (0:ℝ)<(n:ℝ)*m := mul_pos (by exact_mod_cast hn) (by exact_mod_cast hm)
  have hs := Real.sqrt_pos.mpr hp
  rw [CommonSeedKernelScaling.integral_scale n m hn hm _ _ hC,norm_mul,norm_inv,
    Complex.norm_real,Real.norm_eq_abs,abs_of_pos hs]
  exact (mul_le_mul_of_nonneg_left (norm_cutoff_le F G hFm (div_pos hs hC) hG k)
    (inv_nonneg.mpr hs.le)).trans_eq (scaling_bound hs hC (Real.sq_sqrt hp.le))

lemma norm_coefficient {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (n m : ℤ) (r : ℕ+) :
    ‖PoincareGram.gramCoefficient χ n m r‖≤((q*r.val:ℕ):ℝ) := by
  let : NeZero r.val := ⟨r.ne_zero⟩
  rw [PoincareGram.gramCoefficient,Complex.norm_conj]
  exact PrimalBlockSupport.norm_twistedKloosterman_le χ _ _

/-- Each original coefficient times Gram integral admits the genuine reciprocal-square bound. -/
theorem norm_term_le (F G : ℝ→ℂ) (hFm : Integrable (momentDensity F)) {CG : ℝ}
    (_hCG : 0≤CG) (hG : ∀s,‖G s‖≤CG*exp s) (n m : ℕ) (hn : 0<n) (hm : 0<m)
    {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (r : ℕ+) :
    ‖PoincareGram.gramCoefficient χ (n:ℤ) (m:ℤ) r *
      (∫y in Ioi (0:ℝ),∫v:ℝ,PoincareGram.gramKernel (n:ℤ) (m:ℤ)
        (PoincareBesselScaling.seed n (LogSchwartzSeed.seed F))
        (PoincareBesselScaling.seed m (LogSchwartzSeed.seed G)) ((q*r.val:ℕ):ℝ) y v)‖ ≤
      constant F CG*((n:ℝ)*m)/((q*r.val:ℕ):ℝ)^2 := by
  have hC : (0:ℝ)<(q*r.val:ℕ) := by exact_mod_cast Nat.mul_pos (NeZero.pos q) r.property
  rw [norm_mul]
  apply (mul_le_mul (norm_coefficient χ _ _ r) (norm_gram_le F G hFm hG n m hn hm hC)
    (norm_nonneg _) hC.le).trans_eq
  field_simp

/-- The reciprocal-square coefficient bound is uniform for the true spatial cutoffs. -/
theorem norm_cutoff_term_le (F G : ℝ→ℂ) (hFm : Integrable (momentDensity F)) {CG : ℝ}
    (_hCG : 0≤CG) (hG : ∀s,‖G s‖≤CG*exp s) (n m : ℕ) (hn : 0<n) (hm : 0<m)
    {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (r : ℕ+) (k : ℕ) :
    ‖PoincareGram.gramCoefficient χ (n:ℤ) (m:ℤ) r *
      (∫y in Ioi (0:ℝ),∫v:ℝ,PoincareGram.gramKernel (n:ℤ) (m:ℤ)
        (PoincareBesselScaling.seed n (PositiveSeedApproximation.approximation k (LogSchwartzSeed.seed F)))
        (PoincareBesselScaling.seed m (PositiveSeedApproximation.approximation k (LogSchwartzSeed.seed G)))
        ((q*r.val:ℕ):ℝ) y v)‖ ≤ constant F CG*((n:ℝ)*m)/((q*r.val:ℕ):ℝ)^2 := by
  have hC : (0:ℝ)<(q*r.val:ℕ) := by exact_mod_cast Nat.mul_pos (NeZero.pos q) r.property
  rw [norm_mul]
  apply (mul_le_mul (norm_coefficient χ _ _ r) (norm_cutoff_gram_le F G hFm hG n m hn hm hC k)
    (norm_nonneg _) hC.le).trans_eq
  field_simp

end DirichletWeylBound.OriginalGramCubicBound
