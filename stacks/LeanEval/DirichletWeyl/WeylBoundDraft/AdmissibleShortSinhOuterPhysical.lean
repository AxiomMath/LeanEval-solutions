module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AdmissibleShortSinhOuterIntegral
public import LeanEval.DirichletWeyl.WeylBoundDraft.AdmissibleShortSinhPhysical

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
open Complex Real Set MeasureTheory
namespace DirichletWeylBound.AdmissibleShortSinhOuterPhysical
open DyadicRescale NormalizedMinusEstimate TriplePhaseFourier
open ProductMellin PhysicalProfileDyadic HOctantPoisson

/-- The actual original spatial Jacobian multiplies the exact outer-v unit term. -/
def fourier {q : ℕ}(χ : DirichletCharacter ℂ q)(T Δ d c R : ℝ)(n : DyadicSeries.Scale)(m : Fin 3→ℝ) : ℂ :=
  (Real.sqrt (volumeScale n):ℂ)*AdmissibleShortSinhOuterIntegral.unit χ T Δ (firstScale q n)
    (secondScale q d n) (argumentScale n c) R (fun i=>m i*DyadicPoisson.scales n i/c)

/-- Literal complete arithmetic coefficient and reciprocal modulus of the original outer term. -/
def term {q r : ℕ}[NeZero q][NeZero r](χ : DirichletCharacter ℂ q)(T Δ d R : ℝ)
    (n : DyadicSeries.Scale)(m : Frequency) : ℂ :=
  (AdmissibleShortDyadicPoisson.dualCoefficient (r:=r) χ true m*
    fourier χ T Δ d ((q*r:ℕ):ℝ) R n (fun i=>(m i:ℝ)))/((q*r:ℕ):ℂ)

def positive {q : ℕ}[NeZero q](χ : DirichletCharacter ℂ q)(T Δ d R : ℝ)
    (n : DyadicSeries.Scale)(r : ℕ+)(m : Frequency) : ℂ :=
  letI : NeZero r.val := ⟨r.ne_zero⟩
  term (r:=r.val) χ T Δ d R n m

/-- Original broad selected arithmetic family, before any principal/nonprincipal projection. -/
def family {q : ℕ}[NeZero q](χ : DirichletCharacter ℂ q)(T Δ R : ℝ)(M : ℕ)
    (S : DyadicTailSummation.Index→Finset (Index 4)) : ℂ :=
  AdmissibleShortPhysicalMassBound.family q T M S (fun v e z=>positive χ T Δ ((v.1+1:ℕ):ℝ) R v.2 z.2.2
    (octant e (HActualMellin.frequency z)))

lemma norm_term_le {q r : ℕ}[NeZero q][NeZero r](χ : DirichletCharacter ℂ q)(T Δ d R : ℝ)
    (n : DyadicSeries.Scale)(m : Frequency) :
    ‖term (r:=r) χ T Δ d R n m‖≤‖fourier χ T Δ d ((q*r:ℕ):ℝ) R n (fun i=>(m i:ℝ))‖ := by
  have hc : (0:ℝ)<(q*r:ℕ) := by exact_mod_cast NeZero.pos (q*r)
  rw [term,norm_div,norm_mul,Complex.norm_natCast]
  apply (div_le_iff₀ hc).mpr
  exact (mul_le_mul_of_nonneg_right (ShortCompleteSumBound.norm_dualCoefficient_le χ true m)
    (norm_nonneg _)).trans_eq (mul_comm _ _)

theorem exists_fourier_bound (N : ℕ) : ∃C : ℝ,0<C ∧
    ∀{q : ℕ}[NeZero q](χ : DirichletCharacter ℂ q)(T Δ d c R : ℝ)(n : DyadicSeries.Scale)(m : Fin 3→ℝ),
      1≤Δ → Δ^2≤T → 0<d →
      ‖fourier χ T Δ d c R n m‖≤(C*T/(1+Δ/2)^N)*Real.sqrt (volumeScale n) := by
  obtain ⟨C,hC,hb⟩ := AdmissibleShortSinhOuterIntegral.exists_unit_bound N
  refine ⟨C,hC,?_⟩
  intro q _ χ T Δ d c R n m hΔ hDT hd
  have hq : (0:ℝ)<q := by exact_mod_cast NeZero.pos q
  have hY₁ : 0<firstScale q n := div_pos (DyadicPoisson.scales_pos n 0) hq
  have hY₂ : 0<secondScale q d n := by
    unfold secondScale
    exact div_pos (mul_pos (mul_pos (sq_pos_of_pos hd) (DyadicPoisson.scales_pos n 1))
      (DyadicPoisson.scales_pos n 2)) (sq_pos_of_pos hq)
  rw [fourier,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _)]
  exact (mul_le_mul_of_nonneg_left (hb χ T Δ _ _ _ R _ hΔ hDT hY₁ hY₂) (Real.sqrt_nonneg _)).trans_eq (mul_comm _ _)

/-- Every original selected physical family has arbitrary outer-v width saving, with only
its explicit original finite cutoff cost; no stationary or prime-field hypothesis is used. -/
theorem exists_family_bound (N : ℕ) : ∃C : ℝ,0<C ∧
    ∀(q : ℕ)[NeZero q](χ : DirichletCharacter ℂ q)(T Δ R : ℝ)(M K : ℕ)
      (S : DyadicTailSummation.Index→Finset (Index 4)),
      2≤(q:ℝ)*T → 1≤Δ → Δ^2≤T → (∀v,S v⊆packets 4 K) →
      (∀i,4*((AdmissibleShortHFullFamily.cutoffs q T M i:ℝ)+1)≤(2:ℝ)^K) →
      ‖family χ T Δ R M S‖≤C*T/(1+Δ/2)^N*((q:ℝ)*T)^AdmissibleShortPhysicalMassBound.loss M := by
  obtain ⟨C,hC,hb⟩ := exists_fourier_bound N
  obtain ⟨D,hD,hd⟩ := AdmissibleShortPhysicalMassBound.exists_bound
  refine ⟨D*C,by positivity,?_⟩
  intro q _ χ T Δ R M K S hQ hΔ hDT hS hK
  have hT : 0<T := by nlinarith only [hΔ,hDT]
  have hh := hd q T M K S (fun v e z=>positive χ T Δ ((v.1+1:ℕ):ℝ) R v.2 z.2.2
    (octant e (HActualMellin.frequency z))) (C*T/(1+Δ/2)^N) hQ (by positivity) hS hK (by
      intro v hv e z hz hm
      let : NeZero z.2.2.val := ⟨z.2.2.ne_zero⟩
      exact (norm_term_le χ T Δ ((v.1+1:ℕ):ℝ) R v.2 (octant e (HActualMellin.frequency z))).trans
        (hb χ T Δ ((v.1+1:ℕ):ℝ) ((q*z.2.2.val:ℕ):ℝ) R v.2 _ hΔ hDT (by positivity)))
  exact hh.trans_eq (by ring)

end DirichletWeylBound.AdmissibleShortSinhOuterPhysical
