module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AdmissibleShortSinhComplement
public import LeanEval.DirichletWeyl.WeylBoundDraft.AdmissibleShortSinhPhysical
public import LeanEval.DirichletWeyl.WeylBoundDraft.AdmissibleShortMinusResonance

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.AdmissibleShortSinhComplementFamily
open Complex Real MeasureTheory Set CoupledPoissonWeight DyadicPoisson DyadicRescale
open TriplePhaseFourier NormalizedMinusEstimate AdmissibleShortSinhPhysical
open ProductMellin PhysicalProfileDyadic HOctantPoisson AdmissibleShortPhysicalMassBound
open AdmissibleShortPhysicalBranches

/-- Original MINUS Fourier remainder, with the actual spatial volume Jacobian. -/
theorem exists_fourier_bound (N : ℕ) : ∃C : ℝ,0<C ∧
    ∀(q : ℕ)[NeZero q](χ : DirichletCharacter ℂ q)(T Δ d c R : ℝ)(n : DyadicSeries.Scale)(m : Fin 3→ℝ),
      1≤Δ → Δ≤T → 0<d → 0<c → 1≤R →
      ‖fourierPiece χ T Δ d c R n m 2‖≤
        C*Δ*T/argumentScale n c*R^(-(N:ℝ))*Real.sqrt (volumeScale n) := by
  obtain ⟨C,hC,hb⟩ := AdmissibleShortSinhComplement.exists_unit_bound N
  refine ⟨C,hC,?_⟩
  intro q iq χ T Δ d c R n m hΔ hDT hd hc hR
  have hq : (0:ℝ)<q := by exact_mod_cast NeZero.pos q
  have hY₁ : 0<firstScale q n := div_pos (scales_pos n 0) hq
  have hY₂ : 0<secondScale q d n := by
    unfold secondScale
    exact div_pos (mul_pos (mul_pos (sq_pos_of_pos hd) (scales_pos n 1)) (scales_pos n 2)) (sq_pos_of_pos hq)
  have hX : 0<argumentScale n c := div_pos (Real.sqrt_pos.mpr (volumeScale_pos n)) hc
  change ‖(Real.sqrt (volumeScale n):ℂ)*AdmissibleShortSinhPartition.unitRemainder χ T Δ _ _ _ R _‖≤_
  rw [norm_mul,Complex.norm_of_nonneg (Real.sqrt_nonneg _)]
  exact (mul_le_mul_of_nonneg_left (hb χ T Δ _ _ _ R _ hΔ hDT hY₁ hY₂ hX hR)
    (Real.sqrt_nonneg _)).trans_eq (by ring)

/-- The complete character sum and the original 1/c factor preserve this true remainder bound. -/
theorem exists_term_bound (N : ℕ) : ∃C : ℝ,0<C ∧
    ∀(q r : ℕ)[NeZero q][NeZero r](χ : DirichletCharacter ℂ q)(T Δ d R : ℝ)
      (n : DyadicSeries.Scale)(m : Frequency),
      1≤Δ → Δ≤T → 0<d → 1≤R →
      ‖termPiece (r:=r) χ T Δ d R n m 2‖≤
        C*Δ*T/argumentScale n ((q*r:ℕ):ℝ)*R^(-(N:ℝ))*Real.sqrt (volumeScale n) := by
  obtain ⟨C,hC,hb⟩ := exists_fourier_bound N
  refine ⟨C,hC,?_⟩
  intro q r iq ir χ T Δ d R n m hΔ hDT hd hR
  have hc : (0:ℝ)<(q*r:ℕ) := by exact_mod_cast NeZero.pos (q*r)
  exact (norm_termPiece_le χ T Δ d R n m 2).trans (hb q χ T Δ d _ R n _ hΔ hDT hd hc hR)

/-- Actual integer samples in the selected resonance family satisfy the true scale lower bound. -/
lemma middle_argument {q : ℕ}[NeZero q](T : ℝ)(K : ℕ)(v : DyadicTailSummation.Index)(z : GlobalHSeries.Index)
    (hm : AdmissibleShortPhysicalMass.mass (AdmissibleShortMinusResonance.middle q T K v) z≠0) :
    T/(64*Real.pi)≤argumentScale v.2 ((q*z.2.2.val:ℕ):ℝ) := by
  obtain ⟨k,hk,hweight⟩ := Finset.exists_ne_zero_of_sum_ne_zero hm
  have hx : HSeriesMellin.point z∈Function.support (packet (fun _=>1) k) := by
    simpa only [Function.mem_support,packet,mul_one,ne_eq,Complex.ofReal_eq_zero] using hweight
  have hbound := (support_physicalX (q:=q) v hx).1
  have hcenter : T/(32*Real.pi)≤physicalX q v k := le_of_not_gt (Finset.mem_filter.mp hk).2.2
  rw [AdmissibleShortSmallXSum.argument_eq]
  have he : T/(32*Real.pi)/2=T/(64*Real.pi) := by ring
  linarith

/-- Genuine selected original H remainder with all original arithmetic and finite cutoff costs. -/
theorem exists_family_bound (N M : ℕ) : ∃C : ℝ,0<C ∧
    ∀(q : ℕ)[NeZero q](χ : DirichletCharacter ℂ q)(T Δ R : ℝ)(K : ℕ),
      2≤T → 1≤Δ → Δ≤T → 1≤R →
      (∀i,4*((AdmissibleShortHFullFamily.cutoffs q T M i:ℝ)+1)≤(2:ℝ)^K) →
      ‖familyPiece χ T Δ R M (AdmissibleShortMinusResonance.middle q T K) 2‖≤
        C*Δ*((q:ℝ)*T)^loss M*R^(-(N:ℝ)) := by
  obtain ⟨C,hC,hc⟩ := exists_term_bound N
  obtain ⟨D,hD,hd⟩ := AdmissibleShortPhysicalMassBound.exists_bound
  refine ⟨D*C*(64*Real.pi),by positivity,?_⟩
  intro q iq χ T Δ R K hT hΔ hDT hR hK
  have hq : (1:ℝ)≤q := by exact_mod_cast (NeZero.one_le : 1≤q)
  have hQ : 2≤(q:ℝ)*T := by nlinarith
  change ‖family q T M (AdmissibleShortMinusResonance.middle q T K) _‖≤_
  have h := hd q T M K (AdmissibleShortMinusResonance.middle q T K)
    (fun v e z=>positivePiece χ T Δ ((v.1+1:ℕ):ℝ) R v.2 z.2.2 (octant e (HActualMellin.frequency z)) 2)
    (C*(64*Real.pi)*Δ*R^(-(N:ℝ))) hQ (by positivity) (fun v=>Finset.filter_subset ..) hK ?_
  · exact h.trans_eq (by ring)
  intro v hv e z hz hm
  let : NeZero z.2.2.val := ⟨z.2.2.ne_zero⟩
  have hx := middle_argument T K v z hm
  have hb := hc q z.2.2.val χ T Δ ((v.1+1:ℕ):ℝ) R v.2
    (octant e (HActualMellin.frequency z)) hΔ hDT (by positivity) hR
  have hX : 0<argumentScale v.2 ((q*z.2.2.val:ℕ):ℝ) :=
    (div_pos (by linarith : 0<T) (by positivity : 0<64*Real.pi)).trans_le hx
  have hp : Δ*T/argumentScale v.2 ((q*z.2.2.val:ℕ):ℝ)≤(64*Real.pi)*Δ := by
    apply (div_le_iff₀ hX).mpr
    have hx' := (div_le_iff₀ (by positivity : 0<64*Real.pi)).mp hx
    nlinarith
  apply hb.trans
  calc
    _ = C*(Δ*T/argumentScale v.2 ((q*z.2.2.val:ℕ):ℝ))*R^(-(N:ℝ))*Real.sqrt (volumeScale v.2) := by ring
    _ ≤ C*((64*Real.pi)*Δ)*R^(-(N:ℝ))*Real.sqrt (volumeScale v.2) := by gcongr
    _ = _ := by ring

/-- Choosing R=Q^η gives any conductor saving for the original resonance-family complement. -/
theorem exists_rapid_bound (η A : ℝ)(hη : 0<η)(M : ℕ) : ∃C : ℝ,0<C ∧
    ∀(q : ℕ)[NeZero q](χ : DirichletCharacter ℂ q)(T Δ : ℝ)(K : ℕ),
      2≤T → 1≤Δ → Δ≤T →
      (∀i,4*((AdmissibleShortHFullFamily.cutoffs q T M i:ℝ)+1)≤(2:ℝ)^K) →
      ‖familyPiece χ T Δ (((q:ℝ)*T)^η) M (AdmissibleShortMinusResonance.middle q T K) 2‖≤
        C*((q:ℝ)*T)^(-A) := by
  obtain ⟨N,hN⟩ := exists_nat_ge ((loss M+1+A)/η)
  obtain ⟨C,hC,hc⟩ := exists_family_bound N M
  refine ⟨C,hC,?_⟩
  intro q iq χ T Δ K hT hΔ hDT hK
  have hq : (1:ℝ)≤q := by exact_mod_cast (NeZero.one_le : 1≤q)
  have hQ : 1≤(q:ℝ)*T := by nlinarith
  have hQ0 : 0<(q:ℝ)*T := by linarith
  have hR : 1≤((q:ℝ)*T)^η := Real.one_le_rpow hQ hη.le
  have hN' : 1+loss M+η*(-(N:ℝ))≤-A := by
    have h := (div_le_iff₀ hη).mp hN
    nlinarith
  have hDQ : Δ≤(q:ℝ)*T := by nlinarith
  apply (hc q χ T Δ _ K hT hΔ hDT hR hK).trans
  calc
    _ ≤ C*((q:ℝ)*T)*((q:ℝ)*T)^loss M*(((q:ℝ)*T)^η)^(-(N:ℝ)) := by gcongr
    _ = C*((q:ℝ)*T)^(1+loss M+η*(-(N:ℝ))) := by
      rw [Real.rpow_add hQ0,Real.rpow_add hQ0,Real.rpow_one,Real.rpow_mul hQ0.le]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hQ hN') hC.le

end DirichletWeylBound.AdmissibleShortSinhComplementFamily
