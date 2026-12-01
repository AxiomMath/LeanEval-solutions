module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AdmissibleShortSinhComplementFamily
public import LeanEval.DirichletWeyl.WeylBoundDraft.AdmissibleShortSinhBroadPhysical

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.AdmissibleShortSinhBroadComplement
open Complex Real MeasureTheory Set ProductMellin PhysicalProfileDyadic HOctantPoisson
open AdmissibleShortSinhBroadPhysical AdmissibleShortBroadPhysicalMassBound
open AdmissibleShortSinhPhysical (positivePiece)
open NormalizedMinusEstimate

/-- Genuine selected original H remainder with all original arithmetic and finite cutoff costs. -/
theorem exists_family_bound (N M : ℕ) : ∃C : ℝ,0<C ∧
    ∀(q : ℕ)[NeZero q](χ : DirichletCharacter ℂ q)(T Δ R : ℝ)(K : ℕ),
      2≤T → 1≤Δ → Δ≤T → 1≤R →
      (∀i,4*(2*((AdmissibleShortHFullFamily.cutoffs q T M i:ℝ)+1))≤(2:ℝ)^K) →
      ‖familyPiece χ T Δ R M (AdmissibleShortMinusResonance.middle q T K) 2‖≤
        C*Δ*((q:ℝ)*T)^loss M*R^(-(N:ℝ)) := by
  obtain ⟨C,hC,hc⟩ := AdmissibleShortSinhComplementFamily.exists_term_bound N
  obtain ⟨D,hD,hd⟩ := AdmissibleShortBroadPhysicalMassBound.exists_bound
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
  have hx := (AdmissibleShortSinhBroadPhysical.middle_argument T M K v z hm).1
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
      (∀i,4*(2*((AdmissibleShortHFullFamily.cutoffs q T M i:ℝ)+1))≤(2:ℝ)^K) →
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

end DirichletWeylBound.AdmissibleShortSinhBroadComplement
