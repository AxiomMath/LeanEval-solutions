module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AdmissibleShortSinhNearSmoothFamily

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.AdmissibleShortSinhNearSmoothConsumer
open Complex Real PhysicalProfileDyadic HOctantPoisson AdmissibleShortSinhBroadPhysical
open AdmissibleShortBroadPhysicalMassBound AdmissibleShortSinhNearSmoothFamily

/-- The exact original choice R=Q^eta, with its full transition interval, reduces the actual
broad middle MINUS family to its low-frequency near part plus unchanged retained/remainder.
The fixed nonlinear threshold factor is explicit and no extra radius inequality is assumed. -/
theorem exists_bound (γ η a B : ℝ) (hγ : 0<γ) (hη : 0<η) (hηa : η≤a)
    (hwidth : (1+γ⁻¹)*η≤1) (M : ℕ) : ∃ C : ℝ, 0<C ∧
    ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ.IsPrimitive →
    ∀ (T Δ : ℝ) (K : ℕ), 64*Real.pi*(q:ℝ)^γ≤T → 1≤Δ → Δ≤T →
      (∀i,4*(2*((AdmissibleShortHFullFamily.cutoffs q T M i:ℝ)+1))≤(2:ℝ)^K) →
      ‖(∑v∈AdmissibleShortDyadicWindow.good ((q:ℝ)*T),∑e : Signs,
          ∑k∈AdmissibleShortMinusResonance.middle q T K v,
            AdmissibleShortBroadPhysicalSpectrum.series χ true T Δ M v e k)-
        (family q T M (AdmissibleShortMinusResonance.middle q T K)
          (low χ T Δ (((q:ℝ)*T)^η) ((8*Real.cosh (128*Real.pi))*((q:ℝ)*T)^a))+
          familyPiece χ T Δ (((q:ℝ)*T)^η) M (AdmissibleShortMinusResonance.middle q T K) 1+
          familyPiece χ T Δ (((q:ℝ)*T)^η) M (AdmissibleShortMinusResonance.middle q T K) 2)‖≤C*((q:ℝ)*T)^(-B) := by
  obtain ⟨C,hC,hb⟩ := AdmissibleShortSinhNearSmoothFamily.exists_power_bound a B (hη.trans_le hηa) M
  refine ⟨C,hC,?_⟩
  intro q iq χ hχ T Δ K hT hΔ hDT hK
  have hq : (1:ℝ)≤q := by exact_mod_cast NeZero.one_le
  have hq0 : (0:ℝ)<q := by linarith
  have hconst : 1≤64*Real.pi := by nlinarith [Real.pi_gt_three]
  obtain ⟨hT64,hqT⟩ := SmallXPowerAbsorption.threshold hq hγ.le hconst hT
  have hT1 : 1≤T := hconst.trans hT64
  have hQ : 2≤(q:ℝ)*T := by nlinarith [Real.pi_gt_three]
  have hQ0 : 0<(q:ℝ)*T := by linarith
  have hR : 0<((q:ℝ)*T)^η := Real.rpow_pos_of_pos hQ0 _
  have hRT := SinhNearOriginalRadius.radius_le_height hq0 hT1 hγ hη.le hwidth hqT
  have hRL : ((q:ℝ)*T)^η≤((q:ℝ)*T)^a :=
    Real.rpow_le_rpow_of_exponent_le (by linarith) hηa
  rw [family_decomposition χ hχ hΔ hDT (((q:ℝ)*T)^η) M,
    family_eq χ T Δ (((q:ℝ)*T)^η) ((8*Real.cosh (128*Real.pi))*((q:ℝ)*T)^a) M]
  have he : ∀a b c d : ℂ,(a+b)+c+d-(a+c+d)=b := by intros;ring
  rw [he]
  exact hb q χ T Δ (((q:ℝ)*T)^η) K hQ hΔ hDT hR hRT hRL hK
end DirichletWeylBound.AdmissibleShortSinhNearSmoothConsumer
