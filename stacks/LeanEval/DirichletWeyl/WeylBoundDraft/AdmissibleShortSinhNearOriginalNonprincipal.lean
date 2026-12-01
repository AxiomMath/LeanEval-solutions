module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AdmissibleShortSinhNearNonprincipalPower
public import LeanEval.DirichletWeyl.WeylBoundDraft.AdmissibleShortSinhNearSmoothConsumer

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.AdmissibleShortSinhNearOriginalNonprincipal
open Complex Real Set MeasureTheory ProductMellin HOctantPoisson
open AdmissibleShortSinhNearNonprincipal

/-- Genuine original R=Q^eta nearzero nonprincipal family, with the same smooth
frequency threshold as the arbitrary-saving high complement. The width cap is explicit. -/
theorem exists_bound {A : ℝ} (hA : 2≤A) (hprime : PrimeFieldCharacterSumBound A)
    (δ γ : ℝ) (hδ : 0<δ) (hγ : 0<γ) (M : ℕ) :
    ∃a₀ ε C : ℝ,0<a₀ ∧ 0<ε ∧ ε≤1 ∧ 0<C ∧
    ∀ {q : ℕ} [NeZero q],q.IsCubeFree' → ∀χ : DirichletCharacter ℂ q,χ.IsPrimitive →
      ∀ (T Δ η a : ℝ) (K : ℕ),
      64*Real.pi*(q:ℝ)^γ≤T → 1≤Δ → Δ≤T → 0<η → η≤a → a≤a₀ → (1+γ⁻¹)*η≤1 →
      ‖family χ T Δ (((q:ℝ)*T)^η) ((8*Real.cosh (128*Real.pi))*((q:ℝ)*T)^a) ε M K‖≤
        C*Δ*T*((q:ℝ)*T)^δ := by
  obtain ⟨a₀,ε,C,ha₀,hε,hε1,hC,hb⟩ := AdmissibleShortSinhNearNonprincipalPower.exists_bound
    hA hprime δ hδ M (D:=8*Real.cosh (128*Real.pi)) (by positivity)
  refine ⟨a₀,ε,C,ha₀,hε,hε1,hC,?_⟩
  intro q _ hq χ hχ T Δ η a K hT hΔ hDT hη hηa haa hwidth
  have hq1 : (1:ℝ)≤q := by exact_mod_cast NeZero.one_le
  have hq0 : (0:ℝ)<q := by linarith
  have hconst : 1≤64*Real.pi := by nlinarith [Real.pi_gt_three]
  obtain ⟨hT64,hqT⟩ := SmallXPowerAbsorption.threshold hq1 hγ.le hconst hT
  have hT1 : 1≤T := hconst.trans hT64
  have hQ : 1≤(q:ℝ)*T := by nlinarith
  have hQ0 : 0<(q:ℝ)*T := lt_of_lt_of_le zero_lt_one hQ
  have hR : 0<((q:ℝ)*T)^η := Real.rpow_pos_of_pos hQ0 _
  have hRT := SinhNearOriginalRadius.radius_le_height hq0 hT1 hγ hη.le hwidth hqT
  exact hb hq χ hχ T Δ (((q:ℝ)*T)^η) a K hT64 hΔ hDT hR hRT (hη.trans_le hηa) haa
    (Real.rpow_le_rpow_of_exponent_le hQ hηa)
end DirichletWeylBound.AdmissibleShortSinhNearOriginalNonprincipal
