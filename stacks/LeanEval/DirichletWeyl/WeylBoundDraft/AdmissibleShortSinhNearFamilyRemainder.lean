module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AdmissibleShortSinhNearFamilySplit

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.AdmissibleShortSinhNearFamilyRemainder
open Complex Real Set MeasureTheory ProductMellin HOctantPoisson PhysicalProfileDyadic
open AdmissibleShortSinhNearFamilySplit

/-- The entire original nearzero broad family, including the smooth high complement,
is bounded after subtracting its literal low principal family. All radius and width
quantifiers are explicit and the unchanged original R=Q^eta is used. -/
theorem exists_bound {A : ℝ} (hA : 2≤A) (hprime : PrimeFieldCharacterSumBound A)
    (δ γ : ℝ) (hδ : 0<δ) (hγ : 0<γ) (M : ℕ) :
    ∃a₀ : ℝ,0<a₀ ∧ ∀a : ℝ,0<a → a≤a₀ → ∃C : ℝ,0<C ∧
      ∀η : ℝ,0<η → η≤a → (1+γ⁻¹)*η≤1 →
      ∀ {q : ℕ} [NeZero q],q.IsCubeFree' → ∀χ : DirichletCharacter ℂ q,χ.IsPrimitive →
      ∀ (T Δ : ℝ) (K : ℕ),64*Real.pi*(q:ℝ)^γ≤T → 1≤Δ → Δ≤T →
      (∀i,4*(2*((AdmissibleShortHFullFamily.cutoffs q T M i:ℝ)+1))≤(2:ℝ)^K) →
      ∀ρ : Fin 4→ℝ,(∀i,1<ρ i) →
      ‖AdmissibleShortSinhBroadPhysical.familyPiece χ T Δ (((q:ℝ)*T)^η) M
          (AdmissibleShortMinusResonance.middle q T K) 0-
        principalFamily χ T Δ (((q:ℝ)*T)^η) ((8*Real.cosh (128*Real.pi))*((q:ℝ)*T)^a) M K ρ‖≤
        C*Δ*T*((q:ℝ)*T)^δ := by
  obtain ⟨a₀,ε,C,ha₀,hε,hε1,hC,hb⟩ := AdmissibleShortSinhNearOriginalNonprincipal.exists_bound
    hA hprime δ γ hδ hγ M
  refine ⟨a₀,ha₀,?_⟩
  intro a ha haa
  obtain ⟨D,hD,hd⟩ := AdmissibleShortSinhNearSmoothFamily.exists_power_bound a 0 ha M
  refine ⟨C+D,by positivity,?_⟩
  intro η hη hηa hwidth q _ hq χ hχ T Δ K hT hΔ hDT hK ρ hρ
  let Q : ℝ := (q:ℝ)*T
  let R : ℝ := Q^η
  let L : ℝ := (8*Real.cosh (128*Real.pi))*Q^a
  have hq1 : (1:ℝ)≤q := by exact_mod_cast NeZero.one_le
  have hq0 : (0:ℝ)<q := by linarith
  have hconst : 1≤64*Real.pi := by nlinarith [Real.pi_gt_three]
  obtain ⟨hT64,hqT⟩ := SmallXPowerAbsorption.threshold hq1 hγ.le hconst hT
  have hT1 : 1≤T := hconst.trans hT64
  have hQ : 2≤Q := by dsimp [Q];nlinarith [Real.pi_gt_three]
  have hQ1 : 1≤Q := by linarith
  have hQ0 : 0<Q := by linarith
  have hR : 0<R := Real.rpow_pos_of_pos hQ0 _
  have hRT : R≤T := SinhNearOriginalRadius.radius_le_height hq0 hT1 hγ hη.le hwidth hqT
  have hRa : R≤Q^a := Real.rpow_le_rpow_of_exponent_le hQ1 hηa
  have hn := hb hq χ hχ T Δ η a K hT hΔ hDT hη hηa haa hwidth
  have hh := hd q χ T Δ R K hQ hΔ hDT hR hRT hRa hK
  simp only [neg_zero,Real.rpow_zero,mul_one] at hh
  have hscale : 1≤Δ*T*Q^δ := one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hΔ hT1) (Real.one_le_rpow hQ1 hδ.le)
  rw [AdmissibleShortSinhNearSmoothFamily.family_eq χ T Δ R L M,
    family_eq hq χ hχ hΔ hDT hR L ε hε M K ρ hρ]
  have he : ∀p n h : ℂ,p+n+h-p=n+h := by intros;ring
  rw [he]
  apply ((norm_add_le _ _).trans (add_le_add hn hh)).trans
  nlinarith [mul_le_mul_of_nonneg_left hscale hD.le]
end DirichletWeylBound.AdmissibleShortSinhNearFamilyRemainder
