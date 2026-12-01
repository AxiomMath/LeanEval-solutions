module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AdmissibleShortSinhContourError
public import LeanEval.DirichletWeyl.WeylBoundDraft.AdmissibleShortSinhTailError
public import LeanEval.DirichletWeyl.WeylBoundDraft.SinhPrincipalSupportSaving

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.SinhPrincipalOriginalSaving
open Complex Real Set ProductMellin HOctantPoisson
open AdmissibleShortHGaussianNormalized AdmissibleShortSinhPrincipalTerms

/-- Literal original contour and omitted-y principal errors have arbitrary conductor
saving at the unchanged R=Q^eta. The genuine lower radius threshold remains explicit. -/
theorem exists_bound (Kcut : ℝ)(hKcut : 1≤Kcut)(c ε : ℝ)(hc : 0<c)(hc2 : c<1/2)
    (hε : 0<ε)(hε1 : ε≤1) : ∃K W R₀ : ℝ,1≤K ∧ 1≤W ∧ 4≤R₀ ∧
    ∀η E : ℝ,0<η → ∀N : ℕ,∃C : ℝ,0<C ∧ ∀(q : ℕ)[NeZero q],q.IsCubeFree' →
    ∀χ : DirichletCharacter ℂ q,χ.IsPrimitive → ∀T Δ σ b r : ℝ,∀M : ℕ,
    ∀v : DyadicTailSummation.Index,∀e : Signs,∀k : PhysicalProfileDyadic.Index 4,
    64*Real.pi≤T → σ^2=1 → 1≤Δ → Δ^2≤T → |b|=T → 0<r → r≤1/2 → R₀≤((q:ℝ)*T)^η →
    v∈AdmissibleShortDyadicWindow.good ((q:ℝ)*T) →
    T/(64*Real.pi)≤center q v.2 (PhysicalProfileDyadic.scales k) → center q v.2 (PhysicalProfileDyadic.scales k)≤16*T →
    ‖AdmissibleShortSinhHProfile.amplitude χ T Δ v (PhysicalProfileDyadic.scales k)*
      contour χ T Δ (((q:ℝ)*T)^η) r Kcut M v e k σ b c (T*r/(2*K)) (W*(T*r))‖+
    ‖AdmissibleShortSinhHProfile.amplitude χ T Δ v (PhysicalProfileDyadic.scales k)*
      tail χ T Δ (((q:ℝ)*T)^η) r Kcut M v e k σ b c (W*(T*r))‖≤
      C*‖AdmissibleShortHFullFamily.coefficient q v‖*Δ*T*r/(1+Δ*r/2)^N*((q:ℝ)*T)^(-E) := by
  obtain ⟨K,G₁,R₁,hK,hG₁,hR₁,hcont⟩ := AdmissibleShortSinhContourError.exists_bound Kcut hKcut c ε hc hc2 hε hε1
  obtain ⟨W,G₂,R₂,hW,hG₂,hR₂,htail⟩ := AdmissibleShortSinhTailError.exists_bound Kcut hKcut c ε hc hc2 hε hε1
  let G := max G₁ G₂
  have hG : 0<G := lt_of_lt_of_le hG₁ (le_max_left _ _)
  refine ⟨K,W,max R₁ R₂,hK,hW,hR₁.trans (le_max_left _ _),?_⟩
  intro η E hη N
  obtain ⟨A,S,hS,hs⟩ := SinhPrincipalSupportSaving.exists_order η E G hη hG
  obtain ⟨C₁,hC₁,hcont⟩ := hcont W (zero_le_one.trans hW) N A
  obtain ⟨C₂,hC₂,htail⟩ := htail N A
  refine ⟨(C₁+C₂)*S,by positivity,?_⟩
  intro q _ hq χ hχ T Δ σ b r M v e k hT hσ hΔ hDT hbt hr hr1 hR hv hXlo hXhi
  have hT0 : 0<T := lt_of_lt_of_le (by positivity) hT
  have hq1 : (1:ℝ)≤q := by exact_mod_cast NeZero.one_le
  have hQ : 1≤(q:ℝ)*T := by nlinarith [Real.pi_gt_three]
  have hTr : 0<T*r := mul_pos hT0 hr
  have hc0 := hcont q hq χ hχ T Δ σ b r (((q:ℝ)*T)^η) M v e k hT hσ hΔ hDT hbt hr hr1
    ((le_max_left _ _).trans hR) hv hXlo hXhi
  have ht0 := htail q hq χ hχ T Δ σ b r (((q:ℝ)*T)^η) W M v e k hT hσ hΔ hDT hbt hr hr1
    ((le_max_right _ _).trans hR) le_rfl hv hXlo hXhi
  let P := ‖AdmissibleShortHFullFamily.coefficient q v‖*Δ*T*r/(1+Δ*r/2)^N
  have hP : 0≤P := by dsimp [P];positivity
  have finish (D C : ℝ)(hDG : D≤G)(hC : 0<C)(z : ℂ)
      (hb : ‖AdmissibleShortSinhHProfile.amplitude χ T Δ v (PhysicalProfileDyadic.scales k)*z‖≤C*P*((q:ℝ)*T)^20/(T*r)^A)
      (hz : ((q:ℝ)*T)^η≤D*(T*r) ∨ z=0) :
      ‖AdmissibleShortSinhHProfile.amplitude χ T Δ v (PhysicalProfileDyadic.scales k)*z‖≤C*S*P*((q:ℝ)*T)^(-E) := by
    rcases hz with hz|hz
    · have hg := hs ((q:ℝ)*T) (T*r) hQ hTr (hz.trans (mul_le_mul_of_nonneg_right hDG hTr.le))
      apply hb.trans
      calc
        _ = C*P*(((q:ℝ)*T)^20/(T*r)^A) := by ring
        _ ≤ C*P*(S*((q:ℝ)*T)^(-E)) := mul_le_mul_of_nonneg_left hg (by positivity)
        _ = _ := by ring
    · rw [hz,mul_zero,norm_zero]
      positivity
  have hcb : ‖AdmissibleShortSinhHProfile.amplitude χ T Δ v (PhysicalProfileDyadic.scales k)*
      contour χ T Δ (((q:ℝ)*T)^η) r Kcut M v e k σ b c (T*r/(2*K)) (W*(T*r))‖≤C₁*P*((q:ℝ)*T)^20/(T*r)^A := by
    convert hc0.1 using 1 <;> dsimp only [P] <;> ring
  have htb : ‖AdmissibleShortSinhHProfile.amplitude χ T Δ v (PhysicalProfileDyadic.scales k)*
      tail χ T Δ (((q:ℝ)*T)^η) r Kcut M v e k σ b c (W*(T*r))‖≤C₂*P*((q:ℝ)*T)^20/(T*r)^A := by
    convert ht0.1 using 1 <;> dsimp only [P] <;> ring
  exact (add_le_add (finish G₁ C₁ (le_max_left _ _) hC₁ _ hcb hc0.2)
    (finish G₂ C₂ (le_max_right _ _) hC₂ _ htb ht0.2)).trans_eq (by dsimp only [P];ring)

end DirichletWeylBound.SinhPrincipalOriginalSaving
