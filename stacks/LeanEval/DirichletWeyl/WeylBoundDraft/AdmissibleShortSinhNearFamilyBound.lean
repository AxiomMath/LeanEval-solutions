module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AdmissibleShortSinhNearFamilyRemainder
public import LeanEval.DirichletWeyl.WeylBoundDraft.AdmissibleShortSinhNearOriginalPrincipal

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.AdmissibleShortSinhNearFamilyBound
open Complex Real Set MeasureTheory ProductMellin HOctantPoisson PhysicalProfileDyadic
open AdmissibleShortSinhNearFamilySplit

/-- The complete literal original nearzero broad MINUS family, at the unchanged
R=(qT)^eta. The exact principal family and actual nonprincipal/high complement estimates
are combined with one constant uniform in conductor, character, eta and physical depth. -/
theorem exists_bound {A : ℝ} (hA : 2≤A) (hprime : PrimeFieldCharacterSumBound A)
    (γ E : ℝ) (hγ : 0<γ) (hE : 0<E) (M : ℕ) :
    ∃a₀ : ℝ,0<a₀ ∧ ∀a : ℝ,0<a → a≤a₀ → ∃C : ℝ,0<C ∧
      ∀η : ℝ,0<η → η≤a → (1+γ⁻¹)*η≤1 →
      ∀ {q : ℕ} [NeZero q],q.IsCubeFree' → ∀χ : DirichletCharacter ℂ q,χ.IsPrimitive →
      ∀ (T Δ : ℝ) (K : ℕ),64*Real.pi*(q:ℝ)^γ≤T → 1≤Δ → Δ^2≤T →
      (∀i,4*(2*((AdmissibleShortHFullFamily.cutoffs q T M i:ℝ)+1))≤(2:ℝ)^K) →
      ‖AdmissibleShortSinhBroadPhysical.familyPiece χ T Δ (((q:ℝ)*T)^η) M
        (AdmissibleShortMinusResonance.middle q T K) 0‖≤C*Δ*T*((q:ℝ)*T)^E := by
  obtain ⟨a₁,ha₁,hr⟩ := AdmissibleShortSinhNearFamilyRemainder.exists_bound hA hprime E γ hE hγ M
  obtain ⟨a₂,ε,D,ha₂,hε,hε1,hεhalf,hD,hp⟩ := AdmissibleShortSinhNearOriginalPrincipal.exists_bound E γ hE hγ M
  refine ⟨min a₁ a₂,lt_min ha₁ ha₂,?_⟩
  intro a ha haa
  have haa₁ : a≤a₁ := haa.trans (min_le_left _ _)
  have haa₂ : a≤a₂ := haa.trans (min_le_right _ _)
  obtain ⟨C,hC,hrem⟩ := hr a ha haa₁
  refine ⟨C+D,add_pos hC hD,?_⟩
  intro η hη hηa hwidth q _ hq χ hχ T Δ K hT hΔ hDT hK
  have hΔT : Δ≤T := by nlinarith
  have hT0 : 0≤T := by nlinarith
  have hn := hrem η hη hηa hwidth hq χ hχ T Δ K hT hΔ hΔT hK (fun _=>1+ε) (fun _=>by linarith)
  have hc := hp hq χ hχ T Δ η a K hT hΔ hDT hη hηa haa₂ hwidth
  let F := AdmissibleShortSinhBroadPhysical.familyPiece χ T Δ (((q:ℝ)*T)^η) M
    (AdmissibleShortMinusResonance.middle q T K) 0
  let P := principalFamily χ T Δ (((q:ℝ)*T)^η)
    ((8*Real.cosh (128*Real.pi))*((q:ℝ)*T)^a) M K (fun _=>1+ε)
  have hs : ‖F‖≤‖F-P‖+‖P‖ := by
    calc
      _ = ‖(F-P)+P‖ := by rw [sub_add_cancel]
      _ ≤ _ := norm_add_le _ _
  apply (hs.trans (add_le_add hn hc)).trans
  have hh : D*T*((q:ℝ)*T)^E≤D*Δ*T*((q:ℝ)*T)^E := by
    calc
      _ = D*1*T*((q:ℝ)*T)^E := by ring
      _ ≤ _ := by gcongr
  linarith
end DirichletWeylBound.AdmissibleShortSinhNearFamilyBound
