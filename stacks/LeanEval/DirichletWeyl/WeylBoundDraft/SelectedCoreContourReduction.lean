module

public import LeanEval.DirichletWeyl.WeylBoundDraft.SelectedPrincipalDecomposition
public import LeanEval.DirichletWeyl.WeylBoundDraft.SelectedLeftPrincipalWidth
public import LeanEval.DirichletWeyl.WeylBoundDraft.SelectedCoreWidth

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.SelectedCoreContourReduction
open Real PhysicalProfileDyadic

/-- The actual selected principal sum minus its literal finite-contour remainder has
Weyl-scale mass. A single finite-y cutoff works for every positive large-U threshold;
no hypothesis on the size of the contour remainder is used. -/
theorem exists_principal_bound (ε : ℝ) (hε : 0<ε) :
    ∃B : ℝ,1≤B ∧ ∀θ : ℝ,0<θ → ∃C : ℝ,0<C ∧
    ∀(q : ℕ) [NeZero q],q.IsCubeFree' → ∀χ : DirichletCharacter ℂ q,χ.IsPrimitive →
    ∀(T Δ : ℝ)(M K : ℕ),64*Real.pi≤T → 1≤Δ → Δ^2≤T → Δ≤T^(ε/18) →
    ∀R : DyadicTailSummation.Index → Index 4 → ℝ,(∀v k,0≤R v k) →
    ‖SelectedCoreFamily.principal χ T Δ θ M K (PrincipalContourChoice.left (ε/2))-
      SelectedPrincipalDecomposition.contour χ T Δ θ M K (PrincipalContourChoice.left (ε/2)) R B‖≤
      C*Δ*T*((q:ℝ)*T)^ε := by
  let d := SelectedCarrierCoreParameters.inner AdmissibleShortRetainedHGeometry.upper
  let D := SelectedCarrierCoreParameters.outer AdmissibleShortRetainedHGeometry.lower
  let c := PrincipalContourChoice.left (ε/2)
  obtain ⟨hd,_,_,_,_,hdD⟩ := SelectedCarrierCoreParameters.geometry
    AdmissibleShortRetainedHGeometry.lower_pos AdmissibleShortRetainedHGeometry.upper_pos
  obtain ⟨hc,hc2⟩ := PrincipalContourChoice.left_bounds (by positivity : 0<ε/2)
  obtain ⟨B,hB,htail⟩ := SelectedPrincipalTailFamily.exists_bound hd hdD c hc (by linarith)
  obtain ⟨L,hL,hleft⟩ := SelectedLeftPrincipalWidth.exists_bound ε B hε hB
  refine ⟨B,hB,?_⟩
  intro θ hθ
  obtain ⟨E,hE,he⟩ := htail θ 0 hθ
  refine ⟨L+E,by positivity,?_⟩
  intro q iq hq χ hχ T Δ M K hT hΔ hDT hw R hR
  have hq1 : (1:ℝ)≤q := by exact_mod_cast NeZero.one_le
  have hT1 : 1≤T := by nlinarith [Real.pi_gt_three]
  have hQ1 : 1≤(q:ℝ)*T := one_le_mul_of_one_le_of_one_le hq1 hT1
  have hscale : 1≤Δ*T*((q:ℝ)*T)^ε := one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le hΔ hT1) (Real.one_le_rpow hQ1 hε.le)
  have hl := hleft q hq χ hχ T Δ θ M K hT hΔ hDT hw hθ.le
  have hl' : ‖SelectedLeftPrincipalFamily.value χ T Δ θ M K c B‖≤L*Δ*T*((q:ℝ)*T)^ε :=
    hl.trans (div_le_self (by positivity) hq1)
  have ht := he q hq χ hχ T Δ M K hT hΔ hDT
  simp only [neg_zero,Real.rpow_zero,mul_one] at ht
  have ht' : ‖SelectedPrincipalTailFamily.value χ T Δ θ M K d D c B‖≤E*Δ*T*((q:ℝ)*T)^ε := by
    calc
      _ ≤ E := ht
      _ = E*1 := by ring
      _ ≤ E*(Δ*T*((q:ℝ)*T)^ε) := mul_le_mul_of_nonneg_left hscale hE.le
      _ = _ := by ring
  have hid := SelectedPrincipalDecomposition.value_eq hq χ hχ T Δ θ c R B M K
    hT hΔ hDT hθ.le hc hc2 hR (by linarith)
  change ‖SelectedCoreFamily.principal χ T Δ θ M K c-
    SelectedPrincipalDecomposition.contour χ T Δ θ M K c R B‖≤_
  rw [hid]
  have hcancel : ∀a b e : ℂ,a+b+e-b=a+e := by intros;ring
  rw [hcancel]
  exact ((norm_add_le _ _).trans (add_le_add hl' ht')).trans_eq (by ring)

/-- All original selected large-U core contributions are controlled except for the
explicit, unchanged finite-contour family. The finite-field cancellation input is explicit. -/
theorem exists_bound {A : ℝ} (hA : 2≤A) (hprime : PrimeFieldCharacterSumBound A)
    (ε : ℝ) (hε : 0<ε) :
    ∃B : ℝ,1≤B ∧ ∀θ : ℝ,0<θ → ∃C : ℝ,0<C ∧
    ∀(q : ℕ) [NeZero q],q.IsCubeFree' → ∀χ : DirichletCharacter ℂ q,χ.IsPrimitive →
    ∀(T Δ : ℝ)(M K : ℕ),64*Real.pi≤T → 1≤Δ → Δ^2≤T → Δ≤T^(ε/18) →
    ∀R : DyadicTailSummation.Index → Index 4 → ℝ,(∀v k,0≤R v k) →
    ‖SelectedCoreFamily.value χ T Δ θ M K-
      SelectedPrincipalDecomposition.contour χ T Δ θ M K (PrincipalContourChoice.left (ε/2)) R B‖≤
      C*Δ*T*((q:ℝ)*T)^ε := by
  obtain ⟨B,hB,hprincipal⟩ := exists_principal_bound ε hε
  obtain ⟨D,hD,hnonprincipal⟩ := SelectedCoreWidth.exists_bound hA hprime ε hε
  obtain ⟨hc,hc2⟩ := PrincipalContourChoice.left_bounds (by positivity : 0<ε/2)
  refine ⟨B,hB,?_⟩
  intro θ hθ
  obtain ⟨C,hC,hc⟩ := hprincipal θ hθ
  refine ⟨D+C,by positivity,?_⟩
  intro q iq hq χ hχ T Δ M K hT hΔ hDT hw R hR
  have hp := hc q hq χ hχ T Δ M K hT hΔ hDT hw R hR
  have hn := hnonprincipal q hq χ hχ T Δ θ M K hT hΔ hDT hw hθ.le _
    (PrincipalContourChoice.left_bounds (by positivity : 0<ε/2)).1 hc2
  have heq : ∀a b e : ℂ,a-e=(a-b)+(b-e) := by intros;ring
  rw [heq _ (SelectedCoreFamily.principal χ T Δ θ M K (PrincipalContourChoice.left (ε/2)))]
  exact ((norm_add_le _ _).trans (add_le_add hn hp)).trans_eq (by ring)

end DirichletWeylBound.SelectedCoreContourReduction
