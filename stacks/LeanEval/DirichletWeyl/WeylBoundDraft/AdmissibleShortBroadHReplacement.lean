module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AdmissibleShortBroadHSeries
public import LeanEval.DirichletWeyl.WeylBoundDraft.AdmissibleShortBroadHFrequencyBound
public import LeanEval.DirichletWeyl.WeylBoundDraft.AdmissibleShortBroadHModulusBound

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
open Complex Real
namespace DirichletWeylBound.AdmissibleShortBroadHReplacement
open HOctantPoisson GlobalHSeries AdmissibleShortDyadicWindow

def broad {q : ℕ}[NeZero q](χ : DirichletCharacter ℂ q)(b : Bool)(T Δ : ℝ)(M : ℕ) : ℂ :=
  ∑v∈good ((q:ℝ)*T),∑e : Signs,∑'z : Index,
    HSeriesMellin.weightedTerm χ (AdmissibleShortHProfile.twist q b e)
      (AdmissibleShortBroadHProfile.broad χ b T Δ M v e) z

def frequency {q : ℕ}[NeZero q](χ : DirichletCharacter ℂ q)(b : Bool)(T Δ : ℝ)(M : ℕ) : ℂ :=
  ∑v∈good ((q:ℝ)*T),∑e : Signs,∑'z : Index,
    HSeriesMellin.weightedTerm χ (AdmissibleShortHProfile.twist q b e)
      (AdmissibleShortBroadHBoundary.frequency χ b T Δ M v e) z

def modulus {q : ℕ}[NeZero q](χ : DirichletCharacter ℂ q)(b : Bool)(T Δ : ℝ)(M : ℕ) : ℂ :=
  ∑v∈good ((q:ℝ)*T),∑e : Signs,∑'z : Index,
    HSeriesMellin.weightedTerm χ (AdmissibleShortHProfile.twist q b e)
      (AdmissibleShortBroadHBoundary.modulus χ b T Δ M v e) z

/-- Exact original finiteNEW=broad H family+original zero residual−two literal cutoff corrections. -/
theorem finite_eq {q : ℕ}[NeZero q](χ : DirichletCharacter ℂ q)(hχ : χ.IsPrimitive)
    (b : Bool)(T Δ : ℝ)(M : ℕ)(hQ : 0≤(q:ℝ)*T) :
    AdmissibleShortFiniteRestriction.finite χ b T Δ M=
      AdmissibleShortHFullFamily.zeroResidual χ b T Δ M+broad χ b T Δ M-
        (frequency χ b T Δ M+modulus χ b T Δ M) := by
  rw [AdmissibleShortHFullFamily.finite_eq χ hχ b T Δ M hQ]
  simp_rw [AdmissibleShortBroadHSeries.series_eq,Finset.sum_sub_distrib]
  unfold broad frequency modulus
  ring

/-- Genuine broad-cutoff replacement before principal/nonprincipal projection. Its constant is
chosen before conductor, height, width, character, and original kernel branch. -/
theorem exists_error (δ γ : ℝ)(hδ : 0<δ)(hγ : 0<γ)(M : ℕ)(hM : 182≤M) : ∃C : ℝ,0<C ∧
    ∀(q : ℕ)[NeZero q](χ : DirichletCharacter ℂ q),χ.IsPrimitive→∀T Δ : ℝ,
      64*Real.pi*(q:ℝ)^γ≤T → T^δ≤Δ → Δ^2≤T → ∀b : Bool,
      ‖AdmissibleShortFiniteRestriction.finite χ b T Δ M-
        (AdmissibleShortHFullFamily.zeroResidual χ b T Δ M+broad χ b T Δ M)‖≤
          C*((q:ℝ)*T)^(182-(M:ℝ)) := by
  obtain ⟨C,hC,hf⟩ := AdmissibleShortBroadHFrequencyBound.exists_bound M
  obtain ⟨D,hD,hm⟩ := AdmissibleShortBroadHModulusBound.exists_bound δ γ ((M:ℝ)-182) hδ hγ
    (by
      have h : (182:ℝ)≤M := by exact_mod_cast hM
      linarith) M
  refine ⟨C+D,add_pos hC hD,?_⟩
  intro q _ χ hχ T Δ hT hΔ hDT b
  have hq : (1:ℝ)≤q := by exact_mod_cast (NeZero.one_le : 1≤q)
  have ht := SmallXPowerAbsorption.threshold hq hγ.le (by nlinarith [Real.pi_gt_three] : 1≤64*Real.pi) hT
  have hT1 : 1≤T := by nlinarith [Real.pi_gt_three]
  have hQ : 2≤(q:ℝ)*T := by nlinarith [Real.pi_gt_three]
  have hΔ1 : 1≤Δ := (Real.one_le_rpow hT1 hδ.le).trans hΔ
  have hfreq : ‖frequency χ b T Δ M‖≤C*((q:ℝ)*T)^(182-(M:ℝ)) := hf q χ hχ T Δ hΔ1 hDT hQ b
  have hmod : ‖modulus χ b T Δ M‖≤D*((q:ℝ)*T)^(182-(M:ℝ)) := by
    simpa only [modulus,neg_sub] using hm q χ hχ T Δ hT hΔ hDT b
  have he : AdmissibleShortFiniteRestriction.finite χ b T Δ M-
      (AdmissibleShortHFullFamily.zeroResidual χ b T Δ M+broad χ b T Δ M)=
      -(frequency χ b T Δ M+modulus χ b T Δ M) := by
    rw [finite_eq χ hχ b T Δ M (by linarith)]
    ring
  rw [he,norm_neg]
  exact ((norm_add_le _ _).trans (add_le_add hfreq hmod)).trans_eq (by ring)
end DirichletWeylBound.AdmissibleShortBroadHReplacement
