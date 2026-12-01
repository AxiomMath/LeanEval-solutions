module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AdmissibleShortSinhShellIdentity

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
open Complex Real Set MeasureTheory
namespace DirichletWeylBound.AdmissibleShortSinhShellSupport
open AdmissibleShortSinhShellGaussian AdmissibleShortSinhShellIdentity TriplePhaseStationaryJets

lemma quotient_bound {v : ℝ}(hv : |v|≤1) : SinhCompactification.quotient v≤Real.cosh 1 := by
  by_cases h0 : v=0
  · subst v;rw [SinhCompactification.quotient_zero];exact Real.one_le_cosh _
  · have hpos := SinhCompactification.quotient_one_le v
    have he : SinhCompactification.quotient v=|Real.sinh v|/|v| := by
      rw [←abs_of_nonneg (zero_le_one.trans hpos),SinhCompactification.quotient_eq h0,abs_div]
    rw [he]
    exact (div_le_iff₀ (abs_pos.mpr h0)).mpr (CoshLogMellinPhase.sinh_bound hv)

/-- Actual theta-supported stationary scale on the normalized half-to-two shell. -/
def parameterBox : Set (Fin 3→ℝ) := Icc (fun _=>1/16) (fun _=>16*Real.cosh 1)

lemma compact_parameterBox : IsCompact parameterBox := isCompact_Icc

lemma theta_support {r w : ℝ}(hr : 0<r)(hr1 : r≤1/2)(hw : w∈Icc (1/2:ℝ) 2)(a : Fin 3→ℝ)
    (hθ : StationaryFrequencyCutoff.theta (AdmissibleShortSinhResidualPhase.moving (fun i=>r*a i) (r*w))≠0) :
    a∈parameterBox := by
  have hw0 : 0<w := by linarith [hw.1]
  have hv0 : 0<r*w := mul_pos hr hw0
  have hv1 : |r*w|≤1 := by rw [abs_of_pos hv0];nlinarith [hw.2]
  have hq := SinhCompactification.quotient_one_le (r*w)
  have hqu := quotient_bound hv1
  let d : ℝ := w*SinhCompactification.quotient (r*w)
  have hd0 : 0<d := mul_pos hw0 (by linarith)
  have hdl : 1/2≤d := by dsimp [d];nlinarith [hw.1]
  have hdu : d≤2*Real.cosh 1 := by dsimp [d];nlinarith [hw.2,Real.cosh_pos 1]
  have hd : d=Real.sinh (r*w)/r := SinhCompactification.scaled_eq hr.ne' w
  have he : AdmissibleShortSinhResidualPhase.moving (fun i=>r*a i) (r*w)=fun i=>a i/d := by
    funext i
    rw [AdmissibleShortSinhResidualPhase.moving,hd]
    field_simp
  rw [he] at hθ
  have hs := StationaryFrequencyCutoff.support_theta hθ
  constructor
  · intro i
    have hh : 1/8≤a i/d := hs.1 i
    have h := (le_div_iff₀ hd0).mp hh
    linarith
  · intro i
    have hh : a i/d≤8 := hs.2 i
    have h := (div_le_iff₀ hd0).mp hh
    linarith

/-- Fixed compact projected chart; the true scaled packet coordinate W is unrestricted. -/
def compactProjection : Set SinhShellGeometry.Domain :=
  (Icc (0:ℝ) (1/2) ×ˢ Icc (1/2:ℝ) 2) ×ˢ ((parameterBox ×ˢ commonSupport) ×ˢ {0})

lemma compact_projection : IsCompact compactProjection :=
  (isCompact_Icc.prod isCompact_Icc).prod ((compact_parameterBox.prod compact_commonSupport).prod isCompact_singleton)

/-- Uniform actual Gaussian shell jets on the exact theta-supported physical chart. -/
theorem exists_bound (M J n j l m : ℕ) : ∃C : ℝ,0<C ∧
    ∀{q : ℕ}(χ : DirichletCharacter ℂ q)(σ s T Δ b Y₁ Y₂ r w W : ℝ)(a : Fin 3→ℝ),
      σ^2=1 → s^2=1 → 1≤Δ → Δ^2≤T → |b|=T → r∈Icc (0:ℝ) (1/2) → w∈Icc (1/2:ℝ) 2 → a∈parameterBox →
      ∀H : ℝ,1≤H →
      ‖iteratedFDeriv ℝ J (fun u=>iteratedFDeriv ℝ n (packet χ j l m σ s T Δ b Y₁ Y₂ u) (point r w a W))
        (Real.log H)‖≤C*H^(-3/2:ℝ)/(1+|W|)^M := by
  obtain ⟨C,hC,hb⟩ := AdmissibleShortSinhShellGaussian.exists_bound compact_projection M J n j l m
  refine ⟨C,hC,?_⟩
  intro q χ σ s T Δ b Y₁ Y₂ r w W a hσ hs hΔ hDT hbt hr hw ha H hH
  apply hb χ σ s T Δ b Y₁ Y₂ hσ hs hΔ hDT hbt (point r w a W) _ H hH
  intro z hz
  rw [coordinates_point]
  exact ⟨⟨hr,hw⟩,⟨⟨ha,hz⟩,rfl⟩⟩

end DirichletWeylBound.AdmissibleShortSinhShellSupport
