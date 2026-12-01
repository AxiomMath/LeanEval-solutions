module

public import LeanEval.DirichletWeyl.WeylBoundDraft.CarrierHighShell
public import LeanEval.DirichletWeyl.WeylBoundDraft.PartialJetNorm

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
open Complex Real Set MeasureTheory
open scoped ContDiff
namespace DirichletWeylBound.CarrierShellCutoff

/-- A physical outer cutoff inside a normalized dyadic shell. -/
def cutoff (κ ψ : ℝ → ℂ) (R u : ℝ) : ℂ := κ u*ψ (R*u)

lemma smooth {κ ψ : ℝ → ℂ} (hκ : ContDiff ℝ ∞ κ) (hψ : ContDiff ℝ ∞ ψ) (R : ℝ) :
    ContDiff ℝ ∞ (cutoff κ ψ R) := hκ.mul (hψ.comp (contDiff_const.mul contDiff_id))

lemma support (κ ψ : ℝ → ℂ) (R : ℝ) : Function.support (cutoff κ ψ R)⊆Function.support κ := by
  intro u hu hk
  exact hu (by simp [cutoff,hk])

lemma tsupport_subset (κ ψ : ℝ → ℂ) (R : ℝ) : tsupport (cutoff κ ψ R)⊆tsupport κ :=
  closure_mono (support κ ψ R)

/-- Every finite normalized-shell seminorm is uniform for 0≤R≤1. The outer cutoff's
actual smoothness is used, and no derivative estimate is assumed. -/
theorem exists_bound {κ ψ : ℝ → ℂ} (hκ : ContDiff ℝ ∞ κ) (hψ : ContDiff ℝ ∞ ψ)
    (hs : Function.support κ ⊆ Icc (-2:ℝ) 2) (N : ℕ) :
    ∃A : ℝ,0<A ∧ ∀R∈Icc (0:ℝ) 1,∀n≤N,∀u : ℝ,‖iteratedDeriv n (cutoff κ ψ R) u‖≤A := by
  let F : ℝ × ℝ → ℂ := fun p => cutoff κ ψ p.1 p.2
  have hF : ContDiff ℝ ∞ F := (hκ.comp contDiff_snd).mul
    (hψ.comp (contDiff_fst.mul contDiff_snd))
  obtain ⟨A,hA,ha⟩ := CompactJetBounds.exists_jet_bound hF
    (isCompact_Icc.prod isCompact_Icc : IsCompact (Icc (0:ℝ) 1 ×ˢ Icc (-2:ℝ) 2)) N
  refine ⟨A,by linarith,?_⟩
  intro R hR n hn u
  rw [←norm_iteratedFDeriv_eq_norm_iteratedDeriv]
  by_cases hu : u∈Icc (-2:ℝ) 2
  · exact (PartialJetNorm.norm_slice_snd_le hF n R u).trans (ha n hn (R,u) ⟨hR,hu⟩)
  · have hzero : iteratedFDeriv ℝ n (cutoff κ ψ R) u=0 := by
      by_contra hh
      exact hu ((closure_minimal hs isClosed_Icc)
        (tsupport_subset κ ψ R (support_iteratedFDeriv_subset n hh)))
    rw [hzero,norm_zero]
    linarith

/-- The normalized shell with physical outer cutoff is exactly the intended product. -/
lemma scaled (κ ψ : ℝ → ℂ) {R : ℝ} (hR : R≠0) (v : ℝ) :
    cutoff κ ψ R (v/R)=κ (v/R)*ψ v := by
  simp [cutoff,mul_div_cancel₀ v hR]

end DirichletWeylBound.CarrierShellCutoff
