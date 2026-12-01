module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AdmissibleShortSinhNearCompactJets
public import LeanEval.DirichletWeyl.WeylBoundDraft.CompactLogMellinBounds

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.AdmissibleShortSinhNearCompactMellin
open Complex Real Set MeasureTheory ProductMellin
open scoped ContDiff
open AdmissibleShortSinhNearCompactProfile

/-- Uniform vertical decay of the actual low-window compact sinh profile, with its
original coefficient scale visible and constants chosen before all physical parameters. -/
theorem exists_bound (ρ : Fin 4→ℝ) (N : ℕ) : ∃C : ℝ,0<C ∧
    ∀ {q : ℕ} (χ : DirichletCharacter ℂ q) (T Δ Y₁ Y₂ s X R c L : ℝ) (m : Fin 3→ℝ)
      (a : BroadUniformLogProfile.Index),
      1≤Δ → Δ≤T → 0<Y₁ → 0<Y₂ → s^2=1 → 0<X → 0<R → R≤T → T/(64*Real.pi)≤X → 0<L →
      ∀t : Space 4,(1+‖t‖)^N*‖CompactLogMellin.transform
        (profile χ T Δ Y₁ Y₂ s X R c L m a) (verticalLine ρ t)‖≤
        C*(1+SinhNearPhaseCoefficients.scale R c m)^N := by
  classical
  obtain ⟨D,hD,hd⟩ := CompactLogMellinBounds.exists_bound
    (ProductMellin.isCompact_box (d:=4) _ _) ρ N
  choose A hA ha using fun j : Fin (N+1)=>AdmissibleShortSinhNearCompactJets.exists_bound j.val
  let B : ℝ := 1+∑j,A j
  have hB : 0<B := by
    dsimp [B]
    have hh : 0≤∑j,A j := Finset.sum_nonneg (fun j _=>(hA j).le)
    linarith
  have hAB (j : Fin (N+1)) : A j≤B := by
    have hh := Finset.single_le_sum (fun i _=>(hA i).le) (Finset.mem_univ j)
    dsimp [B]
    linarith
  refine ⟨D*B,mul_pos hD hB,?_⟩
  intro q χ T Δ Y₁ Y₂ s X R c L m a hΔ hDT hY₁ hY₂ hs hX hR hRT hTX hL t
  let S := 1+SinhNearPhaseCoefficients.scale R c m
  have hS : 1≤S := by dsimp [S];linarith [SinhNearPhaseCoefficients.scale_pos hR c m]
  have hb (j : ℕ) (hj : j≤N) (z : Space 4) (_hz : z∈BroadLogCutoffFamily.box) :
      ‖iteratedFDeriv ℝ j (profile χ T Δ Y₁ Y₂ s X R c L m a) z‖≤B*S^N := by
    let i : Fin (N+1) := ⟨j,by omega⟩
    have hh := ha i χ T Δ Y₁ Y₂ s X R c L m a hΔ hDT hY₁ hY₂ hs hX hR hRT hTX hL z
    apply hh.trans
    change A i*S^j≤B*S^N
    gcongr
    exact hAB i
  have hh := hd (profile χ T Δ Y₁ Y₂ s X R c L m a)
    (smooth_profile χ hΔ hDT hY₁ hY₂ s X R c L m a)
    (support_profile χ T Δ Y₁ Y₂ s X R c L m a)
    (B*S^N) (by positivity) hb t
  exact hh.trans_eq (by ring)
end DirichletWeylBound.AdmissibleShortSinhNearCompactMellin
