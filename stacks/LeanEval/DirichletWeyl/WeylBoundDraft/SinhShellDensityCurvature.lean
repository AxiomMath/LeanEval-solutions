module

public import LeanEval.DirichletWeyl.WeylBoundDraft.SinhShellTransverseDensity
public import LeanEval.DirichletWeyl.WeylBoundDraft.SinhShellVectorCurvature

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
open Complex Real Set MeasureTheory
open scoped ContDiff
namespace DirichletWeylBound.SinhShellDensityCurvature
open AdmissibleShortSinhShellSupport GaussianTransverseChart

/-- The actual original density retains square-root Mellin curvature after any number of genuine
transverse H derivatives, including derivatives of its original moving cutoff. -/
theorem exists_bound (M J j l m : ℕ) : ∃C : ℝ,0<C ∧
    ∀{q : ℕ}(χ : DirichletCharacter ℂ q)(σ s T Δ b Y₁ Y₂ u r R y : ℝ)
      (a : Fin 3→ℝ)(z : ProductMellin.Space 4),
      σ^2=1 → s^2=1 → 1≤Δ → Δ^2≤T → |b|=T → 2≤Real.exp (u+z 3) →
      0<r → r≤1/2 → scaled a z∈parameterBox → y≠0 →
      ‖iteratedFDeriv ℝ J (SinhShellTransverseDensity.density χ j l m σ s T Δ b Y₁ Y₂ u r R y a) z‖≤
        C*(Real.exp (u+z 3)/2)^(-3/2:ℝ)/(1+Δ*r/2)^M/Real.sqrt |y| := by
  classical
  choose C hC hb using fun k : Fin 2=>AdmissibleShortSinhTransverseRetained.exists_mixed_bound M J k.val j l m
  let B : ℝ := 1+∑k,C k
  have hB : 0<B := by
    have hh : 0≤∑k,C k := Finset.sum_nonneg (fun k _=>(hC k).le)
    dsimp [B];linarith only [hh]
  have hCB (k : Fin 2) : C k≤B := by
    have hh := Finset.single_le_sum (fun i _=>(hC i).le) (Finset.mem_univ k)
    dsimp [B];linarith only [hh]
  refine ⟨48*Real.cosh 1*B,by positivity,?_⟩
  intro q χ σ s T Δ b Y₁ Y₂ u r R y a z hσ hs hΔ hDT hbt hL hr hr1 ha hy
  let f := AdmissibleShortSinhVectorLocalization.jet χ J j l m σ s T Δ b Y₁ Y₂ u r R a z
  have hf := AdmissibleShortSinhVectorLocalization.smooth χ J j l m σ hs hΔ
    (by nlinarith only [hΔ,hDT] : Δ≤T) hbt.le Y₁ Y₂ u r R a z
  have hfs := AdmissibleShortSinhVectorLocalization.support χ J j l m σ s T Δ b Y₁ Y₂ u r R a z
  let A := B*(Real.exp (u+z 3)/2)^(-3/2:ℝ)/(1+Δ*r/2)^M
  have hA : 0≤A := by dsimp [A];positivity
  have hj (k : ℕ)(hk : k≤1)(w : ℝ)(hw : w∈Icc (1/2:ℝ) 2) :
      ‖iteratedFDeriv ℝ k f w‖≤A := by
    let i : Fin 2 := ⟨k,by omega⟩
    have hh := hb i χ σ s T Δ b Y₁ Y₂ u r R a z hσ hs hΔ hDT hbt hL ⟨hr.le,hr1⟩ ha w
    apply hh.trans
    dsimp [A]
    gcongr
    · exact hCB i
    · have hm := mul_le_mul_of_nonneg_left hw.1 (mul_nonneg (by linarith only [hΔ] : 0≤Δ) hr.le)
      exact (show Δ*r/2≤Δ*r*w by nlinarith only [hm]).trans (le_abs_self _)
  rw [SinhShellTransverseDensity.jet_eq χ J j l m σ hs hΔ
    (by nlinarith only [hΔ,hDT] : Δ≤T) hbt.le Y₁ Y₂ u R y hr a z]
  exact (SinhShellVectorCurvature.bound_of_jets hr hr1 hy hA hf hfs hj).trans_eq (by dsimp [A];ring)

end DirichletWeylBound.SinhShellDensityCurvature
