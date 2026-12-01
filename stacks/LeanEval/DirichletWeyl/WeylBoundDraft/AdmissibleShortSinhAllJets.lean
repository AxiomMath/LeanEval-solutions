module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AdmissibleShortSinhJointJets
public import LeanEval.DirichletWeyl.WeylBoundDraft.SinhShellPathJets
public import LeanEval.DirichletWeyl.WeylBoundDraft.SinhShellDecay
public import Mathlib.Analysis.Calculus.ContDiff.Bounds

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
open Complex Real Set
open scoped ContDiff
namespace DirichletWeylBound.AdmissibleShortSinhAllJets
open AdmissibleShortSinhShellGaussian AdmissibleShortSinhShellIdentity AdmissibleShortSinhShellSupport
open AdmissibleShortSinhShellPhysical

/-- Every true physical shell derivative preserves the Gaussian saving and arbitrary packet decay.
The moving log-H and scaled spectral coordinate are both differentiated. -/
theorem exists_bound (M N j l m : ℕ) : ∃C : ℝ,0<C ∧
    ∀{q : ℕ}(χ : DirichletCharacter ℂ q)(σ s T Δ b Y₁ Y₂ L r : ℝ)(a : Fin 3→ℝ),
      σ^2=1 → s^2=1 → 1≤Δ → Δ^2≤T → |b|=T → 2≤L → r∈Icc (0:ℝ) (1/2) → a∈parameterBox →
      ∀w∈Icc (1/2:ℝ) 2,
      ‖iteratedFDeriv ℝ N (physical χ j l m σ s T Δ b Y₁ Y₂ L r a) w‖≤
        C*(L/2)^(-3/2:ℝ)/(1+|Δ*r*w|)^M := by
  obtain ⟨C,hC,hF⟩ := AdmissibleShortSinhJointJets.exists_bound (M+N) N j l m
  obtain ⟨D,hD,hg⟩ := SinhShellPathJets.exists_bound N
  refine ⟨(N.factorial:ℝ)*C*D^N*2^N,by positivity,?_⟩
  intro q χ σ s T Δ b Y₁ Y₂ L r a hσ hs hΔ hDT hbt hL hr ha w hw
  have hL0 : 0<L := by linarith only [hL]
  have hV : 0≤Δ*r := mul_nonneg (by linarith only [hΔ]) hr.1
  have hscale : L/2≤L*SinhShellPath.scale (r,w) := by
    simpa only [mul_one_div] using mul_le_mul_of_nonneg_left (SinhShellPath.scale_lower (r:=r) hw.1) hL0.le
  have hH : 1≤L*SinhShellPath.scale (r,w) := by linarith only [hL,hscale]
  let F := fun x : ℝ×Param=>packet χ j l m σ s T Δ b Y₁ Y₂ x.1 x.2
  have hf : ContDiff ℝ ∞ F := contDiff_packet χ j l m σ hs hΔ
    (by nlinarith only [hΔ,hDT] : Δ≤T) hbt.le Y₁ Y₂
  have hp : SinhShellPathJets.path L r (Δ*r) a w=
      (Real.log (L*SinhShellPath.scale (r,w)),point r w a (Δ*r*w)) := by
    unfold SinhShellPathJets.path SinhShellPath.logScale
    rw [Real.log_mul hL0.ne' (SinhShellPath.scale_pos (r,w)).ne']
  have hb (k : ℕ)(hk : k≤N) :
      ‖iteratedFDeriv ℝ k F (SinhShellPathJets.path L r (Δ*r) a w)‖≤
        C*(L*SinhShellPath.scale (r,w))^(-3/2:ℝ)/(1+|Δ*r*w|)^(M+N) := by
    rw [hp]
    exact hF χ σ s T Δ b Y₁ Y₂ r w (Δ*r*w) a hσ hs hΔ hDT hbt hr hw ha _ hH k hk
  have hcomp := norm_iteratedFDeriv_comp_le hf (SinhShellPathJets.smooth L r (Δ*r) a)
    (by simp : (N:ℕ∞ω)≤∞) w hb (fun k hk hkN=>hg L r (Δ*r) a hV hr k hk hkN w hw)
  have he : F ∘ SinhShellPathJets.path L r (Δ*r) a=physical χ j l m σ s T Δ b Y₁ Y₂ L r a := by
    funext t
    dsimp [F,SinhShellPathJets.path,physical,SinhShellPath.logScale]
    rw [Real.log_mul hL0.ne' (SinhShellPath.scale_pos (r,t)).ne']
  rw [he] at hcomp
  have hrpow : (L*SinhShellPath.scale (r,w))^(-3/2:ℝ)≤(L/2)^(-3/2:ℝ) :=
    Real.rpow_le_rpow_of_nonpos (by positivity) hscale (by norm_num)
  apply hcomp.trans
  calc
    _ = ((N.factorial:ℝ)*C*D^N*(L*SinhShellPath.scale (r,w))^(-3/2:ℝ))*(1+Δ*r)^N/
        (1+|Δ*r*w|)^(M+N) := by rw [mul_pow];ring
    _ ≤ 2^N*((N.factorial:ℝ)*C*D^N*(L*SinhShellPath.scale (r,w))^(-3/2:ℝ))/(1+|Δ*r*w|)^M :=
      SinhShellDecay.absorb M N (by positivity) hV hw.1
    _ = ((N.factorial:ℝ)*C*D^N*2^N)*(L*SinhShellPath.scale (r,w))^(-3/2:ℝ)/(1+|Δ*r*w|)^M := by ring
    _ ≤ _ := by gcongr

end DirichletWeylBound.AdmissibleShortSinhAllJets
