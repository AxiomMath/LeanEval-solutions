module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AdmissibleShortSinhShellPhysical
public import LeanEval.DirichletWeyl.WeylBoundDraft.ProductMixedJetNorm

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
open Complex Real Set
open scoped ContDiff
namespace DirichletWeylBound.AdmissibleShortSinhJointJets
open AdmissibleShortSinhShellGaussian AdmissibleShortSinhShellIdentity AdmissibleShortSinhShellSupport

/-- Full seven-variable Gaussian jets retain the sharp spatial saving and scaled packet decay. -/
theorem exists_bound (M N j l m : ℕ) : ∃C : ℝ,0<C ∧
    ∀{q : ℕ}(χ : DirichletCharacter ℂ q)(σ s T Δ b Y₁ Y₂ r w W : ℝ)(a : Fin 3→ℝ),
      σ^2=1 → s^2=1 → 1≤Δ → Δ^2≤T → |b|=T → r∈Icc (0:ℝ) (1/2) → w∈Icc (1/2:ℝ) 2 → a∈parameterBox →
      ∀H : ℝ,1≤H → ∀k≤N,
      ‖iteratedFDeriv ℝ k (fun x : ℝ×Param=>packet χ j l m σ s T Δ b Y₁ Y₂ x.1 x.2)
        (Real.log H,point r w a W)‖≤C*H^(-3/2:ℝ)/(1+|W|)^M := by
  classical
  choose C hC hb using fun i : Fin (N+1)×Fin (N+1)=>
    AdmissibleShortSinhShellSupport.exists_bound M i.1.val i.2.val j l m
  let D : ℝ := 1+∑i,C i
  have hD : 0<D := by
    have hh : 0≤∑i,C i := Finset.sum_nonneg (fun i _=>(hC i).le)
    dsimp [D]
    linarith
  have hCD (i : Fin (N+1)×Fin (N+1)) : C i≤D := by
    have hh : C i≤∑z,C z := Finset.single_le_sum (fun z _=>(hC z).le) (Finset.mem_univ i)
    dsimp [D]
    linarith
  refine ⟨2^N*D,by positivity,?_⟩
  intro q χ σ s T Δ b Y₁ Y₂ r w W a hσ hs hΔ hDT hbt hr hw ha H hH k hk
  have hscale : 0≤H^(-3/2:ℝ)/(1+|W|)^M := by positivity
  have hf := AdmissibleShortSinhShellPhysical.contDiff_packet χ j l m σ hs hΔ
    (by nlinarith only [hΔ,hDT] : Δ≤T) hbt.le Y₁ Y₂
  have h := ProductMixedJetNorm.norm_joint_le hf k (Real.log H) (point r w a W)
    (mul_nonneg hD.le hscale) (fun J n hJn=>by
      let i : Fin (N+1)×Fin (N+1) := (⟨J,by omega⟩,⟨n,by omega⟩)
      have hh := hb i χ σ s T Δ b Y₁ Y₂ r w W a hσ hs hΔ hDT hbt hr hw ha H hH
      apply hh.trans
      calc
        _ = C i*(H^(-3/2:ℝ)/(1+|W|)^M) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (hCD i) hscale)
  apply h.trans
  calc
    _ ≤ 2^N*(D*(H^(-3/2:ℝ)/(1+|W|)^M)) :=
      mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2) hk) (mul_nonneg hD.le hscale)
    _ = _ := by ring

end DirichletWeylBound.AdmissibleShortSinhJointJets
