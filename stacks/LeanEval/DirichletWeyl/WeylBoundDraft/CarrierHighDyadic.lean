module

public import LeanEval.DirichletWeyl.WeylBoundDraft.CarrierHighShellCutoff
public import LeanEval.DirichletWeyl.WeylBoundDraft.CarrierDyadicPartition
public import LeanEval.DirichletWeyl.WeylBoundDraft.CarrierGeometricScale

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
open Complex Real Set MeasureTheory
open scoped ContDiff
namespace DirichletWeylBound.CarrierHighDyadic
open CarrierDyadicPartition
open CarrierSlopeBounds (lower lower_pos)

/-- Summation of the literal high-shell integrals, retaining the original Gaussian and carrier.
Large shells vanish identically; the actual remaining coefficients form a convergent geometric sum. -/
theorem exists_bound {α β : ℝ} (hα : 0<α) (hβ : 0<β) (n : ℕ) (hn : 2≤n)
    {S : Set (Fin 3 → ℝ)} (hS : IsCompact S) (j l m : ℕ)
    {δ : ℝ} (hδ : δ≤1/4) (ψ : ℝ → ℂ) (hψ : ContDiff ℝ ∞ ψ)
    (hs : Function.support ψ⊆Icc (-δ) δ) :
    ∃C : ℝ,0<C ∧ ∀ {q : ℕ} (χ : DirichletCharacter ℂ q),
    ∀D R₀ X Xp ξ σ T Δ b Y₁ Y₂ : ℝ,∀a : Fin 3 → ℝ,
    1≤D → 4≤lower α*D → 0<R₀ → X*R₀=T → 0<X → 1≤Xp → 1≤T → 1≤Δ → Δ^2≤T →
    α*X≤ξ → ξ≤β*X → σ^2=1 → |b|=T → a∈S →
    ‖∫v : ℝ,(ψ v*(1-cutoff (v/(D*R₀))))*CoshResidualPhase.factor (σ*ξ) v*
      (ShortPacketIdentity.centerPhase (-1) b v*
        AdmissibleShortGaussianPhysical.physical χ j l m σ (-1) T Δ b Y₁ Y₂ Xp a v)‖≤
      C*Xp^(-3/2:ℝ)*R₀*(Δ/T+X/T^2)^n := by
  obtain ⟨C,hC,hb⟩ := CarrierHighShellCutoff.exists_bound hα hβ n hS j l m
    window ψ smooth_window hψ support_window tsupport_window_inner
  refine ⟨C,hC,?_⟩
  intro q χ D R₀ X Xp ξ σ T Δ b Y₁ Y₂ a hD hDhigh hR₀ hscale hX hXp hT hΔ hDT hξlo hξhi hσ hbt ha
  have hDp : 0<D := by linarith
  have hbase : 0<D*R₀ := by positivity
  have hψc : HasCompactSupport ψ := HasCompactSupport.of_support_subset_isCompact isCompact_Icc hs
  let F : ℝ → ℂ := fun v => CoshResidualPhase.factor (σ*ξ) v*(ShortPacketIdentity.centerPhase (-1) b v*
    AdmissibleShortGaussianPhysical.physical χ j l m σ (-1) T Δ b Y₁ Y₂ Xp a v)
  have hF : ContDiff ℝ ∞ F := by
    have hp := AdmissibleShortGaussianPhysical.contDiff_physical χ j l m σ (by norm_num : (-1:ℝ)^2=1)
      hΔ (by nlinarith : Δ≤T) hbt.le (by linarith : 0<Xp) Y₁ Y₂ a
    have he : ContDiff ℝ ∞ (CoshResidualPhase.factor (σ*ξ)) := by
      unfold CoshResidualPhase.factor
      exact (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp
        (contDiff_const.mul CoshResidualPhase.contDiff_shape))).cexp
    have hc : ContDiff ℝ ∞ (ShortPacketIdentity.centerPhase (-1) b) := by
      unfold ShortPacketIdentity.centerPhase
      exact (contDiff_const.mul Complex.ofRealCLM.contDiff).cexp
    exact he.mul (hc.mul hp)
  have hi (k : ℕ) : Integrable (fun v => (ψ v*piece (D*R₀) k v)*F v) := by
    have hk : ContDiff ℝ ∞ (piece (D*R₀) k) := smooth_window.comp (by fun_prop)
    exact ((hψ.mul hk).mul hF).continuous.integrable_of_hasCompactSupport (hψc.mul_right.mul_right)
  have hpoint (k : ℕ) : ‖∫v : ℝ,(ψ v*piece (D*R₀) k v)*F v‖≤
      C*Xp^(-3/2:ℝ)*(radius (D*R₀) k)*(R₀/radius (D*R₀) k)^n*(Δ/T+X/T^2)^n := by
    have hr : 0<radius (D*R₀) k := by unfold radius;positivity
    by_cases hlarge : 2*δ≤radius (D*R₀) k
    · have hz (v : ℝ) : ψ v*piece (D*R₀) k v=0 := congrFun (large_piece_zero hbase k hlarge ψ hs) v
      simp only [hz,zero_mul,integral_zero,norm_zero]
      positivity
    · have hrh : radius (D*R₀) k≤1/2 := by linarith
      have hk : (1:ℝ)≤2^k := one_le_pow₀ (by norm_num)
      have hxr : X*radius (D*R₀) k=2*D*T*2^k := by unfold radius;rw [show 2*(D*R₀)*2^k=R₀*(2*D*2^k) by ring,←mul_assoc,hscale];ring
      have htr : T≤X*radius (D*R₀) k := by
        rw [hxr]
        calc
          T ≤ 2*D*T := by nlinarith
          _ ≤ 2*D*T*2^k := le_mul_of_one_le_right (by positivity) hk
      have hhigh : 4*T≤(lower α/2)*(X*radius (D*R₀) k) := by
        rw [hxr]
        have hh := mul_le_mul_of_nonneg_right hDhigh (show 0≤T by linarith)
        have hk' := le_mul_of_one_le_right (show 0≤lower α*D*T by have := lower_pos hα;positivity) hk
        nlinarith
      have hh := hb χ (radius (D*R₀) k) X Xp ξ σ T Δ b Y₁ Y₂ a hr hrh hX hXp hT hΔ hDT htr hhigh hξlo hξhi hσ hbt ha
      have he : (fun v => (ψ v*piece (D*R₀) k v)*F v)=
          (fun v => (window (v/radius (D*R₀) k)*ψ v)*CoshResidualPhase.factor (σ*ξ) v*
            (ShortPacketIdentity.centerPhase (-1) b v*
              AdmissibleShortGaussianPhysical.physical χ j l m σ (-1) T Δ b Y₁ Y₂ Xp a v)) := by
        funext v
        dsimp [piece,F]
        ring
      rw [he]
      have hrat : T/(X*radius (D*R₀) k)=R₀/radius (D*R₀) k := by rw [←hscale];field_simp
      simpa only [hrat] using hh
  obtain ⟨N,hN⟩ := exists_nat_gt (δ/(D*R₀))
  have hN' : (N:ℝ)≤2^N := by exact_mod_cast (Nat.lt_two_pow_self (n:=N)).le
  have hcover : δ≤D*R₀*2^N := by have := (div_lt_iff₀ hbase).mp (hN.trans_le hN');nlinarith
  have he : (fun v => (ψ v*(1-cutoff (v/(D*R₀))))*F v)=
      (fun v => ∑k∈Finset.range N,(ψ v*piece (D*R₀) k v)*F v) := by
    funext v
    rw [compact_partition hbase N hcover ψ hs,Finset.sum_mul]
  have he0 : (fun v => (ψ v*(1-cutoff (v/(D*R₀))))*CoshResidualPhase.factor (σ*ξ) v*
      (ShortPacketIdentity.centerPhase (-1) b v*
        AdmissibleShortGaussianPhysical.physical χ j l m σ (-1) T Δ b Y₁ Y₂ Xp a v))=
      (fun v => (ψ v*(1-cutoff (v/(D*R₀))))*F v) := by
    funext v
    dsimp [F]
    ring
  rw [he0,he,integral_finsetSum _ (fun k _ => hi k)]
  calc
    _ ≤ ∑k∈Finset.range N,‖∫v : ℝ,(ψ v*piece (D*R₀) k v)*F v‖ := norm_sum_le _ _
    _ ≤ ∑k∈Finset.range N,C*Xp^(-3/2:ℝ)*(radius (D*R₀) k)*(R₀/radius (D*R₀) k)^n*(Δ/T+X/T^2)^n :=
      Finset.sum_le_sum (fun k _ => hpoint k)
    _ = (C*Xp^(-3/2:ℝ)*(Δ/T+X/T^2)^n)*
        (∑k∈Finset.range N,(2*D*R₀*2^k)*(R₀/(2*D*R₀*2^k))^n) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k _
      unfold radius
      ring
    _ ≤ (C*Xp^(-3/2:ℝ)*(Δ/T+X/T^2)^n)*(R₀/D) :=
      mul_le_mul_of_nonneg_left (CarrierGeometricScale.shell_sum hR₀ hD hn N) (by positivity)
    _ ≤ _ := by
      have hh : R₀/D≤R₀ := div_le_self hR₀.le hD
      calc
        _ ≤ (C*Xp^(-3/2:ℝ)*(Δ/T+X/T^2)^n)*R₀ := by gcongr
        _ = _ := by ring

end DirichletWeylBound.CarrierHighDyadic
