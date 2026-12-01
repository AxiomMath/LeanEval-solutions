module

public import LeanEval.DirichletWeyl.WeylBoundDraft.SinhShellTransverseChart
public import LeanEval.DirichletWeyl.WeylBoundDraft.AdmissibleShortSinhJointJets
public import LeanEval.DirichletWeyl.WeylBoundDraft.SinhShellDecay

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
open Complex Real Set
open scoped ContDiff
namespace DirichletWeylBound.AdmissibleShortSinhTransverseJets
open AdmissibleShortSinhShellGaussian AdmissibleShortSinhShellIdentity AdmissibleShortSinhShellSupport
open GaussianTransverseChart

/-- The actual five-variable logarithmic H/shell path, with free base log(X*r). -/
def physical {q : ℕ}(χ : DirichletCharacter ℂ q)(j l m : ℕ)
    (σ s T Δ b Y₁ Y₂ u r : ℝ)(a : Fin 3→ℝ)(p : SinhShellTransverseChart.Domain) : ℂ :=
  let x := SinhShellTransverseChart.path u r (Δ*r) a p
  packet χ j l m σ s T Δ b Y₁ Y₂ x.1 x.2

lemma physical_eq {q : ℕ}(χ : DirichletCharacter ℂ q)(j l m : ℕ)
    (σ s T Δ b Y₁ Y₂ u r : ℝ)(a : Fin 3→ℝ)(p : SinhShellTransverseChart.Domain) :
    physical χ j l m σ s T Δ b Y₁ Y₂ u r a p=
      packet χ j l m σ s T Δ b Y₁ Y₂ (Real.log (Real.exp (u+p.1 3)*SinhShellPath.scale (r,p.2)))
        (point r p.2 (scaled a p.1) (Δ*r*p.2)) := by
  unfold physical
  rw [SinhShellTransverseChart.path_eq,Real.log_mul (Real.exp_pos _).ne' (SinhShellPath.scale_pos _).ne',Real.log_exp]
  rfl

lemma smooth {q : ℕ}(χ : DirichletCharacter ℂ q)(j l m : ℕ)
    (σ : ℝ){s T Δ b : ℝ}(hs : s^2=1)(hΔ : 1≤Δ)(hDT : Δ≤T)(hb : |b|≤T)
    (Y₁ Y₂ u r : ℝ)(a : Fin 3→ℝ) :
    ContDiff ℝ ∞ (physical χ j l m σ s T Δ b Y₁ Y₂ u r a) :=
  (AdmissibleShortSinhShellPhysical.contDiff_packet χ j l m σ hs hΔ hDT hb Y₁ Y₂).comp
    (SinhShellTransverseChart.smooth u r (Δ*r) a)

/-- Full actual z/w jets preserve Gaussian saving, with no Delta loss from true shell derivatives. -/
theorem exists_bound (M N j l m : ℕ) : ∃C : ℝ,0<C ∧
    ∀{q : ℕ}(χ : DirichletCharacter ℂ q)(σ s T Δ b Y₁ Y₂ u r : ℝ)(a : Fin 3→ℝ)
      (z : ProductMellin.Space 4),
      σ^2=1 → s^2=1 → 1≤Δ → Δ^2≤T → |b|=T → 2≤Real.exp (u+z 3) →
      r∈Icc (0:ℝ) (1/2) → scaled a z∈parameterBox → ∀w∈Icc (1/2:ℝ) 2,
      ‖iteratedFDeriv ℝ N (physical χ j l m σ s T Δ b Y₁ Y₂ u r a) (z,w)‖≤
        C*(Real.exp (u+z 3)/2)^(-3/2:ℝ)/(1+|Δ*r*w|)^M := by
  obtain ⟨C,hC,hF⟩ := AdmissibleShortSinhJointJets.exists_bound (M+N) N j l m
  obtain ⟨D,hD,hg⟩ := SinhShellTransverseChart.exists_bound compact_parameterBox N
  refine ⟨(N.factorial:ℝ)*C*D^N*2^N,by positivity,?_⟩
  intro q χ σ s T Δ b Y₁ Y₂ u r a z hσ hs hΔ hDT hbt hL hr ha w hw
  have hV : 0≤Δ*r := mul_nonneg (by linarith only [hΔ]) hr.1
  have hscale : Real.exp (u+z 3)/2≤Real.exp (u+z 3)*SinhShellPath.scale (r,w) := by
    simpa only [mul_one_div] using mul_le_mul_of_nonneg_left (SinhShellPath.scale_lower (r:=r) hw.1) (Real.exp_pos _).le
  have hH : 1≤Real.exp (u+z 3)*SinhShellPath.scale (r,w) := by linarith only [hL,hscale]
  let F := fun x : ℝ×Param=>packet χ j l m σ s T Δ b Y₁ Y₂ x.1 x.2
  have hf : ContDiff ℝ ∞ F := AdmissibleShortSinhShellPhysical.contDiff_packet χ j l m σ hs hΔ
    (by nlinarith only [hΔ,hDT] : Δ≤T) hbt.le Y₁ Y₂
  have hp : SinhShellTransverseChart.path u r (Δ*r) a (z,w)=
      (Real.log (Real.exp (u+z 3)*SinhShellPath.scale (r,w)),point r w (scaled a z) (Δ*r*w)) := by
    rw [SinhShellTransverseChart.path_eq,Real.log_mul (Real.exp_pos _).ne' (SinhShellPath.scale_pos _).ne',Real.log_exp]
    rfl
  have hb (k : ℕ)(hk : k≤N) :
      ‖iteratedFDeriv ℝ k F (SinhShellTransverseChart.path u r (Δ*r) a (z,w))‖≤
        C*(Real.exp (u+z 3)*SinhShellPath.scale (r,w))^(-3/2:ℝ)/(1+|Δ*r*w|)^(M+N) := by
    rw [hp]
    exact hF χ σ s T Δ b Y₁ Y₂ r w (Δ*r*w) (scaled a z) hσ hs hΔ hDT hbt hr hw ha _ hH k hk
  have hcomp := norm_iteratedFDeriv_comp_le hf (SinhShellTransverseChart.smooth u r (Δ*r) a)
    (by simp : (N:ℕ∞ω)≤∞) (z,w) hb (fun k hk hkN=>hg u r (Δ*r) a z hV hr ha k hk hkN w hw)
  change ‖iteratedFDeriv ℝ N (physical χ j l m σ s T Δ b Y₁ Y₂ u r a) (z,w)‖≤_ at hcomp
  have hrpow : (Real.exp (u+z 3)*SinhShellPath.scale (r,w))^(-3/2:ℝ)≤(Real.exp (u+z 3)/2)^(-3/2:ℝ) :=
    Real.rpow_le_rpow_of_nonpos (by positivity) hscale (by norm_num)
  apply hcomp.trans
  calc
    _ = ((N.factorial:ℝ)*C*D^N*(Real.exp (u+z 3)*SinhShellPath.scale (r,w))^(-3/2:ℝ))*(1+Δ*r)^N/
        (1+|Δ*r*w|)^(M+N) := by rw [mul_pow];ring
    _ ≤ 2^N*((N.factorial:ℝ)*C*D^N*(Real.exp (u+z 3)*SinhShellPath.scale (r,w))^(-3/2:ℝ))/(1+|Δ*r*w|)^M :=
      SinhShellDecay.absorb M N (by positivity) hV hw.1
    _ = ((N.factorial:ℝ)*C*D^N*2^N)*(Real.exp (u+z 3)*SinhShellPath.scale (r,w))^(-3/2:ℝ)/(1+|Δ*r*w|)^M := by ring
    _ ≤ _ := by gcongr

/-- Exact identification with the previously checked physical shell at its actual moving H coordinates. -/
lemma physical_shell {q : ℕ}(χ : DirichletCharacter ℂ q)(j l m : ℕ)
    (σ s T Δ b Y₁ Y₂ u r : ℝ)(a : Fin 3→ℝ)(z : ProductMellin.Space 4)(w : ℝ) :
    physical χ j l m σ s T Δ b Y₁ Y₂ u r a (z,w)=
      AdmissibleShortSinhShellPhysical.physical χ j l m σ s T Δ b Y₁ Y₂
        (Real.exp (u+z 3)) r (scaled a z) w := by
  rw [physical_eq]
  rfl

/-- Mixed transverse and shell operators are actual restrictions of the full joint derivative. -/
theorem exists_mixed_bound (M J K j l m : ℕ) : ∃C : ℝ,0<C ∧
    ∀{q : ℕ}(χ : DirichletCharacter ℂ q)(σ s T Δ b Y₁ Y₂ u r : ℝ)(a : Fin 3→ℝ)
      (z : ProductMellin.Space 4),
      σ^2=1 → s^2=1 → 1≤Δ → Δ^2≤T → |b|=T → 2≤Real.exp (u+z 3) →
      r∈Icc (0:ℝ) (1/2) → scaled a z∈parameterBox → ∀w∈Icc (1/2:ℝ) 2,
      ‖iteratedFDeriv ℝ K (fun w=>iteratedFDeriv ℝ J
        (fun z=>physical χ j l m σ s T Δ b Y₁ Y₂ u r a (z,w)) z) w‖≤
        C*(Real.exp (u+z 3)/2)^(-3/2:ℝ)/(1+|Δ*r*w|)^M := by
  obtain ⟨C,hC,hb⟩ := exists_bound M (J+K) j l m
  refine ⟨C,hC,?_⟩
  intro q χ σ s T Δ b Y₁ Y₂ u r a z hσ hs hΔ hDT hbt hL hr ha w hw
  have hf := smooth χ j l m σ hs hΔ (by nlinarith only [hΔ,hDT] : Δ≤T) hbt.le Y₁ Y₂ u r a
  exact (PartialJetNorm.norm_mixed_le hf J K z w).trans
    (hb χ σ s T Δ b Y₁ Y₂ u r a z hσ hs hΔ hDT hbt hL hr ha w hw)

end DirichletWeylBound.AdmissibleShortSinhTransverseJets
