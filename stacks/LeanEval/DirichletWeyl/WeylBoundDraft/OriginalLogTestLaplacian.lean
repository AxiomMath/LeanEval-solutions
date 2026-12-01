module

public import LeanEval.DirichletWeyl.WeylBoundDraft.OriginalRealLogLaplacian

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.OriginalLogTestLaplacian
open MeasureTheory EffectiveNebentypus NonquadraticLogarithmicChannel
open LogarithmicCompactOperator
open scoped ContDiff
variable {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ^2 ≠ 1)

lemma toLp_add_smul {f g h : ℝ → ℂ} (hf : MemLp f 2 volume)
    (hg : MemLp g 2 volume) (hh : MemLp h 2 volume) (c : ℂ)
    (he : f = g + c • h) : hf.toLp f = hg.toLp g + c • hh.toLp h := by
  apply Lp.ext
  filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp, hh.coeFn_toLp,
    Lp.coeFn_add (hg.toLp g) (c • hh.toLp h), Lp.coeFn_smul c (hh.toLp h)]
    with r hf' hg' hh' hadd hsmul
  rw [hf', hadd, Pi.add_apply, hsmul, Pi.smul_apply, hg', hh', he]
  rfl

/-- Original partial-linear Laplacian graphs are closed under actual complex linear combinations. -/
lemma graph_add_smul (c : ℂ) {x₁ x₂ y₁ y₂ : CompactQuotientL2.DomainL2 q}
    (h₁ : ∃ h : x₁ ∈ AutomorphicLaplacian.Domain (character χ) (norm_character χ),
      AutomorphicLaplacian.laplacian (character χ) (norm_character χ) ⟨x₁,h⟩ = y₁)
    (h₂ : ∃ h : x₂ ∈ AutomorphicLaplacian.Domain (character χ) (norm_character χ),
      AutomorphicLaplacian.laplacian (character χ) (norm_character χ) ⟨x₂,h⟩ = y₂) :
    ∃ h : x₁ + c • x₂ ∈ AutomorphicLaplacian.Domain (character χ) (norm_character χ),
      AutomorphicLaplacian.laplacian (character χ) (norm_character χ)
        ⟨x₁+c • x₂,h⟩ = y₁+c • y₂ := by
  obtain ⟨h₁,ha₁⟩ := h₁
  obtain ⟨h₂,ha₂⟩ := h₂
  let u : AutomorphicLaplacian.Domain (character χ) (norm_character χ) := ⟨x₁,h₁⟩
  let v : AutomorphicLaplacian.Domain (character χ) (norm_character χ) := ⟨x₂,h₂⟩
  refine ⟨(u + c • v).property, ?_⟩
  change AutomorphicLaplacian.laplacian (character χ) (norm_character χ) (u+c • v) = _
  rw [LinearPMap.map_add, LinearPMap.map_smul]
  exact congrArg₂ (fun x y : CompactQuotientL2.DomainL2 q => x+c • y) ha₁ ha₂

/-- Two literal real original tests give the actual complex channel action. -/
lemma action_of_real_parts (gr gi : ℝ → ℝ)
    (hgr : ContDiff ℝ ∞ gr) (hgi : ContDiff ℝ ∞ gi)
    (hcr : HasCompactSupport gr) (hci : HasCompactSupport gi)
    (g : ℝ → ℂ) (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g)
    (heq : g = (fun r => (gr r:ℂ)) + Complex.I • (fun r => (gi r:ℂ))) :
    ∃ hd : channel χ hχ ((memLp hg hc).toLp g) ∈
        AutomorphicLaplacian.Domain (character χ) (norm_character χ),
      AutomorphicLaplacian.laplacian (character χ) (norm_character χ)
        ⟨channel χ hχ ((memLp hg hc).toLp g), hd⟩ =
          channel χ hχ ((op_memLp hg hc).toLp (op g)) := by
  let u : ℝ → ℂ := fun r => (gr r:ℂ)
  let v : ℝ → ℂ := fun r => (gi r:ℂ)
  have hu : ContDiff ℝ ∞ u := Complex.ofRealCLM.contDiff.comp hgr
  have hv : ContDiff ℝ ∞ v := Complex.ofRealCLM.contDiff.comp hgi
  have hcu : HasCompactSupport u := hcr.comp_left (g := fun x : ℝ => (x:ℂ)) (by simp)
  have hcv : HasCompactSupport v := hci.comp_left (g := fun x : ℝ => (x:ℂ)) (by simp)
  have he : g = u + Complex.I • v := heq
  have heop : op g = op u + Complex.I • op v := by
    have hvI : ContDiff ℝ ∞ (Complex.I • v) := hv.const_smul Complex.I
    rw [he, op_add (f := u) (g := Complex.I • v) hu hvI, op_smul]
  have hL := toLp_add_smul (memLp hg hc) (memLp hu hcu) (memLp hv hcv) Complex.I he
  have hLO := toLp_add_smul (op_memLp hg hc) (op_memLp hu hcu)
    (op_memLp hv hcv) Complex.I heop
  have hr := OriginalRealLogLaplacian.real_action χ hχ gr hgr hcr
    (memLp hu hcu) (op_memLp hu hcu)
  have hi := OriginalRealLogLaplacian.real_action χ hχ gi hgi hci
    (memLp hv hcv) (op_memLp hv hcv)
  have hh := graph_add_smul χ Complex.I hr hi
  have hxin : channel χ hχ ((memLp hg hc).toLp g) =
      channel χ hχ ((memLp hu hcu).toLp u) +
        Complex.I • channel χ hχ ((memLp hv hcv).toLp v) := by
    rw [hL, map_add, map_smul]
  have hxout : channel χ hχ ((op_memLp hg hc).toLp (op g)) =
      channel χ hχ ((op_memLp hu hcu).toLp (op u)) +
        Complex.I • channel χ hχ ((op_memLp hv hcv).toLp (op v)) := by
    rw [hLO, map_add, map_smul]
  rw [hxin, hxout]
  exact hh

/-- The actual original unbounded Laplacian acts as -d²+1/4 on every complex smooth compact
logarithmic test. There is no domain, representation, or spectral-core assumption. -/
theorem action (g : ℝ → ℂ) (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g) :
    ∃ hd : channel χ hχ ((memLp hg hc).toLp g) ∈
        AutomorphicLaplacian.Domain (character χ) (norm_character χ),
      AutomorphicLaplacian.laplacian (character χ) (norm_character χ)
        ⟨channel χ hχ ((memLp hg hc).toLp g), hd⟩ =
          channel χ hχ ((op_memLp hg hc).toLp (op g)) := by
  have hgr : ContDiff ℝ ∞ (fun r => (g r).re) := Complex.reCLM.contDiff.comp hg
  have hgi : ContDiff ℝ ∞ (fun r => (g r).im) := Complex.imCLM.contDiff.comp hg
  have hcr : HasCompactSupport (fun r => (g r).re) := hc.comp_left (g := Complex.re) (by simp)
  have hci : HasCompactSupport (fun r => (g r).im) := hc.comp_left (g := Complex.im) (by simp)
  apply action_of_real_parts χ hχ _ _ hgr hgi hcr hci g hg hc
  funext r
  change g r = ((g r).re:ℂ) + Complex.I * ((g r).im:ℂ)
  rw [mul_comm]
  exact (Complex.re_add_im (g r)).symm

end DirichletWeylBound.OriginalLogTestLaplacian
