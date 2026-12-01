module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AllCuspThresholdGerm

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.AllCuspPatchedKernel
open Classical Complex MeasureTheory Filter Set Topology
open AllCuspLogPackets AllCuspComplexLogPackets AllCuspMeromorphicPacket AllCuspThresholdGerm
variable {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)

/-- Fill the removable threshold using its genuine analytic extension value. -/
def patched (i j : SingularCusp χ) (g h : Test) : ℂ → ℂ :=
  Function.update (kernel χ i j g h) (1/2) (kernelExtension χ i j g h (1/2))

lemma patched_eq (i j : SingularCusp χ) (g h : Test) {s : ℂ} (hs : s ≠ 1/2) :
    patched χ i j g h s=kernel χ i j g h s := Function.update_of_ne hs _ _

lemma analyticAt_half (i j : SingularCusp χ) (g h : Test) :
    AnalyticAt ℂ (patched χ i j g h) (1/2:ℂ) := by
  have he : patched χ i j g h =ᶠ[𝓝[≠] (1/2:ℂ)] kernelExtension χ i j g h :=
    (Function.update_eventuallyEq_nhdsNE _ _ _ _).trans (kernel_germ χ i j g h)
  have hn := eventuallyEq_nhds_of_eventuallyEq_nhdsNE he (by simp [patched])
  exact (analyticAt_kernelExtension χ i j g h).congr hn.symm

/-- The filled actual kernel is analytic across the entire closed critical half-plane except at one. -/
lemma analyticAt_patched (i j : SingularCusp χ) (g h : Test) {s : ℂ}
    (hs : 1/2≤s.re) (hs1 : s ≠ 1) : AnalyticAt ℂ (patched χ i j g h) s := by
  by_cases hhalf : s=1/2
  · rw [hhalf]
    exact analyticAt_half χ i j g h
  · apply (AllCuspScatteringRegularity.analyticAt_kernel χ i j g h hs hhalf hs1).congr
    filter_upwards [isOpen_ne.mem_nhds hhalf] with z hz
    exact (patched_eq χ i j g h hz).symm

/-- The removable-point repair changes no vertical integral, including the critical line. -/
lemma line_ae (i j : SingularCusp χ) (g h : Test) (σ : ℝ) :
    (fun t : ℝ=>patched χ i j g h ((σ:ℂ)+I*(t:ℂ))) =ᵐ[volume]
      (fun t : ℝ=>kernel χ i j g h ((σ:ℂ)+I*(t:ℂ))) := by
  filter_upwards [volume.ae_ne (0:ℝ)] with t ht
  apply patched_eq
  intro he
  exact ht (by simpa using congrArg Complex.im he)

lemma integral_line_eq (i j : SingularCusp χ) (g h : Test) (σ : ℝ) :
    (∫ t : ℝ,patched χ i j g h ((σ:ℂ)+I*(t:ℂ)))=
      ∫ t : ℝ,kernel χ i j g h ((σ:ℂ)+I*(t:ℂ)) :=
  integral_congr_ae (line_ae χ i j g h σ)

end DirichletWeylBound.AllCuspPatchedKernel
