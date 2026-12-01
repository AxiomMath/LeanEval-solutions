module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AllCuspDoubleCosetKernel
public import LeanEval.DirichletWeyl.WeylBoundDraft.AllCuspPacketGram

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.AllCuspReflectedKernel
open Complex MeasureTheory AllCuspLogPackets AllCuspDoubleCosetKernel AllCuspKernelSplit
open AllCuspPacketGram AllCuspComplexLogPackets
variable {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)

/-- The genuine translated compact logarithmic test, with its full smoothness and support. -/
def translate (g : Test) (τ : ℝ) : Test :=
  ⟨fun s => g.val (s-τ),g.property.1.comp (contDiff_id.sub contDiff_const),
    g.property.2.comp_homeomorph (Homeomorph.subRight τ)⟩

lemma translate_apply (g : Test) (τ s : ℝ) : (translate g τ).val s=g.val (s-τ) := rfl

/-- Actual log-translation covariance of the entire off-cusp kernel has the reflected sign. -/
theorem offKernel_translate (i j : SingularCusp χ) (g : Test) (r τ : ℝ) :
    offKernel χ i j (translate g τ) r=offKernel χ i j g (r+τ) := by
  rw [offKernel_eq,offKernel_eq]
  apply tsum_congr
  intro d
  unfold classKernel
  rw [show (translate g τ).val=(fun s=>g.val (s-τ)) from rfl,
    OffCuspScalarKernel.kernel_translate]

/-- Opposite shifts preserve the actual off Gram; its dependence is Hankel, not convolution. -/
theorem offGram_opposite_translate (i j : SingularCusp χ) (g h : Test) (τ : ℝ) :
    offGram χ i j (translate g τ) (translate h (-τ))=offGram χ i j g h := by
  unfold offGram
  simp only [translate_apply,sub_neg_eq_add,offKernel_translate]
  exact integral_add_right_eq_self (fun r=>h.val r*offKernel χ j i g r) τ

/-- Covariance with a single input shift gives the same opposite shift in the other input. -/
theorem offGram_translate_left (i j : SingularCusp χ) (g h : Test) (τ : ℝ) :
    offGram χ i j (translate g τ) h=offGram χ i j g (translate h τ) := by
  unfold offGram
  simp only [offKernel_translate,translate_apply]
  have he := integral_add_right_eq_self (μ := (volume : Measure ℝ)) (fun r=>h.val (r-τ)*offKernel χ j i g r) τ
  simpa only [add_sub_cancel_right] using he

end DirichletWeylBound.AllCuspReflectedKernel
