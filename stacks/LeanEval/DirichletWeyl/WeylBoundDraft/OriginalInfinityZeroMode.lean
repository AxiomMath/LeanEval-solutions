module

public import LeanEval.DirichletWeyl.WeylBoundDraft.OriginalAllCuspZeroMode
public import LeanEval.DirichletWeyl.WeylBoundDraft.CuspFourierMode

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.OriginalInfinityZeroMode
open Complex MeasureTheory CompactQuotientL2 CuspidalZeroMode
open KloostermanCosets CuspNebentypus CuspTailEnergy CuspScaling CuspWidthArithmetic
variable {q : ℕ} [NeZero q]

/-- Infinity is a genuine singular cusp for the actual squared nebentypus. -/
theorem singular_one (χ : DirichletCharacter ℂ q) : Singular χ (1:SL2) := by
  apply (singular_iff χ 1).mpr
  rw [multiplier_formula]
  simp

/-- The actual original Fourier zero mode vanishes at every integral singular cusp. -/
theorem mode_zero (χ : DirichletCharacter ℂ q) (f : DomainL2 q)
    (hf : f ∈ CuspidalZeroModeClosed.closedSubmodule χ) (σ : SL2) (hs : Singular χ σ) :
    CuspFourierMode.mode χ f σ 0 =ᵐ[volume.restrict (Set.Ioi (0:ℝ))] 0 := by
  filter_upwards [OriginalAllCuspZeroMode.original χ f hf σ hs] with y hy
  change CuspFourierMode.mode χ f σ 0 y = 0
  unfold CuspFourierMode.mode CuspFourierMode.weightedPull
  simp only [neg_zero,CuspFourierPhase.phase,CuspFourierPhase.frequency,Int.cast_zero,mul_zero,zero_mul,Complex.exp_zero,one_mul]
  exact hy.2

/-- Exact infinity Fourier zero-mode API for orthogonality of the genuine Eisenstein channel. -/
theorem mode_one_zero (χ : DirichletCharacter ℂ q) (f : DomainL2 q)
    (hf : f ∈ CuspidalZeroModeClosed.closedSubmodule χ) :
    CuspFourierMode.mode χ f 1 0 =ᵐ[volume.restrict (Set.Ioi (0:ℝ))] 0 :=
  mode_zero χ f hf 1 (singular_one χ)

/-- The literal identity cusp has width one. -/
theorem width_one : width q (1:SL2) = 1 := by
  simpa [width] using Nat.div_self (Nat.pos_of_ne_zero (NeZero.ne q))

/-- Actual normalized scaling at the identity cusp is the identity transformation. -/
theorem scaling_one : scaling q (1:SL2) = 1 := by
  simp only [scaling,map_one,one_mul]
  have hd : dilation q (1:SL2) = 1 := by
    apply Subtype.ext
    ext i j
    fin_cases i <;> fin_cases j <;> simp [dilation,width_one]
  rw [hd,map_one]

/-- Every original cuspidal L² vector has literal unscaled horizontal mean zero AE on positive heights. -/
theorem literal_mean_zero (χ : DirichletCharacter ℂ q) (f : DomainL2 q)
    (hf : f ∈ CuspidalZeroModeClosed.closedSubmodule χ) :
    ∀ᵐ y ∂volume.restrict (Set.Ioi (0:ℝ)),
      IntegrableOn (fun x => representative χ f (UpperHalfPlane.ofComplex (⟨x,y⟩:ℂ))) (Set.Ico (0:ℝ) 1) ∧
      (∫ x in Set.Ico (0:ℝ) 1, representative χ f (UpperHalfPlane.ofComplex (⟨x,y⟩:ℂ))) = 0 := by
  have he (y : ℝ) : slice (q := q) (representative χ f) 1 y =
      fun x => representative χ f (UpperHalfPlane.ofComplex (⟨x,y⟩:ℂ)) := by
    funext x
    simp only [slice,scaling_one,one_smul]
  simpa only [he] using OriginalAllCuspZeroMode.original χ f hf 1 (singular_one χ)

end DirichletWeylBound.OriginalInfinityZeroMode
