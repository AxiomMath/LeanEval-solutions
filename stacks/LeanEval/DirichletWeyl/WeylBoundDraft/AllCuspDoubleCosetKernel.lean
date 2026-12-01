module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AllCuspDoubleCosets

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.AllCuspDoubleCosetKernel
open Complex MeasureTheory AllCuspLogPackets AllCuspDoubleTransport AllCuspDoubleCosets
open AllCuspLogKernel AllCuspKernelSplit HyperbolicQuotient AllCuspNormalizedMatrix
variable {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)

/-- A genuine Gamma0 lift of the selected effective double-coset representative. -/
def lift (i j : SingularCusp χ) (d : Classes χ i j) : CongruenceSubgroup.Gamma0 q :=
  (gamma0Projection_surjective q (representative χ i j d).val).choose

lemma lift_projection (i j : SingularCusp χ) (d : Classes χ i j) :
    gamma0Projection q (lift χ i j d)=(representative χ i j d).val :=
  (gamma0Projection_surjective q (representative χ i j d).val).choose_spec

lemma lift_off (i j : SingularCusp χ) (d : Classes χ i j) :
    ¬AllCuspOrbitTransport.Linked χ i j (gamma0Projection q (lift χ i j d)) := by
  rw [lift_projection]
  exact (representative χ i j d).property

/-- The actual normalized lower-left matrix entry for a double cusp class. -/
def lowerLeft (i j : SingularCusp χ) (d : Classes χ i j) : ℝ := matrix χ i j (lift χ i j d) 1 0

lemma lowerLeft_nonzero (i j : SingularCusp χ) (d : Classes χ i j) : lowerLeft χ i j d ≠ 0 :=
  lowerLeft_ne_zero χ i j (lift χ i j d) (lift_off χ i j d)

/-- The genuine character and reflected integral of one actual double cusp class. -/
def classKernel (i j : SingularCusp χ) (g : AllCuspComplexLogPackets.Test)
    (d : Classes χ i j) (r : ℝ) : ℂ :=
  EffectiveNebentypus.character χ (representative χ i j d).val *
    OffCuspScalarKernel.kernel g.val (lowerLeft χ i j d) r

lemma classKernel_eq (i j : SingularCusp χ) (g : AllCuspComplexLogPackets.Test)
    (d : Classes χ i j) (r : ℝ) :
    classKernel χ i j g d r = ∑' p : ℤ × ℤ,
      horizontalTerm χ i j g (translated χ i j (representative χ i j d).val p) r := by
  simpa only [classKernel,lowerLeft,lift_projection] using
    (translated_sum χ i j g (lift χ i j d) (lift_off χ i j d) r).symm

lemma summable_classKernel (i j : SingularCusp χ) (g : AllCuspComplexLogPackets.Test) (r : ℝ) :
    Summable (fun d : Classes χ i j => classKernel χ i j g d r) := by
  have h := ((summable_horizontal χ i j g r).subtype (fun a => ¬AllCuspOrbitTransport.Linked χ i j a)).comp_injective
    (equivalence χ i j).injective
  have he : Summable (fun v : Classes χ i j × (ℤ × ℤ) =>
      horizontalTerm χ i j g (translated χ i j (representative χ i j v.1).val v.2) r) := h
  simpa only [classKernel_eq] using he.prod

/-- The literal original off-group sum equals the absolutely convergent double-coset kernel. -/
theorem offKernel_eq (i j : SingularCusp χ) (g : AllCuspComplexLogPackets.Test) (r : ℝ) :
    offKernel χ i j g r = ∑' d : Classes χ i j, classKernel χ i j g d r := by
  have h := ((summable_horizontal χ i j g r).subtype (fun a => ¬AllCuspOrbitTransport.Linked χ i j a)).comp_injective
    (equivalence χ i j).injective
  have he : Summable (fun v : Classes χ i j × (ℤ × ℤ) =>
      horizontalTerm χ i j g (translated χ i j (representative χ i j v.1).val v.2) r) := h
  unfold offKernel
  rw [← (equivalence χ i j).tsum_eq]
  change (∑' v : Classes χ i j × (ℤ × ℤ),
    horizontalTerm χ i j g (translated χ i j (representative χ i j v.1).val v.2) r)=_
  rw [he.tsum_prod]
  exact tsum_congr (fun d => (classKernel_eq χ i j g d r).symm)

end DirichletWeylBound.AllCuspDoubleCosetKernel
