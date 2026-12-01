module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AllCuspLeftPeriodization
public import LeanEval.DirichletWeyl.WeylBoundDraft.AllCuspKernelSplit

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.AllCuspRightPeriodization
open Complex MeasureTheory AllCuspLogPackets AllCuspKernelTerms AllCuspStabilizer
open AllCuspLeftPeriodization AllCuspLogKernel HyperbolicQuotient EffectiveNebentypus CuspScaling
open scoped ComplexConjugate
variable {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)

lemma point_right (i : SingularCusp χ) (n : ℤ) (x r : ℝ) :
    translation χ i n • point χ i x r=point χ i (x+n) r := by
  apply (MulAction.injective (scaling q (RationalCuspAtlas.matrix i.val))⁻¹)
  change transition χ i i (translation χ i n) x r = _
  rw [transition_translation]
  simp only [point,inv_smul_smul]

lemma transition_right (i j : SingularCusp χ) (a : effectiveGamma0 q) (n : ℤ) (x r : ℝ) :
    transition χ i j (a*translation χ i n) x r=transition χ i j a (x+n) r := by
  simp only [transition,mul_smul,point_right]

lemma uncut_right (i j : SingularCusp χ) (g : AllCuspComplexLogPackets.Test)
    (a : effectiveGamma0 q) (n : ℤ) (x r : ℝ) :
    uncut χ i j g (a*translation χ i n) x r=uncut χ i j g a (x+n) r := by
  simp only [uncut,transition_right,map_mul,character_translation,mul_one]

lemma integrable_uncut (i j : SingularCusp χ) (g : AllCuspComplexLogPackets.Test)
    (b : CongruenceSubgroup.Gamma0 q)
    (hb : ¬AllCuspOrbitTransport.Linked χ i j (gamma0Projection q b)) (r : ℝ) :
    Integrable (fun x : ℝ => conj (uncut χ i j g (gamma0Projection q b) x r)) := by
  obtain ⟨a,z,hs⟩ := LogarithmicTestProfiles.compact_bounds g.property.2
  have h := (OffCuspScalarKernel.integrable_fullLine g.val g.property.1.continuous hs
    (AllCuspNormalizedMatrix.lowerLeft_ne_zero χ i j b hb)
    (AllCuspNormalizedMatrix.matrix χ i j b 1 1) r).const_mul (character χ (gamma0Projection q b))
  apply h.congr
  filter_upwards [] with x
  simp only [uncut,map_mul,Complex.inv_eq_conj (norm_character χ _),conj_conj,Complex.conj_ofReal,
    AllCuspNormalizedMatrix.transition_im,OffCuspScalarKernel.height]
  ring

/-- The actual left-stabilizer subseries of horizontal Poincare terms. -/
def leftHorizontal (i j : SingularCusp χ) (g : AllCuspComplexLogPackets.Test)
    (a : effectiveGamma0 q) (r : ℝ) : ℂ :=
  ∑' n : ℤ, horizontalTerm χ i j g (translation χ j n*a) r

lemma leftHorizontal_eq (i j : SingularCusp χ) (g : AllCuspComplexLogPackets.Test)
    (a : effectiveGamma0 q) (r : ℝ) : leftHorizontal χ i j g a r =
      (Real.exp (-r/2):ℂ) * ∫ x in (0:ℝ)..1, conj (uncut χ i j g a x r) := by
  let f := fun n : ℤ => translation χ j n*a
  have hf : Function.Injective f := fun n m h => translation_injective χ j (mul_right_cancel h)
  let e := Equiv.ofInjective f hf
  have h := AllCuspKernelSplit.restricted_horizontal χ i j g (Set.range f) r
  rw [← e.tsum_eq (fun v => horizontalTerm χ i j g v.val r)] at h
  change leftHorizontal χ i j g a r = _ at h
  rw [h]
  congr 1
  apply intervalIntegral.integral_congr
  intro x hx
  dsimp only
  congr 1
  rw [← e.tsum_eq (fun v => term χ i j g v.val x r)]
  exact left_sum χ i j g a x r

/-- Both genuine stabilizer sums evaluate to the reflected scalar kernel, with exact rho. -/
theorem double_sum_eq (i j : SingularCusp χ) (g : AllCuspComplexLogPackets.Test)
    (b : CongruenceSubgroup.Gamma0 q)
    (hb : ¬AllCuspOrbitTransport.Linked χ i j (gamma0Projection q b)) (r : ℝ) :
    (∑' m : ℤ, leftHorizontal χ i j g (gamma0Projection q b*translation χ i m) r) =
      character χ (gamma0Projection q b) *
        OffCuspScalarKernel.kernel g.val (AllCuspNormalizedMatrix.matrix χ i j b 1 0) r := by
  simp_rw [leftHorizontal_eq,uncut_right]
  rw [tsum_mul_left,(integrable_uncut χ i j g b hb r).hasSum_intervalIntegral_comp_add_int.tsum_eq]
  exact fullLine_eq χ i j g b hb r

end DirichletWeylBound.AllCuspRightPeriodization
