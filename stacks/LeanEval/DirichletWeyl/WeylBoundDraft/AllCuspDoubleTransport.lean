module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AllCuspRightPeriodization

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.AllCuspDoubleTransport
open Complex MeasureTheory AllCuspLogPackets AllCuspKernelTerms AllCuspStabilizer
open AllCuspLeftPeriodization AllCuspRightPeriodization AllCuspLogKernel HyperbolicQuotient
open AllCuspNormalizedMatrix AllCuspOrbitTransport AllCuspKernelSplit
variable {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)

/-- The true two-sided integral cusp-translation orbit of a transporter. -/
def translated (i j : SingularCusp χ) (a : effectiveGamma0 q) (p : ℤ × ℤ) : effectiveGamma0 q :=
  translation χ j p.2*a*translation χ i p.1

/-- Off transport remains off under both genuine cusp stabilizers. -/
lemma translated_off (i j : SingularCusp χ) (a : effectiveGamma0 q) (ha : ¬Linked χ i j a)
    (p : ℤ × ℤ) : ¬Linked χ i j (translated χ i j a p) := by
  intro h
  rcases (linked_iff χ i j _).mp h with ⟨hij,hm⟩
  subst j
  have ht := (stabilizer χ i).mul_mem ((stabilizer χ i).inv_mem (translation_mem χ i p.2))
    ((stabilizer χ i).mul_mem hm ((stabilizer χ i).inv_mem (translation_mem χ i p.1)))
  have he : (translation χ i p.2)⁻¹*(translated χ i i a p*(translation χ i p.1)⁻¹)=a := by
    unfold translated
    group
  rw [he] at ht
  exact ha ((linked_iff χ i i a).mpr ⟨rfl,ht⟩)

/-- There is no stabilizer multiplicity on an off-cusp double orbit. -/
theorem translated_injective (i j : SingularCusp χ) (b : CongruenceSubgroup.Gamma0 q)
    (hb : ¬Linked χ i j (gamma0Projection q b)) :
    Function.Injective (translated χ i j (gamma0Projection q b)) := by
  intro p s h
  have hi (x : ℝ) := congrArg (fun a => (transition χ i j a x 0).im) h
  have h0 := hi 0
  have h1 := hi 1
  simp only [translated,mul_assoc,transition_left,UpperHalfPlane.vadd_im,transition_right,
    transition_im,Real.exp_zero,mul_one,zero_add] at h0 h1
  simp only [one_div, inv_inj] at h0 h1
  have hc := lowerLeft_ne_zero χ i j b hb
  have hm : (p.1:ℝ)=(s.1:ℝ) := by
    have he : (matrix χ i j b 1 0)^2*((p.1:ℝ)-(s.1:ℝ))=0 := by nlinarith [h0,h1]
    exact sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left (pow_ne_zero 2 hc))
  have hm' : p.1=s.1 := by exact_mod_cast hm
  have hn' : p.2=s.2 := by
    unfold translated at h
    rw [hm'] at h
    exact translation_injective χ j (mul_right_cancel (mul_right_cancel h))
  exact Prod.ext hm' hn'

lemma summable_translated (i j : SingularCusp χ) (g : AllCuspComplexLogPackets.Test)
    (b : CongruenceSubgroup.Gamma0 q) (hb : ¬Linked χ i j (gamma0Projection q b)) (r : ℝ) :
    Summable (fun p : ℤ × ℤ => horizontalTerm χ i j g (translated χ i j (gamma0Projection q b) p) r) :=
  (summable_horizontal χ i j g r).comp_injective (translated_injective χ i j b hb)

/-- Actual absolutely summable two-sided group subseries, with no central factor of two. -/
theorem translated_sum (i j : SingularCusp χ) (g : AllCuspComplexLogPackets.Test)
    (b : CongruenceSubgroup.Gamma0 q) (hb : ¬Linked χ i j (gamma0Projection q b)) (r : ℝ) :
    (∑' p : ℤ × ℤ, horizontalTerm χ i j g (translated χ i j (gamma0Projection q b) p) r) =
      EffectiveNebentypus.character χ (gamma0Projection q b) *
        OffCuspScalarKernel.kernel g.val (matrix χ i j b 1 0) r := by
  rw [(summable_translated χ i j g b hb r).tsum_prod]
  simpa only [translated,leftHorizontal,mul_assoc] using double_sum_eq χ i j g b hb r

end DirichletWeylBound.AllCuspDoubleTransport
