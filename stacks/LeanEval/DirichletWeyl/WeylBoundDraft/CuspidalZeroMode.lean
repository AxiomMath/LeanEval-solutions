module

public import LeanEval.DirichletWeyl.WeylBoundDraft.CuspSliceAE
public import LeanEval.DirichletWeyl.WeylBoundDraft.CuspTailEnergy
public import LeanEval.DirichletWeyl.WeylBoundDraft.CuspHorizontalPoincare
public import LeanEval.DirichletWeyl.WeylBoundDraft.CuspNebentypus
public import LeanEval.DirichletWeyl.WeylBoundDraft.RationalCuspAtlas
public import LeanEval.DirichletWeyl.WeylBoundDraft.EquivariantDomainL2
public import LeanEval.DirichletWeyl.WeylBoundDraft.EffectiveNebentypus
public import LeanEval.DirichletWeyl.WeylBoundDraft.CompactQuotientL2

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.CuspidalZeroMode
open MeasureTheory CuspSliceAE CuspTailEnergy CuspHorizontalPoincare CuspNebentypus
open RationalCuspAtlas HyperbolicQuotient CompactQuotientL2 EquivariantDomainL2 EffectiveNebentypus
open scoped ENNReal
variable {q : ℕ} [NeZero q]

/-- Actual horizontal means vanish at almost every positive height at every singular cusp.
Integrability is part of the predicate, so the total integral cannot mask an undefined mean. -/
def AEZeroMode (χ : DirichletCharacter ℂ q) (F : UpperHalfPlane → ℂ) : Prop :=
  ∀ i : Orbits q, Singular χ (matrix i) → ∀ᵐ y ∂volume.restrict (Set.Ioi (0:ℝ)),
    IntegrableOn (slice (q := q) F (matrix i) y) (Set.Ico (0:ℝ) 1) ∧
    (∫ x in Set.Ico (0:ℝ) 1, slice (q := q) F (matrix i) y x) = 0

theorem aeZeroMode_congr (χ : DirichletCharacter ℂ q) {F G : UpperHalfPlane → ℂ}
    (hF : Measurable F) (hG : Measurable G) (h : F =ᵐ[volume] G) :
    AEZeroMode χ F ↔ AEZeroMode χ G := by
  constructor
  · intro hf i hi
    filter_upwards [hf i hi,means_ae (q := q) hF hG h (matrix i)] with y hy he
    exact ⟨he.1.mp hy.1,he.2.symm.trans hy.2⟩
  · intro hg i hi
    filter_upwards [hg i hi,means_ae (q := q) hF hG h (matrix i)] with y hy he
    exact ⟨he.1.mpr hy.1,he.2.trans hy.2⟩

theorem aeZeroMode_zero (χ : DirichletCharacter ℂ q) : AEZeroMode χ (0 : UpperHalfPlane → ℂ) := by
  intro i _
  filter_upwards [] with y
  change IntegrableOn (fun _ : ℝ => (0:ℂ)) (Set.Ico (0:ℝ) 1) ∧ (∫ x in Set.Ico (0:ℝ) 1, (0:ℂ)) = 0
  exact ⟨integrableOn_zero,by simp⟩

theorem aeZeroMode_add (χ : DirichletCharacter ℂ q) {F G : UpperHalfPlane → ℂ}
    (hF : AEZeroMode χ F) (hG : AEZeroMode χ G) : AEZeroMode χ (F+G) := by
  intro i hi
  filter_upwards [hF i hi,hG i hi] with y hf hg
  have he : slice (q := q) (F+G) (matrix i) y = slice F (matrix i) y + slice G (matrix i) y := rfl
  rw [he]
  refine ⟨hf.1.add hg.1,?_⟩
  simp only [Pi.add_apply]
  rw [integral_add hf.1 hg.1,hf.2,hg.2,add_zero]

theorem aeZeroMode_smul (χ : DirichletCharacter ℂ q) (c : ℂ) {F : UpperHalfPlane → ℂ}
    (hF : AEZeroMode χ F) : AEZeroMode χ (c • F) := by
  intro i hi
  filter_upwards [hF i hi] with y hf
  have he : slice (q := q) (c • F) (matrix i) y = c • slice F (matrix i) y := rfl
  rw [he]
  refine ⟨hf.1.smul c,?_⟩
  simp only [Pi.smul_apply]
  rw [integral_smul,hf.2,smul_zero]

/-- The original exact equivariant representative used only through proved a.e. identities. -/
def representative (χ : DirichletCharacter ℂ q) (f : DomainL2 q) : UpperHalfPlane → ℂ :=
  extension (character χ) f

omit [NeZero q] in
theorem measurable_representative (χ : DirichletCharacter ℂ q) (f : DomainL2 q) :
    Measurable (representative χ f) := measurable_extension _ (Lp.stronglyMeasurable f).measurable

omit [NeZero q] in
theorem representative_automorphic (χ : DirichletCharacter ℂ q) (f : DomainL2 q)
    (g : effectiveGamma0 q) (z : UpperHalfPlane) :
    representative χ f (g • z) = character χ g * representative χ f z := extension_smul _ _ _ _

omit [NeZero q] in
theorem representative_ae_domain (χ : DirichletCharacter ℂ q) (f : DomainL2 q) :
    representative χ f =ᵐ[volume.restrict (gamma0Domain q)] f := extension_ae_domain _ _

omit [NeZero q] in
theorem representative_add (χ : DirichletCharacter ℂ q) (f g : DomainL2 q) :
    representative χ (f+g) =ᵐ[volume] representative χ f + representative χ g := by
  apply (ae_domain_iff (character χ) (representative_automorphic χ (f+g)) (fun a z => by
    simp only [Pi.add_apply,representative_automorphic,mul_add])).mp
  filter_upwards [representative_ae_domain χ (f+g),representative_ae_domain χ f,
    representative_ae_domain χ g,Lp.coeFn_add f g] with z hfg hf hg hsum
  simpa only [Pi.add_apply,hfg,hf,hg] using hsum

omit [NeZero q] in
theorem representative_smul (χ : DirichletCharacter ℂ q) (c : ℂ) (f : DomainL2 q) :
    representative χ (c • f) =ᵐ[volume] c • representative χ f := by
  apply (ae_domain_iff (character χ) (representative_automorphic χ (c • f)) (fun a z => by
    simp only [Pi.smul_apply,smul_eq_mul,representative_automorphic]
    ring)).mp
  filter_upwards [representative_ae_domain χ (c • f),representative_ae_domain χ f,Lp.coeFn_smul c f]
    with z hcf hf hsmul
  simpa only [Pi.smul_apply,hcf,hf] using hsmul

omit [NeZero q] in
theorem representative_zero (χ : DirichletCharacter ℂ q) :
    representative χ 0 =ᵐ[volume] (0 : UpperHalfPlane → ℂ) := by
  apply (ae_domain_iff (character χ) (representative_automorphic χ 0) (by intros; simp)).mp
  filter_upwards [representative_ae_domain χ 0,Lp.coeFn_zero (E := ℂ) (p := (2:ℝ≥0∞))
    (μ := volume.restrict (gamma0Domain q))] with z hz hzero
  exact hz.trans hzero

/-- The precise all-positive-height cuspidal zero-mode submodule of the original quotient L² space. -/
def zeroModeSubmodule (χ : DirichletCharacter ℂ q) : Submodule ℂ (DomainL2 q) where
  carrier := {f | AEZeroMode χ (representative χ f)}
  zero_mem' := (aeZeroMode_congr χ (measurable_representative χ 0) measurable_zero
    (representative_zero χ)).mpr (aeZeroMode_zero χ)
  add_mem' := by
    intro f g hf hg
    exact (aeZeroMode_congr χ (measurable_representative χ (f+g))
      ((measurable_representative χ f).add (measurable_representative χ g))
      (representative_add χ f g)).mpr (aeZeroMode_add χ hf hg)
  smul_mem' := by
    intro c f hf
    exact (aeZeroMode_congr χ (measurable_representative χ (c • f))
      (measurable_const.smul (measurable_representative χ f))
      (representative_smul χ c f)).mpr (aeZeroMode_smul χ c hf)

/-- Membership is independent of any genuine measurable equivariant representative. -/
theorem mem_iff_representative (χ : DirichletCharacter ℂ q) (F : UpperHalfPlane → ℂ)
    (hFm : Measurable F)
    (hFA : ∀ g : effectiveGamma0 q, ∀ z, F (g • z) = character χ g * F z)
    (hFL : MemLp F 2 (volume.restrict (gamma0Domain q))) :
    hFL.toLp F ∈ zeroModeSubmodule χ ↔ AEZeroMode χ F := by
  apply aeZeroMode_congr χ (measurable_representative χ _) hFm
  apply (ae_domain_iff (character χ) (representative_automorphic χ _) hFA).mp
  exact (representative_ae_domain χ _).trans hFL.coeFn_toLp

/-- The actual smooth zero-mean condition implies the a.e. integrable zero-mode condition. -/
theorem smooth_zeroMode (χ : DirichletCharacter ℂ q) (F : UpperHalfPlane → ℂ)
    (hm : ZeroMode χ F)
    (hs : ∀ i : Orbits q, ∀ y > (0:ℝ), ContDiff ℝ 1 (slice (q := q) F (matrix i) y)) :
    AEZeroMode χ F := by
  intro i hi
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
  refine ⟨((hs i y hy).continuous.continuousOn.integrableOn_Icc).mono_set Set.Ico_subset_Icc_self,?_⟩
  rw [integral_Ico_eq_integral_Ioc,← intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 1),slice_eq_line F (matrix i) y hy]
  exact hm i hi y hy

end DirichletWeylBound.CuspidalZeroMode
