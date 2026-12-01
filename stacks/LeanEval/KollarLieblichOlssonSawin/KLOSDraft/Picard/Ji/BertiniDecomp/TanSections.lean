module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.Ji.BertiniDecomp.Tangent
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.Jouanolou.Pencil
public import StacksFrontier.AlgebraicGeometry.AmpleFiniteAffineNonvanishing.Basic

set_option maxSynthPendingDepth 3

/-!
# Products of sections of tensor powers of `L₀` and their germs (helper for `tan_imageDimGE`, `tan_codimTwo`)

The multiplication `secMul : Γ(L^a) × Γ(L^b) → Γ(L^{a+b})` (a copy of `KLOS.Link.LP.secMul`, built
from the graded section ring of Stacks), the submodules `jetSub f L x i = {s : s_x ∈ 𝔪ₓⁱ Lₓ}`, and the
interface facts on products used by Ji's Lemma 2.13 (germs in `𝔪ⁱ`, zero loci, ratios in `K(X)`).
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite Stacks.Ample KLOS.Bertini
  KLOS.LeanEvalDefs

universe u

namespace KLOS.Ji.Tan

attribute [local instance] Stacks.SheafOfModules.monoidalCategoryPresheafOfModules
  Stacks.SheafOfModules.symmetricCategoryPresheafOfModules
  Stacks.SheafInternalHom.isMonoidal_localIso
  Stacks.SheafInternalHom.isLocalization_sheafify Stacks.SheafInternalHom.monoidalCategory
  Stacks.SheafInternalHom.sheafifyMonoidal Stacks.SheafInternalHom.braidedCategory
  Stacks.SheafInternalHom.schemeMonoidalCategory
  Stacks.SectionRingGeometric.schemeBraidedCategory
  Stacks.SectionRingGeometric.schemePreadditive
  Stacks.SectionRingGeometric.schemeTensorRightAdditive

variable {X : Scheme.{u}} (L : X.Modules) [IsInvertibleModule X L]

/-- The identification `natTensorPow L n = L^{⊗ n}`. -/
def natPowIso (n : ℕ) :
    (Stacks.TensorPowers.natTensorPow L n : X.Modules) ≅ tensorPowModule X L (n : ℤ) :=
  eqToIso (C := X.Modules) (Stacks.SectionRingGeometric.natTensorPow_eq_tensorPow
      (Stacks.SheafInternalHom.isSheaf_structureRingPresheaf X) L n)

/-- Degree-`n` elements of the section ring as honest global sections of `L^{⊗ n}`. -/
def toSec {n : ℕ} (a : Stacks.GradedSections.powSections L n) :
    Γ(tensorPowModule X L (n : ℤ), ⊤) :=
  (natPowIso L n).hom.app ⊤ (Stacks.SectionProduct.globalSection X _ a)

theorem toSec_surjective (n : ℕ) : Function.Surjective (toSec (X := X) (n := n) L) := by
  intro s
  obtain ⟨a, ha⟩ := (Stacks.SectionRingGeometric.schemeGlobalSectionsAddEquiv X
    (Stacks.TensorPowers.natTensorPow L n)).surjective ((natPowIso L n).inv.app ⊤ s)
  refine ⟨a, ?_⟩
  unfold toSec
  have : Stacks.SectionProduct.globalSection X _ a = (natPowIso L n).inv.app ⊤ s := ha
  rw [this]
  have h : (natPowIso L n).inv.app ⊤ ≫ (natPowIso L n).hom.app ⊤ = 𝟙 _ := by
    rw [← Scheme.Modules.Hom.comp_app, (natPowIso L n).inv_hom_id]; rfl
  rw [← ConcreteCategory.comp_apply, h, ConcreteCategory.id_apply]

/-- The product of global sections of tensor powers. -/
def secMul {a b : ℕ} (s : Γ(tensorPowModule X L (a : ℤ), ⊤))
    (t : Γ(tensorPowModule X L (b : ℤ), ⊤)) : Γ(tensorPowModule X L ((a + b : ℕ) : ℤ), ⊤) :=
  toSec L (Stacks.GradedSections.mul
    (Classical.choose (toSec_surjective L a s)) (Classical.choose (toSec_surjective L b t)))

open Stacks.ModuleStalk in
/-- The submodule `𝔪ₓⁱ · Lₓ` of the stalk of `L` at `x`. -/
def maxPowSmul {X : Scheme.{u}} (L : X.Modules) (x : X) (i : ℕ) :
    Submodule (X.presheaf.stalk x) (TopCat.Presheaf.stalk (C := Ab.{u}) L.presheaf x) :=
  IsLocalRing.maximalIdeal (X.presheaf.stalk x) ^ i • ⊤

theorem maxPowSmul_two {X : Scheme.{u}} (L : X.Modules) (x : X) :
    maxPowSmul L x 2 = KLOS.Ji.maxSqSmul L x := rfl

theorem maxPowSmul_mono {X : Scheme.{u}} (L : X.Modules) (x : X) {i j : ℕ} (h : i ≤ j) :
    maxPowSmul L x j ≤ maxPowSmul L x i :=
  Submodule.smul_mono_left (Ideal.pow_le_pow_right h)

section Lin

variable {k : Type u} [Field k] {f : X ⟶ Spec (.of k)}

/-- The linear system `{s : s_x ∈ 𝔪ₓⁱ Lₓ}` (for `i = 2` this is `tanSub`). -/
def jetSub (f : X ⟶ Spec (.of k)) (L : X.Modules) (x : X) (i : ℕ) : KLOS.Bertini.LinSys f L where
  carrier := {s | (L.presheaf.Γgerm x).hom (s : Γ(L, ⊤)) ∈ maxPowSmul L x i}
  add_mem' {a b} ha hb := by
    have : (L.presheaf.Γgerm x).hom ((a + b : Stacks.Bertini.globalSections k f L) : Γ(L, ⊤)) =
        (L.presheaf.Γgerm x).hom (a : Γ(L, ⊤)) + (L.presheaf.Γgerm x).hom (b : Γ(L, ⊤)) :=
      map_add _ _ _
    simp only [Set.mem_setOf_eq] at ha hb ⊢
    rw [this]
    exact Submodule.add_mem _ ha hb
  zero_mem' := by
    show (L.presheaf.Γgerm x).hom (0 : Γ(L, ⊤)) ∈ maxPowSmul L x i
    rw [map_zero]; exact Submodule.zero_mem _
  smul_mem' c v hv := by
    have : (L.presheaf.Γgerm x).hom ((c • v : Stacks.Bertini.globalSections k f L) : Γ(L, ⊤)) =
        (X.presheaf.Γgerm x).hom (Stacks.Bertini.baseRingHom k f c) •
          (L.presheaf.Γgerm x).hom (v : Γ(L, ⊤)) :=
      Stacks.ModuleStalk.Γgerm_smul L x _ _
    simp only [Set.mem_setOf_eq] at hv ⊢
    rw [this]
    exact Submodule.smul_mem _ _ hv

theorem tanSub_eq_jetSub (L : X.Modules) (x : X) : KLOS.Ji.tanSub f L x = jetSub f L x 2 := rfl

end Lin

section Prod

/-- The stalk at `x` of `L^{⊗ m}`. -/
abbrev tstalk (L : X.Modules) [IsInvertibleModule X L] (m : ℕ) (x : X) : Type u :=
  TopCat.Presheaf.stalk (C := Ab.{u}) (tensorPowModule X L (m : ℤ)).presheaf x

/-- The germ at `x` of a global section of `L^{⊗ m}`. -/
abbrev tgerm (L : X.Modules) [IsInvertibleModule X L] (m : ℕ) (x : X)
    (s : Γ(tensorPowModule X L (m : ℤ), ⊤)) : tstalk L m x :=
  ((tensorPowModule X L (m : ℤ)).presheaf.Γgerm x).hom s

open Stacks.ModuleStalk

variable {L}

end Prod

end KLOS.Ji.Tan

end
