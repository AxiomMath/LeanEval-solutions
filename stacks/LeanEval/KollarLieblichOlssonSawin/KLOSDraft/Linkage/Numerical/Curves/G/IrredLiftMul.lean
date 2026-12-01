module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Numerical.Curves.G.IrredLiftCore
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Link.LiftProofs.ZeroLocus
public import StacksFrontier.AlgebraicGeometry.AmpleFromAffineNonvanishing.Basic
public import StacksFrontier.AlgebraicGeometry.Chow.TensorZeroScheme.Branches
public import StacksFrontier.AlgebraicGeometry.CommonDegreeTwist.AffineSectionBasis
public import StacksFrontier.AlgebraicGeometry.Divisors.InvertibleSheafPullback
public import StacksFrontier.AlgebraicGeometry.Divisors.RegularSectionCorrespondence

set_option maxSynthPendingDepth 3

/-!
# Multiplication of sections and the image dimension of a multiple of a system

For a global section `b` of an invertible module `B` not vanishing at the generic point, the map
`s ↦ φ(s ⊗ b)` (`φ : A ⊗ B ≅ C`) carries a system `V_A` of image dimension `≥ r` into any system
`V_C ⊆ Γ(C)` containing the image, which therefore has image dimension `≥ r` as well
(`imageDimGE_of_tensor`): the ratios `s_i / t` are unchanged.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite KLOS.Bertini

universe u

namespace KLOS.GProofs.IrredLift

variable {X : Scheme.{u}}

theorem sectionsOfTop_tensorSection (A B : X.Modules) (a : Γ(A, ⊤)) (b : Γ(B, ⊤)) :
    Stacks.SheafOfModules.sectionsOfTop (Stacks.Divisors.tensorModules A B)
        (Stacks.Divisors.tensorSection A B ⊤ a b) =
      Stacks.SheafOfModules.tensorSections (X := X.toRingedSpace) A B
        (Stacks.SheafOfModules.sectionsOfTop A a) (Stacks.SheafOfModules.sectionsOfTop B b) := by
  apply PresheafOfModules.sections_ext
  intro U
  exact Stacks.Divisors.tensorSection_restrict A B (homOfLE (le_top : U.unop ≤ ⊤)) a b

/-- `X_{a ⊗ b} = X_a ∩ X_b`. -/
theorem nonvanishingLocus_tensorSection (A B : X.Modules) (a : Γ(A, ⊤)) (b : Γ(B, ⊤)) :
    Stacks.Ample.nonvanishingLocus (Stacks.Divisors.tensorModules A B)
        (Stacks.Divisors.tensorSection A B ⊤ a b) =
      Stacks.Ample.nonvanishingLocus A a ∩ Stacks.Ample.nonvanishingLocus B b := by
  ext x
  rw [Set.mem_inter_iff,
    Stacks.AlgebraicGeometry.CommonDegreeTwist.mem_nonvanishingLocus_sectionsOfTop_iff'
      (Stacks.Divisors.tensorModules A B),
    Stacks.AlgebraicGeometry.CommonDegreeTwist.mem_nonvanishingLocus_sectionsOfTop_iff' A,
    Stacks.AlgebraicGeometry.CommonDegreeTwist.mem_nonvanishingLocus_sectionsOfTop_iff' B,
    sectionsOfTop_tensorSection]
  exact Set.ext_iff.1 (Stacks.SheafOfModules.nonvanishingLocus_tensorSections
    (X := X.toRingedSpace) A B (Stacks.SheafOfModules.sectionsOfTop A a)
    (Stacks.SheafOfModules.sectionsOfTop B b)) x

instance isInvertibleModule_tensorModules (A B : X.Modules) [Stacks.Ample.IsInvertibleModule X A]
    [Stacks.Ample.IsInvertibleModule X B] :
    Stacks.Ample.IsInvertibleModule X (Stacks.Divisors.tensorModules A B) :=
  Stacks.SheafOfModules.Invertible.tensorProduct_isInvertible X.presheaf
    (Stacks.SheafInternalHom.isSheaf_structureRingPresheaf X) A B

/-- A tensor of sections nonvanishing at `x` is nonvanishing at `x`. -/
theorem notMem_zeroLocus_tensorSection (A B : X.Modules) [Stacks.Ample.IsInvertibleModule X A]
    [Stacks.Ample.IsInvertibleModule X B] (a : Γ(A, ⊤)) (b : Γ(B, ⊤)) (x : X)
    (ha : x ∉ KLOS.Bertini.zeroLocus A a) (hb : x ∉ KLOS.Bertini.zeroLocus B b) :
    x ∉ KLOS.Bertini.zeroLocus (Stacks.Divisors.tensorModules A B)
      (Stacks.Divisors.tensorSection A B ⊤ a b) := by
  rw [← KLOS.Link.Lift.compl_nonvanishingLocus_eq, nonvanishingLocus_tensorSection]
  rw [← KLOS.Link.Lift.compl_nonvanishingLocus_eq] at ha hb
  simp only [Set.mem_compl_iff, not_not] at ha hb ⊢
  exact ⟨ha, hb⟩

section Transfer

variable {k : Type u} [Field k] {f : X ⟶ Spec (.of k)} [IrreducibleSpace X]

/-- Ratios are unchanged by `s ↦ φ(s ⊗ b)`. -/
theorem ratio_tensor {A B C : X.Modules} (φ : Stacks.Divisors.tensorModules A B ≅ C)
    (b : Γ(B, ⊤)) (U : X.Opens) (g : Γ(X, U)) (t t' : Γ(A, ⊤))
    (h : g • A.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op t =
      A.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op t') :
    g • C.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op
        (Scheme.Modules.Hom.app φ.hom ⊤ (Stacks.Divisors.tensorSection A B ⊤ t b)) =
      C.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op
        (Scheme.Modules.Hom.app φ.hom ⊤ (Stacks.Divisors.tensorSection A B ⊤ t' b)) := by
  have nat : ∀ y : Γ(Stacks.Divisors.tensorModules A B, ⊤),
      C.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op (Scheme.Modules.Hom.app φ.hom ⊤ y) =
        Scheme.Modules.Hom.app φ.hom U
          ((Stacks.Divisors.tensorModules A B).presheaf.map (homOfLE (le_top : U ≤ ⊤)).op y) :=
    fun y => (PresheafOfModules.naturality_apply φ.hom.val (homOfLE (le_top : U ≤ ⊤)).op y).symm
  rw [nat, nat, Stacks.Divisors.tensorSection_restrict, Stacks.Divisors.tensorSection_restrict,
    ← h, ← Scheme.Modules.Hom.app_smul]
  congr 1
  have := (Stacks.Divisors.tensorSectionRight A B U
    (B.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op b)).map_smul
    g (A.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op t)
  rw [Stacks.Divisors.tensorSectionRight_apply, Stacks.Divisors.tensorSectionRight_apply] at this
  exact this.symm

/-- **The ratios do not change under multiplication.** If `φ : A ⊗ B ≅ C`, `b ∈ Γ(B)` does not
vanish at the generic point, `V_A` has image dimension `≥ r` and `V_C` contains `φ(s ⊗ b)` for
every `s ∈ V_A`, then `V_C` has image dimension `≥ r`. -/
theorem imageDimGE_of_tensor {A B C : X.Modules} [Stacks.Ample.IsInvertibleModule X A]
    [Stacks.Ample.IsInvertibleModule X B] [Stacks.Ample.IsInvertibleModule X C]
    (φ : Stacks.Divisors.tensorModules A B ≅ C) (b : Γ(B, ⊤))
    (hb : genericPoint X ∉ KLOS.Bertini.zeroLocus B b) {r : ℕ} {VA : LinSys f A}
    (hA : ImageDimGE r VA) {VC : LinSys f C}
    (hV : ∀ s ∈ VA, (Scheme.Modules.Hom.app φ.hom ⊤
      (Stacks.Divisors.tensorSection A B ⊤ (s : Γ(A, ⊤)) b) : Stacks.Bertini.globalSections k f C)
        ∈ VC) :
    ImageDimGE r VC := by
  obtain ⟨t, ht, hη, U, hU, s, hs, g, hg, hind⟩ := hA
  refine ⟨_, hV t ht, ?_, U, hU, fun i => _, fun i => hV _ (hs i), g, ?_, hind⟩
  · have hZ : Stacks.Chow.zeroSchemeOfSection X (Stacks.Divisors.tensorModules A B)
        (Stacks.Divisors.tensorSection A B ⊤ (t : Γ(A, ⊤)) b) =
        Stacks.Chow.zeroSchemeOfSection X C (Scheme.Modules.Hom.app φ.hom ⊤
          (Stacks.Divisors.tensorSection A B ⊤ (t : Γ(A, ⊤)) b)) :=
      zeroScheme_eq_of_iso φ rfl
    show genericPoint X ∉ (Stacks.Chow.zeroSchemeOfSection X C _).support
    rw [← hZ]
    exact notMem_zeroLocus_tensorSection A B (t : Γ(A, ⊤)) b _ hη hb
  · intro i
    exact ratio_tensor φ b U (g i) t (s i) (hg i)

end Transfer

end KLOS.GProofs.IrredLift

end
