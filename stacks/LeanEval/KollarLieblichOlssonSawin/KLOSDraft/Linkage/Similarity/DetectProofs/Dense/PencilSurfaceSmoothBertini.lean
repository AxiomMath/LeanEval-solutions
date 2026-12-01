module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.DetectProofs.Dense.PencilSurfaceSmoothOffGen
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Degree.HP647.Leaf.SmoothRegular

set_option maxSynthPendingDepth 3

/-!
# From the conclusion of Bertini smoothness (with `Z = ⊥`) to `InfinitesimalLifting.SmoothAt`

The conclusion of `KLOS.Bertini.S16.smooth_general_off` for `Z = ⊥` is phrased with `⊥ ⊔ Z(s)`,
`KLOS.Bertini.SmoothAt` and points of `⊥.subscheme`.  This file turns it into smoothness of the member
`Z(s)` over `K` at a point lying over a regular point of `S`.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry

universe u

namespace KLOS.Lsim.Dense

variable {S : Scheme.{u}} {K : Type u} [Field K] [PerfectField K] {gS : S ⟶ Spec (.of K)}
  [LocallyOfFiniteType gS]

/-- If the Bertini conclusion holds for `s` (with `Z = ⊥`), then the zero scheme `Z(s)` is smooth
over `K` at every point `z` lying over a regular point of `S` outside the support of `W`. -/
theorem smoothAt_of_general (L : S.Modules) (W : S.IdealSheafData) (s : Γ(L, ⊤))
    (hP : ∀ p : (⊥ ⊔ Stacks.Chow.zeroSchemeOfSection S L s).subscheme,
        (⊥ ⊔ Stacks.Chow.zeroSchemeOfSection S L s).subschemeι p ∉ W.support →
        ∀ q : (⊥ : S.IdealSheafData).subscheme,
          (⊥ : S.IdealSheafData).subschemeι q =
            (⊥ ⊔ Stacks.Chow.zeroSchemeOfSection S L s).subschemeι p →
          KLOS.Bertini.SmoothAt ((⊥ : S.IdealSheafData).subschemeι ≫ gS) q →
          KLOS.Bertini.SmoothAt ((⊥ ⊔ Stacks.Chow.zeroSchemeOfSection S L s).subschemeι ≫ gS) p)
    (z : (Stacks.Chow.zeroSchemeOfSection S L s).subscheme)
    (hzW : (Stacks.Chow.zeroSchemeOfSection S L s).subschemeι z ∉ (W.support : Set S))
    (hreg : IsRegularLocalRing
      (S.presheaf.stalk ((Stacks.Chow.zeroSchemeOfSection S L s).subschemeι z))) :
    InfinitesimalLifting.SmoothAt ((Stacks.Chow.zeroSchemeOfSection S L s).subschemeι ≫ gS) z := by
  rw [bot_sup_eq] at hP
  haveI : LocallyOfFiniteType ((⊥ : S.IdealSheafData).subschemeι ≫ gS) := inferInstance
  haveI : LocallyOfFiniteType ((Stacks.Chow.zeroSchemeOfSection S L s).subschemeι ≫ gS) :=
    inferInstance
  set x := (Stacks.Chow.zeroSchemeOfSection S L s).subschemeι z with hx
  let q : (⊥ : S.IdealSheafData).subscheme := (inv (⊥ : S.IdealSheafData).subschemeι) x
  have hq : (⊥ : S.IdealSheafData).subschemeι q = x := by
    have := IsIso.inv_hom_id (⊥ : S.IdealSheafData).subschemeι
    exact congrArg (fun f : S ⟶ S => f x) this
  have hxsm : x ∈ gS.smoothLocus := (KLOS.HP647.Leaf.mem_smoothLocus_iff_regular gS _).2 hreg
  have hqsm : KLOS.Bertini.SmoothAt ((⊥ : S.IdealSheafData).subschemeι ≫ gS) q := by
    rw [KLOS.Bertini.S16.smoothAt_iff_mem_smoothLocus,
      ← Scheme.Hom.preimage_smoothLocus_eq (⊥ : S.IdealSheafData).subschemeι gS]
    show (⊥ : S.IdealSheafData).subschemeι q ∈ gS.smoothLocus
    rw [hq]; exact hxsm
  have h := hP z hzW q hq hqsm
  have h' := (KLOS.Bertini.S16.smoothAt_iff_mem_smoothLocus _ z).1 h
  exact InfinitesimalLifting.formallySmooth_stalkMap_smoothAt _ z (Scheme.Hom.mem_smoothLocus.1 h')

end KLOS.Lsim.Dense

end
