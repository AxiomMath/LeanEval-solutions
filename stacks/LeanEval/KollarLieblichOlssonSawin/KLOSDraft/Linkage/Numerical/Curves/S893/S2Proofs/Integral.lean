module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Numerical.Curves.S893.Defs

set_option maxSynthPendingDepth 3

/-!
# S2 proofs: integrality of `D_c ∩ U`
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Classical Polynomial

universe u

namespace KLOS.S893

variable {C : Scheme.{u}} {k : Type u} [Field k] {fC : C ⟶ Spec (.of k)}
  {L : C.Modules} [SheafOfModules.IsInvertible C.presheaf C.ringCatSheaf.2 L] {m₁ : ℕ}

theorem Pencil.nonempty_Y {P : Pencil L m₁} (hP : P.Good fC) (c : C) (hc : coheight c = 0) :
    Nonempty (P.Y c) := by
  have hcU : c ∈ P.U := (hP c hc).1
  haveI := Stacks.Chow.isIntegral_integralComponentAt c
  have hmem : c ∈ Set.range (Stacks.Chow.integralComponentAt c).subschemeι.base := by
    rw [Scheme.IdealSheafData.range_subschemeι, Stacks.Chow.coe_support_integralComponentAt]
    exact subset_closure rfl
  obtain ⟨y, hy⟩ := hmem
  exact ⟨⟨y, by simpa [hy] using hcU⟩⟩

theorem Pencil.isIntegral_Y_aux {P : Pencil L m₁} (hP : P.Good fC) (c : C) (hc : coheight c = 0) :
    IsIntegral (P.Y c) := by
  haveI := Stacks.Chow.isIntegral_integralComponentAt c
  haveI := Pencil.nonempty_Y hP c hc
  haveI : Nonempty ((Stacks.Chow.integralComponentAt c).subschemeι ⁻¹ᵁ P.U) :=
    inferInstanceAs (Nonempty (P.Y c))
  exact inferInstanceAs (IsIntegral ((Stacks.Chow.integralComponentAt c).subschemeι ⁻¹ᵁ P.U).toScheme)

theorem Pencil.generic_aux {P : Pencil L m₁} (hP : P.Good fC) (c : C) (hc : coheight c = 0) :
    haveI := Pencil.isIntegral_Y_aux hP c hc
    P.Yg fC c (genericPoint (P.Y c)) = genericPoint (AffLine k) := by
  haveI := Pencil.isIntegral_Y_aux hP c hc
  haveI : IsDominant (P.Yg fC c) := (hP c hc).2
  have h1 := (genericPoint_spec (P.Y c)).image (P.Yg fC c).continuous
  have hd : closure ((P.Yg fC c) '' Set.univ) = Set.univ := by
    rw [Set.image_univ]
    exact (P.Yg fC c).denseRange.closure_range
  rw [hd] at h1
  exact h1.eq (genericPoint_spec (AffLine k))

end KLOS.S893

end
