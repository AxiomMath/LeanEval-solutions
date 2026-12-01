module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Core.Chow.N1.Calc.Def
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Core.Chow.N1.Calc.Decomp

set_option maxSynthPendingDepth 3

/-!
# Cut-out of components by forms (N1.2, transfer to the calculus)

`FormCutout ι hf t J`: every geometric component `Γ` of `D_y ⊗ Ω` (`y ∈ J`, `Ω` algebraically
closed) is the common zero locus (on `X_Ω`) of the degree-`t` forms of `Ω[x]` vanishing on `Γ`.
`calculus_cutout` transfers this to the section calculus (which only uses a complement
`W_t` of the forms vanishing on `X`).
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Classical Limits Stacks.ProjectiveCohomology

universe u

namespace KLOS.Chow.N1.Calc

attribute [local instance] MvPolynomial.gradedAlgebra

variable {X : Scheme.{u}} {k : Type u} [Field k] {f : X ⟶ Spec (.of k)} {m : ℕ}

/-- Every geometric component of `D_y ⊗ Ω`, `y ∈ J`, is cut out by the degree-`t` forms vanishing
on it. -/
def FormCutout (ι : X ⟶ PS m k) (hf : f = ι ≫ projModelToSpec k m) (t : ℕ)
    (J : Set (CodimOne X)) : Prop :=
  ∀ (Ω : Type u) [Field Ω] [Algebra k Ω] [IsAlgClosed Ω] (y : CodimOne X), y ∈ J →
    ∀ Γ : Set (XA f Ω), IsComp (divA f Ω y.1) Γ →
      Γ = ⋂ F ∈ {F : Poly m Ω | F.IsHomogeneous t ∧ ∀ w ∈ Γ, F ∈ ptA ι hf Ω w},
        {w : XA f Ω | F ∈ ptA ι hf Ω w}

/-- **(C)** `FormCutout` implies the `Cutout` property of the calculus: a form of degree `t` over
`Ω` is `formOf c + (element of J_t ⊗ Ω)`, and `J_t ⊗ Ω` vanishes on all of `X_Ω`. -/
theorem calculus_cutout [CharZero k] (ι : X ⟶ PS m k) (hι : IsClosedImmersion ι)
    (hf : f = ι ≫ projModelToSpec k m)
    (hred : ∀ (K : Type u) [Field K] [Algebra k K], IsReduced (XA f K)) (t : ℕ)
    (J : Set (CodimOne X)) (hJ : FormCutout ι hf t J) :
    (calculus ι hι hf hred t).Cutout J := by
  intro Ω _ _ _ y hy Γ hΓ
  have hcut := hJ Ω y hy Γ hΓ
  apply Set.Subset.antisymm
  · intro w hw
    simp only [Set.mem_iInter]
    intro c hc
    exact hc hw
  · intro w hw
    rw [Set.mem_iInter₂] at hw
    rw [hcut]
    simp only [Set.mem_iInter, Set.mem_setOf_eq]
    rintro F ⟨hFh, hFΓ⟩
    obtain ⟨c, G, hG, hFG⟩ := exists_decomp ι t Ω F hFh
    have hGp : ∀ w' : XA f Ω, G ∈ ptA ι hf Ω w' := by
      intro w'
      have hle : Submodule.span Ω ((fun h : Vt m t k =>
          MvPolynomial.map (algebraMap k Ω) (h : Poly m k)) '' (Jt ι t : Set (Vt m t k))) ≤
          (ptA ι hf Ω w').restrictScalars Ω := by
        apply Submodule.span_le.2
        rintro _ ⟨h, hh, rfl⟩
        show _ ∈ ptA ι hf Ω w'
        rw [← Ideal.mem_comap, ptA_comap_algebraMap]
        exact hh _
      exact hle hG
    have hc : c ∈ (calculus ι hι hf hred t).ideal Ω Γ := by
      intro w' hw'
      show formOf ι t Ω c ∈ ptA ι hf Ω w'
      have : formOf ι t Ω c = F - G := by rw [hFG]; ring
      rw [this]
      exact Ideal.sub_mem _ (hFΓ w' hw') (hGp w')
    have hwc := hw c hc
    have hwc' : formOf ι t Ω c ∈ ptA ι hf Ω w := hwc
    rw [hFG]
    exact Ideal.add_mem _ hwc' (hGp w)

end KLOS.Chow.N1.Calc

end
