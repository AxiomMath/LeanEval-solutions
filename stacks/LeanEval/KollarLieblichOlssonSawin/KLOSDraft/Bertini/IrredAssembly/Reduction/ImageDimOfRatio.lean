module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.Defs
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.Jouanolou.Pencil

set_option maxSynthPendingDepth 3

/-!
# `ImageDimGE 2` from two algebraically independent ratios (helper for R1)
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Stacks.Chow Stacks.Ample

universe u

namespace KLOS.Bertini.Red

variable {k : Type u} [Field k] {X : Scheme.{u}} {f : X ⟶ Spec (.of k)}
  {L : X.Modules} [IsInvertibleModule X L]

theorem imageDimGE_two_of_isRatio [IrreducibleSpace X] (V : LinSys f L)
    {t b c : Stacks.Bertini.globalSections k f L} (ht : t ∈ V) (hb : b ∈ V) (hc : c ∈ V)
    (hη : genericPoint X ∉ zeroLocus L (t : Γ(L, ⊤))) {x y : X.functionField}
    (hx : Jouanolou.IsRatio (L := L) (t : Γ(L, ⊤)) (b : Γ(L, ⊤)) x)
    (hy : Jouanolou.IsRatio (L := L) (t : Γ(L, ⊤)) (c : Γ(L, ⊤)) y)
    (hxy : letI := KLOS.functionFieldAlgebra f; AlgebraicIndependent k ![x, y]) :
    ImageDimGE 2 V := by
  letI := KLOS.functionFieldAlgebra f
  obtain ⟨U₁, hU₁, g₁, hg₁, hgx⟩ := hx
  obtain ⟨U₂, hU₂, g₂, hg₂, hgy⟩ := hy
  have hU : genericPoint X ∈ U₁ ⊓ U₂ := ⟨hU₁, hU₂⟩
  refine ⟨t, ht, hη, U₁ ⊓ U₂, hU, ![(b : Γ(L, ⊤)), (c : Γ(L, ⊤))], ?_,
    ![X.presheaf.map (homOfLE inf_le_left).op g₁, X.presheaf.map (homOfLE inf_le_right).op g₂],
    ?_, ?_⟩
  · intro i; fin_cases i <;> assumption
  · have ms : ∀ {A B : X.Opens} (h : A ≤ B) (x : Γ(X, B)) (m : Γ(L, B)),
        L.presheaf.map (homOfLE h).op (x • m) =
          X.presheaf.map (homOfLE h).op x • L.presheaf.map (homOfLE h).op m :=
      fun h x m => PresheafOfModules.map_smul _ _ _ _
    have cmp : ∀ {A B C : X.Opens} (h1 : A ≤ B) (h2 : B ≤ C) (m : Γ(L, C)),
        L.presheaf.map (homOfLE h1).op (L.presheaf.map (homOfLE h2).op m) =
          L.presheaf.map (homOfLE (h1.trans h2)).op m :=
      fun h1 h2 m => by
        rw [← ConcreteCategory.comp_apply, ← L.presheaf.map_comp]; rfl
    intro i
    fin_cases i
    · have := congrArg (L.presheaf.map (homOfLE (inf_le_left : U₁ ⊓ U₂ ≤ U₁)).op) hg₁
      rw [ms, cmp _ _ (t : Γ(L, ⊤)), cmp _ _ (b : Γ(L, ⊤))] at this
      exact this
    · have := congrArg (L.presheaf.map (homOfLE (inf_le_right : U₁ ⊓ U₂ ≤ U₂)).op) hg₂
      rw [ms, cmp _ _ (t : Γ(L, ⊤)), cmp _ _ (c : Γ(L, ⊤))] at this
      exact this
  · have h1 : X.presheaf.germ (U₁ ⊓ U₂) (genericPoint X) hU
        (X.presheaf.map (homOfLE inf_le_left).op g₁) = x := by
      rw [← hgx]; exact X.presheaf.germ_res_apply _ _ _ _
    have h2 : X.presheaf.germ (U₁ ⊓ U₂) (genericPoint X) hU
        (X.presheaf.map (homOfLE inf_le_right).op g₂) = y := by
      rw [← hgy]; exact X.presheaf.germ_res_apply _ _ _ _
    convert hxy using 1
    funext i
    fin_cases i
    · exact h1
    · exact h2

end KLOS.Bertini.Red

end
