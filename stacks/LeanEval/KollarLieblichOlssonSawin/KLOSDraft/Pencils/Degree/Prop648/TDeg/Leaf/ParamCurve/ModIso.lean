module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.LinearSystems.SheafODIso
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.LinearSystems.SheafODInvertible

set_option maxSynthPendingDepth 3

/-!
# A morphism of `𝒪_X`-modules that is bijective on sections over a basis of neighbourhoods is an iso
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite

universe u

namespace KLOS.Pencil.ParamCurve

variable {X : Scheme.{u}}

theorem locallyBijective_of_local' {P Q : TopCat.Presheaf Ab X} (f : P ⟶ Q)
    (h : ∀ x : X, ∃ U : X.Opens, x ∈ U ∧ ∀ V : X.Opens, V ≤ U → (V : Set X).Nonempty →
      Function.Bijective (f.app (op V))) :
    Presheaf.IsLocallyInjective (Opens.grothendieckTopology X) f ∧
      Presheaf.IsLocallySurjective (Opens.grothendieckTopology X) f := by
  constructor
  · refine ⟨fun {U'} a b hab => ?_⟩
    rw [Opens.mem_grothendieckTopology]
    intro x hx
    obtain ⟨U, hxU, hU⟩ := h x
    refine ⟨U ⊓ U'.unop, homOfLE inf_le_right, ?_, ⟨hxU, hx⟩⟩
    show P.map (homOfLE (inf_le_right : U ⊓ U'.unop ≤ U'.unop)).op a =
      P.map (homOfLE (inf_le_right : U ⊓ U'.unop ≤ U'.unop)).op b
    apply (hU (U ⊓ U'.unop) inf_le_left ⟨x, hxU, hx⟩).1
    have e1 := NatTrans.naturality_apply f
      (homOfLE (inf_le_right : U ⊓ U'.unop ≤ U'.unop)).op a
    have e2 := NatTrans.naturality_apply f
      (homOfLE (inf_le_right : U ⊓ U'.unop ≤ U'.unop)).op b
    rw [e1, e2, hab]
  · refine ⟨fun {U'} t => ?_⟩
    rw [Opens.mem_grothendieckTopology]
    intro x hx
    obtain ⟨U, hxU, hU⟩ := h x
    obtain ⟨s, hs⟩ := (hU (U ⊓ U') inf_le_left ⟨x, hxU, hx⟩).2
      (Q.map (homOfLE (inf_le_right : U ⊓ U' ≤ U')).op t)
    exact ⟨U ⊓ U', homOfLE inf_le_right, ⟨s, hs⟩, ⟨hxU, hx⟩⟩

theorem isIso_of_local_bijective {M N : X.Modules} (θ : M ⟶ N)
    (h : ∀ x : X, ∃ W : X.Opens, x ∈ W ∧ ∀ V : X.Opens, V ≤ W → (V : Set X).Nonempty →
      Function.Bijective (θ.app V)) : IsIso θ := by
  obtain ⟨h1, h2⟩ := locallyBijective_of_local' (Scheme.Modules.toPresheaf X |>.map θ) (by
    intro x
    obtain ⟨W, hxW, hW⟩ := h x
    exact ⟨W, hxW, fun V hV hne => hW V hV hne⟩)
  let F : Sheaf (Opens.grothendieckTopology X) Ab := ⟨M.presheaf, M.isSheaf⟩
  let G : Sheaf (Opens.grothendieckTopology X) Ab := ⟨N.presheaf, N.isSheaf⟩
  let f : F ⟶ G := ⟨θ.mapPresheaf⟩
  have h3 : IsIso f := (Sheaf.isLocallyBijective_iff_isIso f).1 ⟨h1, h2⟩
  have h4 : IsIso ((Scheme.Modules.toPresheaf X).map θ) :=
    (sheafToPresheaf (Opens.grothendieckTopology X) Ab).map_isIso f
  exact isIso_of_reflects_iso θ (Scheme.Modules.toPresheaf X)

end KLOS.Pencil.ParamCurve

end
