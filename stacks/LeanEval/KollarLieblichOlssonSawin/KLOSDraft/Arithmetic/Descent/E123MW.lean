module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.E123Main
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.MordellWeil.LangNeron

set_option maxSynthPendingDepth 3

/-!
# `mw_of_langNeron` without `lang_neron_trace`
(see `blueprint/B-LNT-E123.md` §2): same statement as `KLOS.MordellWeil.mw_of_langNeron`, proved from
the fallback `lang_neron_fg_of_nodes`.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry KLOS.MordellWeil

universe u

namespace KLOS.Descent.E123

theorem mw_of_langNeron_of_nodes (F K : Type u) [Field F] [Field K] [CharZero K] [Algebra F K]
    [Algebra.EssFiniteType F K] (hF : algebraicClosure F K = ⊥) (htr : Algebra.trdeg F K = 1)
    (hfin : ∀ (F' : Type u) [Field F'] [Algebra F F'] [Module.Finite F F'], PicardFG F') :
    PicardFG K := by
  intro C f _ _ _ _ _ hdim σ hσ
  haveI : CharZero F := (algebraMap F K).charZero
  obtain ⟨J, _, _, _, ⟨e⟩⟩ := Weak.exists_abelianVariety_pic0 K C f hdim σ hσ
  have h2 : AddGroup.FG (Weak.Pts J K) :=
    lang_neron_fg_of_nodes F K hF htr
      (fun F' _ _ _ B _ _ _ => by
        haveI : CharZero F' := charZero_of_injective_algebraMap (algebraMap F F').injective
        exact fg_pts_of_picardFG F' (hfin F') B) J
  exact LN.addGroup_fg_of_equiv e.symm h2

end KLOS.Descent.E123

end
