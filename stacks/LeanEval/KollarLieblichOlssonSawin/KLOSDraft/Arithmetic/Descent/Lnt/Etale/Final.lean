module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.Lnt.Etale.F3Main

set_option maxSynthPendingDepth 3

/-!
# Route F, conclusion: `Num(T̃)` is finitely generated

`numGroup_fg_of_setting'` is `numGroup_fg_of_setting` of `Statements.lean` with the sorried F3 replaced
by the F3 proved from F1', F2' (`F3.finite_pic_quot_total'`).
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry KLOS.Neron KLOS.Descent

universe u

namespace KLOS.Descent.Lnt

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  {Cb U T : Scheme.{u}} {cb : Cb ⟶ Spec (.of k)} {j : U ⟶ Cb} {π : T ⟶ U}

/-- For the regular projective model `T̃` of `T`, `Num(T̃)` is finitely generated (depends on F1',
F2' and the F3 plumbing lemmas; see `blueprint/B-LNT-F2.md`). -/
theorem numGroup_fg_of_gsetting (h : GSetting k Cb U T cb j π) :
    ∃ (S : Scheme.{u}) (f : S ⟶ Spec (.of k)) (_ : IsProper f)
      (hdim : topologicalKrullDim S = 2), AddGroup.FG (NumGroup f hdim) := by
  obtain ⟨S, f, p, ι, hint, hreg, hproj, hcomp, hι, hpb, hflat, hbij⟩ :=
    exists_regularProjectiveModel h
  have hM : IsRegularModel cb j π f p ι := ⟨hint, hreg, hproj, hcomp, hι, hpb, hflat, hbij⟩
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  haveI : IsProper f := isProper_of_isProjectiveHom hproj
  exact ⟨S, f, inferInstance, topologicalKrullDim_model h hM,
    addGroup_fg_numGroup f _ 2 Nat.prime_two
      (finite_pic_quot_model h hM 2 (F3.finite_pic_quot_total' h 2))⟩

/-- The `ℙ¹` case: `numGroup_fg_of_gsetting` for `Setting`. -/
theorem numGroup_fg_of_setting' {j : U ⟶ P1 k} (h : Setting k U T j π) :
    ∃ (S : Scheme.{u}) (f : S ⟶ Spec (.of k)) (_ : IsProper f)
      (hdim : topologicalKrullDim S = 2), AddGroup.FG (NumGroup f hdim) :=
  numGroup_fg_of_gsetting (GSetting.ofSetting h)

end KLOS.Descent.Lnt

end
