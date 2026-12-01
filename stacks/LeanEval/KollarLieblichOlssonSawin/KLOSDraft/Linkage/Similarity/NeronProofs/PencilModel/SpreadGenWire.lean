module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.NeronProofs.PencilModel.SpreadGenGeom

set_option maxSynthPendingDepth 3

/-!
# Assembly of `generic_geomConn` from the sub-lemmas of `SpreadGenGeom.lean`

Suppose a geometric generic fibre of `Γ ⟶ 𝔸¹_K` were disconnected.  By
`infinite_disconnected_fibres` there are infinitely many monic irreducible `P` with `Γ_{z_P}`
disconnected.  For each, `exists_two_codimOne_of_disconnected` gives two distinct codimension-one
points of `S` in `π₁(Γ_{z_P}) = pencilFormZero g_P` (`exists_form_of_closedPoint`), so this set is
reducible with these minimal points (`isMinPt_and_not_irreducible`), and `hBcomp` puts the first
one among the finitely many `B_j`.  Two different `P` with the same `j` would give a non-base point
of `S` with two preimages over different points of `𝔸¹_K`, contradicting `graphToS_injOn`.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite KLOS.Neron Stacks.SheafOfModules
  Polynomial

universe u

namespace KLOS.Lsim

variable {S : Scheme.{u}} {K : Type u} [Field K] {gS : S ⟶ Spec (.of K)}
  {L : S.Modules} [SheafOfModules.IsInvertible S.presheaf S.ringCatSheaf.2 L]
  {s₀ s₁ : Γ(L, ⊤)} {r : ℕ} {p : Fin r → S} {V : S.Opens} {G : Set K}
  {J : Type} [Fintype J] {B : J → CodimOne S}

/-- Assembly of `generic_geomConn` (same statement). -/
theorem generic_geomConn_aux (H : PencilHyp gS L s₀ s₁ r p V G J B) :
    ∀ (E : Type u) [Field E] (y : Spec (.of E) ⟶ Line K),
      (∀ x, y.base x = genericPoint (Line K)) →
        ConnectedSpace (pullback (graphToLine L s₀ s₁ gS) y : Scheme.{u}) := by
  intro E _ y hy
  by_contra hconn
  haveI := H.hS.irreducible
  haveI := H.isLocallyNoetherian
  have hinf := infinite_disconnected_fibres H ⟨E, ‹_›, y, hy, hconn⟩
  set T := {P : K[X] | P.Monic ∧ ∃ hP : Irreducible P,
      ¬ ConnectedSpace (graphFibre L s₀ s₁ gS (polyPoint P hP))} with hT
  have key : ∀ P : T, ∃ (j : J) (y₁ : CodimOne S), B j = y₁ ∧ ∃ hP : Irreducible P.1,
      ∃ w : graphZ L s₀ s₁, (graphToLine L s₀ s₁ gS).base w = polyPoint P.1 hP ∧
        (graphToS L s₀ s₁).base w = y₁.1 := by
    rintro ⟨P, hm, hP, hd⟩
    obtain ⟨g, hh, hirr, hcl, hgen, hiff⟩ := exists_form_of_closedPoint H P hP
    obtain ⟨y₁, y₂, hne, h₁, h₂⟩ := exists_two_codimOne_of_disconnected H P hP hd
    obtain ⟨hmin₁, -, hnirr⟩ := isMinPt_and_not_irreducible hcl hgen
      ((hiff _).2 h₁) ((hiff _).2 h₂) hne
    obtain ⟨j, hj⟩ := H.hBcomp g hh hirr hnirr y₁ hmin₁
    exact ⟨j, y₁, hj, hP, h₁⟩
  choose j y₁ hBj hw using key
  haveI : Infinite T := hinf.to_subtype
  have hnotinj : ¬ Function.Injective j := fun hinj => by
    haveI : Finite T := Finite.of_injective j hinj
    exact _root_.not_finite T
  simp only [Function.Injective, not_forall] at hnotinj
  obtain ⟨P, P', hjj, hne⟩ := hnotinj
  have hy1 : y₁ P = y₁ P' := by rw [← hBj P, ← hBj P', hjj]
  obtain ⟨hP, w, hw1, hw2⟩ := hw P
  obtain ⟨hP', w', hw1', hw2'⟩ := hw P'
  have hnb : (graphToS L s₀ s₁).base w ∉ zeroSetOf L s₀ ∩ zeroSetOf L s₁ := by
    rw [H.hbase, hw2]
    rintro ⟨i, hi⟩
    exact not_isClosed_codimOne H.hS H.hdim (y₁ P) (hi ▸ H.hpc i)
  have hww : w = w' :=
    graphToS_injOn (hw2.trans ((congrArg Subtype.val hy1).trans hw2'.symm)) hnb
  subst hww
  exact hne (Subtype.ext (polyPoint_injective P.2.1 P'.2.1 hP hP' (hw1.symm.trans hw1')))

end KLOS.Lsim

end
