module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.MordellWeil.Nodes
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.MordellWeil.Field

set_option maxSynthPendingDepth 3

/-!
# N2b: `Pic` of a curve over a field f.g. over `ℚ` is finitely generated

`KLOS.MordellWeil.pic_fg_of_curve` has exactly the statement of `KLOS.Neron.pic_fg_of_curve`
(`KLOSDraft/Arithmetic/Neron/Nodes.lean`); it is proved from the nodes of `Nodes.lean`.
This theorem replaces the former Néron node `KLOS.Neron.pic_fg_of_curve`.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

namespace KLOS.MordellWeil

theorem pic_fg_of_curve (K : Type u) [Field K] [CharZero K] (hK : Algebra.EssFiniteType ℚ K)
    (C : Scheme.{u}) (f : C ⟶ Spec (.of K)) (h1 : SmoothOfRelativeDimension 1 f)
    (h2 : IsProjectiveMorphism f) (h3 : KLOS.Neron.GeomConnectedFibres f) :
    AddGroup.FG C.picardGroup := by
  obtain ⟨hC, hP, hS, hG, hV⟩ := curve_instances K C f h1 h2 h3
  have hdim : topologicalKrullDim C ≤ 1 := hC.topologicalKrullDim_eq_one.le
  obtain ⟨L, _, _, _, _, σ, hσ⟩ := exists_finite_galois_point K C f
  obtain ⟨h1', h2', h3'⟩ := baseChange_hyps K L C f h1 h2 h3
  obtain ⟨hC', hP', hS', hG', hV'⟩ := curve_instances L _ (baseChangeHom L f) h1' h2' h3'
  have hdim' : topologicalKrullDim (baseChangeCurve L f) ≤ 1 :=
    hC'.topologicalKrullDim_eq_one.le
  haveI : CharZero L := charZero_of_finite (K := K)
  have hL := essFiniteType_of_finite (K := K) (L := L) hK
  have hfgL := picardDegreeZero_fg_of_pointed_fg L hL _ (baseChangeHom L f) hdim' σ hσ
  obtain ⟨ι, hι, hdeg⟩ := exists_picard_pullback_injective K L C f hdim hdim'
  let ι0 : picardDegreeZero K f hdim →+ picardDegreeZero L (baseChangeHom L f) hdim' :=
    AddMonoidHom.codRestrict (ι.comp (picardDegreeZero K f hdim).subtype) _ (fun x => by
      have hx := x.2
      rw [mem_picardDegreeZero_iff] at hx ⊢
      simpa [hdeg] using hx)
  have hfg0 : AddGroup.FG (picardDegreeZero K f hdim) :=
    fg_of_injective ι0 (fun a b hab => Subtype.ext (hι (congrArg Subtype.val hab))) hfgL
  have hfgPic : AddGroup.FG (schemePicard C) :=
    fg_of_degree_ker (picardDegree K f hdim) hfg0
  obtain ⟨e⟩ := nonempty_picardGroup_addEquiv C
  exact fg_of_injective e.toAddMonoidHom e.injective hfgPic

end KLOS.MordellWeil

end
