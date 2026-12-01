module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Core.Chow.Defs
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Core.Chow.N3.Main
import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Basic.DivisorGlue
import StacksFrontier.AlgebraicGeometry.Properties.NormalStalkDvr

set_option maxSynthPendingDepth 3

/-!
# N3: from `PencilData` to a pencil field

`F` = the image of the function field of the curve `C` in `K(V) ≅ K(X)`; the valuative criterion
for the proper map `π : V ⟶ C` shows that the only codimension-one point of `X` over the place
`c_j` is `j` itself.  See `blueprint/B-chow.md` §N3.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Classical Limits

universe u

namespace KLOS.Chow

variable {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X] {k : Type u} [Field k]
  {f : X ⟶ Spec (.of k)}

/-- **N3.** From `PencilData` on an infinite `J`, a pencil field `F` (`trdeg_k F = 1`) such that
`{y} ∈ |F|_t` for infinitely many `y ∈ J`. -/
theorem exists_pencil_of_pencilData (hX : NPVar X k f) [IsProper f] {J : Set (CodimOne X)}
    (hJ : J.Infinite) (pd : PencilData f J) :
    ∃ F : PencilField f, F.IsPencil f ∧ {y ∈ J | {y} ∈ pTPencil f F}.Infinite := by
  haveI := pd.isIntegralV
  haveI := pd.isIntegralC
  haveI := pd.dominant
  haveI := pd.isProper
  haveI := pd.locallyOfFiniteTypeC
  haveI : IsNormal X := isNormal_of_isNormalScheme hX.normal
  haveI : IsSeparated f := inferInstance
  have hχ := pd.birational
  have hcomm : pd.π ≫ pd.gC = pd.χ ≫ f := pd.comm
  have hdvrX : ∀ y : CodimOne X, IsDiscreteValuationRing (X.presheaf.stalk y.1) := fun y =>
    isDiscreteValuationRing_stalk_of_coheight_eq_one y.2
  have hvalX : ∀ y : CodimOne X, ∀ x : X.functionField, x ≠ 0 →
      x ∈ (algebraMap (X.presheaf.stalk y.1) X.functionField).range ∨
        x⁻¹ ∈ (algebraMap (X.presheaf.stalk y.1) X.functionField).range := fun y x hx => by
    haveI := hdvrX y
    rcases ValuationRing.isInteger_or_isInteger (X.presheaf.stalk y.1) x with ⟨r, hr⟩ | ⟨r, hr⟩
    · exact Or.inl ⟨r, hr⟩
    · exact Or.inr ⟨r, hr⟩
  refine ⟨N3.pencilFieldOf hχ hcomm, N3.isPencil_pencilFieldOf hχ hcomm pd.dim_C, ?_⟩
  refine hJ.mono fun j hj => ⟨hj, ?_⟩
  have hdvrC : IsDiscreteValuationRing (pd.C.presheaf.stalk (pd.π (pd.w j))) := by
    have := pd.dvr j hj
    rwa [← pd.pi_w j hj] at this
  have hw : pd.χ (pd.w j) = j.1 := pd.chi_w j hj
  have hval : ∀ x : X.functionField, x ≠ 0 →
      x ∈ (algebraMap (X.presheaf.stalk (pd.χ (pd.w j))) X.functionField).range ∨
        x⁻¹ ∈ (algebraMap (X.presheaf.stalk (pd.χ (pd.w j))) X.functionField).range := by
    rw [hw]; exact hvalX j
  have hfib : ∀ ξ : pd.V, pd.π ξ = pd.π (pd.w j) → pd.χ ξ ∈ closure ({j.1} : Set X) := by
    intro ξ hξ
    rw [pd.pi_w j hj] at hξ
    exact pd.fibre_sub j hj ⟨ξ, hξ, rfl⟩
  have hvert := N3.pVertical_of hχ hcomm j (pd.w j) hw hval
  refine ⟨j, hvert, ?_⟩
  ext y'
  simp only [Set.mem_singleton_iff, Set.mem_setOf_eq]
  constructor
  · rintro rfl
    exact ⟨hvert, rfl, rfl⟩
  · intro h
    haveI := hdvrX y'
    exact (N3.eq_of_pRing_eq hχ hcomm j (pd.w j) hw hval hfib y' h.2.1)

end KLOS.Chow

end
