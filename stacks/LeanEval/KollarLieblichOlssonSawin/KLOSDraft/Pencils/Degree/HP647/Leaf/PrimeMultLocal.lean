module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Degree.HP647.Leaf.PrimeDefs
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Degree.HP647.Leaf.ZariskiBridge
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Reconstruction.Package.Sum
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Reconstruction.Package.BertiniApply
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Degree.LeafProofs.ConstField
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.LinearSystems.SheafODLocPrinc

set_option maxSynthPendingDepth 3

/-!
# Local version of `mult_le_one_of_reduced`

If the stalks of `Z(f)` are reduced at all points lying over an open `O ∋ y`, then
`ord_y(f) + E y ≤ 1`.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Classical KLOS.LeanEvalDefs

universe u

namespace KLOS.HP647.Leaf

/-- The ring `Γ(X, U)/I(U)` is reduced as soon as the stalks of `I.subscheme` over `U` are. -/
theorem reduced_quotient_of_stalks {X : Scheme.{u}} (I : X.IdealSheafData) (U : X.affineOpens)
    (h : ∀ z : I.subscheme, I.subschemeι z ∈ (U : X.Opens) →
      _root_.IsReduced (I.subscheme.presheaf.stalk z)) :
    _root_.IsReduced (Γ(X, U) ⧸ I.ideal U) := by
  have hopen : IsOpenImmersion (I.subschemeCover.f U) := I.subschemeCover.openCover.map_prop U
  haveI : IsReduced (Spec (I.subschemeCover.X U)) := by
    haveI : ∀ z : Spec (I.subschemeCover.X U),
        _root_.IsReduced ((Spec (I.subschemeCover.X U)).presheaf.stalk z) :=
      fun z => by
        have hz : I.subschemeι ((I.subschemeCover.f U) z) ∈ (U : X.Opens) := by
          have : (I.subschemeCover.f U) z ∈ (I.subschemeCover.f U).opensRange := ⟨z, rfl⟩
          rw [I.opensRange_subschemeCover_map] at this
          exact this
        haveI := h _ hz
        exact isReduced_of_injective (inv ((I.subschemeCover.f U).stalkMap z)).hom
          (ConcreteCategory.bijective_of_isIso (inv ((I.subschemeCover.f U).stalkMap z))).1
    exact isReduced_of_isReduced_stalk _
  exact (affine_isReduced_iff (I.subschemeCover.X U)).1 this

variable {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X]

/-- If the stalks of `Z(f)` over an open `O ∋ y` are reduced, then `ord_y(f) + E y ≤ 1`. -/
theorem mult_le_one_of_stalks_reduced {κ : Type u} [Field κ] [Algebra κ X.functionField]
    [IsNormal X] (hc : IsConstantField X κ) {S : KStr X κ} {E : Div X} (Mo : SheafModel S E)
    (f : L κ E) (hf0 : f ≠ 0) (y : CodimOne X) (O : X.Opens) (hyO : y.1 ∈ O)
    (hred : ∀ z : (zeroScheme X Mo.M (Mo.e f)).subscheme,
      (zeroScheme X Mo.M (Mo.e f)).subschemeι z ∈ O →
        _root_.IsReduced ((zeroScheme X Mo.M (Mo.e f)).subscheme.presheaf.stalk z)) :
    divisorOf (f : X.functionField) y + E y ≤ 1 := by
  have hf' : (f : X.functionField) ≠ 0 := fun h => hf0 (Subtype.ext h)
  obtain ⟨U₀, hyU₀, g, hg0, hg⟩ := SheafModel.isLocPrincipal Mo y.1
  obtain ⟨U, hU, hyU, hUsub⟩ := exists_isAffineOpen_mem_and_subset (U := U₀ ⊓ O) (x := y.1)
    ⟨hyU₀, hyO⟩
  have hgc : E.IsChart U g := ⟨hg0, fun Z hZ => hg Z (hUsub hZ).1⟩
  haveI : Nonempty U := ⟨⟨y.1, hyU⟩⟩
  obtain ⟨a, ha⟩ := hgc.exists_section hc f
  have ha0 : a ≠ 0 := fun h => by
    rw [h, map_zero] at ha
    exact div_ne_zero hf' hg0 ha.symm
  have hred' : _root_.IsReduced (Γ(X, U) ⧸ Ideal.span {a}) := by
    rw [← SheafModel.zeroScheme_ideal_eq hc Mo hU hgc f a ha]
    exact reduced_quotient_of_stalks (zeroScheme X Mo.M (Mo.e f)) ⟨U, hU⟩
      fun z hz => hred z ((hUsub hz).2)
  have h1 := (reduced_quotient_iff hU ha0).1 hred' y hyU
  rw [ha, ord_div' hf' hg0] at h1
  have h2 := hgc.2 y hyU
  simp only [divisorOf]
  omega

end KLOS.HP647.Leaf

end
