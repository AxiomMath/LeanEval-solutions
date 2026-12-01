module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.NeronProofs.PencilModel.EtaIdealAux
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.NeronProofs.PencilModel.FibreKey
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.LayerAProofs.Sigma

set_option maxSynthPendingDepth 3

/-!
# `EtaIdealGraph`: the fibre of `W ⟶ S` over a base point is reduced
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite KLOS.Neron Stacks.SheafOfModules
  TopologicalSpace

universe u

namespace KLOS.Lsim

section

variable {S : Scheme.{u}} {K : Type u} [Field K] (gS : S ⟶ Spec (.of K))
  (L : S.Modules) [SheafOfModules.IsInvertible S.presheaf S.ringCatSheaf.2 L]
  (s₀ s₁ : Γ(L, ⊤)) (x : S)

/-- If `x` lies in the zero set of `s`, the zero scheme of `s` is contained in the ideal sheaf of
the closed point `x`. -/
theorem zeroScheme_le_ker_residue (hxc : IsClosed ({x} : Set S)) (s : Γ(L, ⊤))
    (hx : x ∈ zeroSetOf L s) :
    haveI : SheafOfModules.IsInvertible S.sheaf.obj S.ringCatSheaf.property L := ‹_›
    Stacks.Divisors.zeroScheme S L s ≤ (S.fromSpecResidueField x).ker := by
  haveI : SheafOfModules.IsInvertible S.sheaf.obj S.ringCatSheaf.property L := ‹_›
  rw [ker_fromSpecResidueField x hxc, ← Scheme.IdealSheafData.le_support_iff_le_vanishingIdeal]
  intro y hy
  have hy' : y = x := hy
  subst hy'
  have := zeroSetOf_eq_supportSet' L s
  rw [Stacks.Chow.zeroSchemeOfSection_eq_zeroScheme] at this
  have h2 : y ∈ (Stacks.Divisors.zeroScheme S L s).supportSet := this ▸ hx
  exact h2

/-- **Step 1 (reducedness of the fibre).** For a closed base point `x` (where `s₀, s₁` both
vanish) the pullback to `W = Γ|_{U₀}` of the ideal sheaf of `x` is a radical ideal sheaf: the fibre
of `Γ` over `x` is the whole line `𝔸¹_{κ(x)}` (reduced), and `W` is open in `Γ`. -/
theorem comap_graphOverToS_radical (Uo : (𝔸(PUnit.{u+1}; Spec (.of K))).Opens)
    (hxc : IsClosed ({x} : Set S)) (h0 : x ∈ zeroSetOf L s₀) (h1 : x ∈ zeroSetOf L s₁) :
    haveI : SheafOfModules.IsInvertible S.sheaf.obj S.ringCatSheaf.property L := ‹_›
    (((S.fromSpecResidueField x).ker).comap (graphOverToS L s₀ s₁ gS Uo)).radical =
      ((S.fromSpecResidueField x).ker).comap (graphOverToS L s₀ s₁ gS Uo) := by
  haveI : SheafOfModules.IsInvertible S.sheaf.obj S.ringCatSheaf.property L := ‹_›
  haveI : IsClosedImmersion (S.fromSpecResidueField x) :=
    isClosed_singleton_iff_isClosedImmersion.mp hxc
  set i := S.fromSpecResidueField x with hi
  set q := lineToBase S with hq
  set Zs := Stacks.Chow.zeroSchemeOfSection 𝔸(PUnit.{u+1}; S)
    ((Scheme.Modules.pullback (lineToBase S)).obj L) (graphSec L s₀ s₁) with hZs
  have hk : ∀ s, x ∈ zeroSetOf L s →
      pullbackGlobalSections (pullback.snd q i ≫ i) L s = 0 := fun s hs =>
    (Stacks.Divisors.pullbackGlobalSections_eq_zero_iff_le_ker L s _).mpr
      ((zeroScheme_le_ker_residue L x hxc s hs).trans (Scheme.Hom.le_ker_comp _ _))
  have hz : pullbackGlobalSections (pullback.fst q i)
      ((Scheme.Modules.pullback q).obj L) (graphSec L s₀ s₁) = 0 := by
    refine (graphSec_pbGS_eq_zero_iff L s₀ s₁ (pullback.fst q i) (pullback.fst q i ≫ q) rfl).mpr ?_
    rw [pullback.condition, hk s₀ h0, hk s₁ h1]
    simp
  have hker : Zs.subschemeι.ker ≤ (pullback.fst q i).ker := by
    rw [Scheme.IdealSheafData.ker_subschemeι]
    exact (Stacks.Divisors.pullbackGlobalSections_eq_zero_iff_le_ker _ _ _).mp hz
  haveI : IsReduced (pullback q i) := isReduced_pullback_line x
  have hrad := comap_ker_radical_of_factors Zs.subschemeι (pullback.fst q i)
    (IsClosedImmersion.lift Zs.subschemeι (pullback.fst q i) hker)
    (IsClosedImmersion.lift_fac _ _ _)
  rw [Scheme.IdealSheafData.ker_fst_of_isClosedImmersion i q] at hrad
  have hW := comap_radical_of_isOpenImmersion (graphToLine L s₀ s₁ gS ⁻¹ᵁ Uo).ι _ hrad
  simpa only [graphOverToS, graphToS, Scheme.IdealSheafData.comap_comp] using hW

end

end KLOS.Lsim

end
