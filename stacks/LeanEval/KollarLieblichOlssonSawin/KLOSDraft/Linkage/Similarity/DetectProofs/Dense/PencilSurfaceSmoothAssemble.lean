module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.DetectProofs.Dense.PencilSurfaceSmoothSing
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.DetectProofs.Dense.PencilSurfaceSmoothOff
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.DetectProofs.Dense.PencilSurfaceSmoothBase
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.DetectProofs.Dense.PencilSurfaceSmoothBridge
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.DetectProofs.Dense.PencilCurve

set_option maxSynthPendingDepth 3
set_option linter.overlappingInstances false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# Leaf B2(5): assembly of `SmoothFacts` for one pencil

Given, for a pencil `(σ, τ)` on a normal projective surface `S` over `K` (char `0`):
the regular locus is open with finite complement, `τ ≠ 0` does not vanish at singular points
(`NoSingP`), the members are smooth off the base locus (`pencil_smooth_off_base`) and at the base
points (`BaseSmoothP`) for all but finitely many `u`, and all members `u ≠ 0` are irreducible,
we get `SmoothFacts`.  The exceptional set is the union of the finite exceptional sets, the
members through a singular point (`finite_hits_sing`), the (at most one) member equal to the zero
section, and `{0}`.  The irreducible member `closure {b}`, `u₁ ∈ G`, comes from the divisor structure
of the zero set of a nonzero section (`isDivSet_zeroSetOf`).
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite

universe u

namespace KLOS.Lsim.Dense

variable {S : Scheme.{u}} [IsIntegral S] [IsLocallyNoetherian S] {K : Type u} [Field K]
  {gS : S ⟶ Spec (.of K)} (L : S.Modules)
  [SheafOfModules.IsInvertible S.presheaf S.ringCatSheaf.2 L]

/-- A nonzero section of an invertible module on an integral scheme does not vanish everywhere
(copy of `KLOS.Lsim.zeroSetOf_ne_univ_of_ne_zero`, which cannot be imported here: import cycle). -/
theorem zeroSetOf_ne_univ_of_ne_zero' (M : S.Modules)
    [SheafOfModules.IsInvertible S.presheaf S.ringCatSheaf.2 M] (s : Γ(M, ⊤)) (hs : s ≠ 0) :
    zeroSetOf M s ≠ Set.univ := by
  have heval : (Scheme.Modules.sectionsTopEquiv M s).eval (op ⊤) = s := by
    have := Scheme.Modules.sectionsTopEquiv_val M s (op ⊤)
    simpa using this
  have h1 := AlgebraicGeometry.nonempty_nonvanishingLocus_of_eval_top_ne_zero M
    (Scheme.Modules.sectionsTopEquiv M s) (by rw [heval]; exact hs)
  rw [AlgebraicGeometry.nonvanishingLocus_eq_compl_supportSet_zeroScheme M _ (by rw [heval]; exact hs),
    heval] at h1
  obtain ⟨x, hx⟩ := h1
  intro huniv
  have := AlgebraicGeometry.mem_nonvanishingLocus_iff_notMem_supportSet_zeroScheme M s x
  have hx' : x ∈ Stacks.Ample.nonvanishingLocus M s := this.2 hx
  have : x ∈ zeroSetOf M s := huniv ▸ Set.mem_univ x
  exact this hx'

/-- The zero set of a nonzero section of an invertible sheaf on a (compact) integral scheme, if
irreducible, is the closure of a codimension-one point. -/
theorem exists_codimOne_closure_eq (hc : CompactSpace S) (s : Γ(L, ⊤)) (hs : s ≠ 0)
    (hirr : IsIrreducible (zeroSetOf L s)) : ∃ b : CodimOne S, closure {b.1} = zeroSetOf L s := by
  obtain ⟨T, -, hT⟩ := KLOS.isDivSet_zeroSetOf L s (zeroSetOf_ne_univ_of_ne_zero' L s hs)
  have hcl : IsClosed (zeroSetOf L s) := KLOS.Ji.CIA.isClosed_zeroSetOf L s
  set g := hirr.genericPoint
  have hg : IsGenericPoint g (zeroSetOf L s) := by
    simpa [hcl.closure_eq] using hirr.isGenericPoint_genericPoint_closure
  have hgm : g ∈ zeroSetOf L s := by rw [← hg]; exact subset_closure rfl
  have hgm' := hgm
  rw [hT] at hgm'
  obtain ⟨x, hx, hgx⟩ := Set.mem_iUnion₂.mp hgm'
  refine ⟨x, le_antisymm ?_ ?_⟩
  · rw [hT]; exact Set.subset_iUnion₂ (s := fun x _ => closure ({x.1} : Set S)) x hx
  · rw [← hg]
    exact closure_minimal (Set.singleton_subset_iff.mpr hgx) isClosed_closure

/-- **Assembly.**  The facts about one pencil `(σ, τ)` give `SmoothFacts`. -/
theorem smoothFacts_of_parts (hS : NPVar S K gS) (hd : topologicalKrullDim S = 2)
    (hreg : RegLocusQ S) (σ τ : Γ(L, ⊤)) (hτ : NoSingP L τ)
    (h2 : ∃ F : Set K, F.Finite ∧ ∀ u ∉ F, ∀ z : pencilMember L σ τ u gS,
      ¬ IsBasePt gS L σ τ u z → SmAt gS L σ τ u z)
    (h3 : BaseSmoothP gS L σ τ)
    (hirr : ∀ u : K, u ≠ 0 → IsIrreducible (zeroSetOf L (pencilSec L σ τ u gS))) :
    SmoothFacts gS L σ τ := by
  classical
  obtain ⟨hopen, hfin⟩ := hreg
  obtain ⟨F₂, hF₂, h2'⟩ := h2
  obtain ⟨F₃, hF₃, h3'⟩ := h3
  have hF₁ := finite_hits_sing gS L σ τ hfin hτ
  have hZ0 := (pencilSec_eq_zero_subsingleton gS L σ τ hτ.2).finite
  set F₁ : Set K := {u : K | ∃ x : S, ¬ IsRegularLocalRing (S.presheaf.stalk x) ∧
      x ∈ zeroSetOf L (pencilSec L σ τ u gS)} with hF₁def
  set Z0 : Set K := {u : K | pencilSec L σ τ u gS = 0} with hZ0def
  set F : Set K := F₁ ∪ F₂ ∪ F₃ ∪ Z0 ∪ {0} with hFdef
  have hFfin : F.Finite := ((((hF₁.union hF₂).union hF₃).union hZ0).union (Set.finite_singleton 0))
  haveI : CharZero K := hS.charZero
  have hmem : ∀ u ∈ Fᶜ, u ≠ 0 ∧ pencilSec L σ τ u gS ≠ 0 ∧ u ∉ F₁ ∧ u ∉ F₂ ∧ u ∉ F₃ := by
    intro u hu
    simp only [hFdef, Set.mem_compl_iff, Set.mem_union, Set.mem_singleton_iff, not_or] at hu
    exact ⟨hu.2, hu.1.2, hu.1.1.1.1, hu.1.1.1.2, hu.1.1.2⟩
  have hgood : ∀ u ∈ Fᶜ, IsIntegral (pencilMember L σ τ u gS) ∧
      IsLocallyNoetherian (pencilMember L σ τ u gS) ∧
      SmoothOfRelativeDimension 1 (smMemι gS L σ τ u ≫ gS) ∧
      Set.range (smMemι gS L σ τ u) ⊆ {x | IsRegularLocalRing (S.presheaf.stalk x)} := by
    intro u hu
    obtain ⟨hu0, hs0, hu1, hu2, hu3⟩ := hmem u hu
    have hsm : ∀ z : pencilMember L σ τ u gS, SmAt gS L σ τ u z := fun z => by
      by_cases hb : IsBasePt gS L σ τ u z
      · exact h3' u hu3 z hb
      · exact h2' u hu2 z hb
    obtain ⟨hint, hnoe⟩ := integral_of_smAt L hS _ hsm (hirr u hu0)
    refine ⟨hint, hnoe, smoothRelDim_one_of_smAt L hS hd _ hs0 hsm, ?_⟩
    rintro _ ⟨z, rfl⟩
    by_contra hx
    exact hu1 ⟨_, hx, by
      have := range_zeroScheme_subschemeι L (pencilSec L σ τ u gS)
      rw [← this]; exact ⟨z, rfl⟩⟩
  refine ⟨⟨_, hopen⟩, rfl, Fᶜ, by simpa using hFfin, by simp [hFdef], hgood, ?_⟩
  haveI : Infinite K := CharZero.infinite K
  obtain ⟨u₁, hu₁⟩ := (hFfin.infinite_compl).nonempty
  obtain ⟨hu0, hs0, -⟩ := hmem u₁ hu₁
  haveI : CompactSpace S := compactSpace_of_isProjectiveHom hS.proj
  obtain ⟨b, hb⟩ := exists_codimOne_closure_eq L ‹_› _ hs0 (hirr u₁ hu0)
  exact ⟨b, u₁, hu0, hb⟩

section Surf

variable {X : Scheme.{u}} {k : Type u} [Field k] {f : X ⟶ Spec (.of k)}
  [IsIntegral X] [IsLocallyNoetherian X]
  {Zs : Scheme.{u}} [IsIntegral Zs] [IsLocallyNoetherian Zs] {ι : Zs ⟶ X} [IsClosedImmersion ι]
  {A : X.Modules} [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 A]

/-- The off-base smoothness statement, for all `σ`, `τ`. -/
def OffBaseP (gS : S ⟶ Spec (.of K)) (σ τ : Γ(L, ⊤)) : Prop :=
  ∃ F : Set K, F.Finite ∧ ∀ u ∉ F, ∀ z : pencilMember L σ τ u gS,
    ¬ IsBasePt gS L σ τ u z → SmAt gS L σ τ u z

/-- The facts on the surface which do not depend on `m₁`. -/
def SurfGeoQ (f : X ⟶ Spec (.of k)) (ι : Zs ⟶ X) (A : X.Modules)
    [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 A] (m₁ : ℕ) : Prop :=
  NPVar Zs k (ι ≫ f) ∧ topologicalKrullDim Zs = 2 ∧ RegLocusQ Zs ∧
    GenQ f ι A m₁ (fun σ τ => OffBaseP (resMod ι A m₁) (ι ≫ f) σ τ)

theorem surfGeoQ_of_good [IsClosedImmersion ι] (hZ : NPVar Zs k (ι ≫ f)) (hd : topologicalKrullDim Zs = 2)
    (m₁ : ℕ) : SurfGeoQ f ι A m₁ :=
  ⟨hZ, hd, regLocus_good hZ hd, fun σ' => ⟨Set.univ, isGeneric_univ hZ _,
    fun τ' _ => pencil_smooth_off_base hZ hd _ σ' (τ' 0)⟩⟩

/-- **Combination for one surface and one `m₁`.**  The four generic statements and the geometric
facts give `SmoothFacts` for general `τ`. -/
theorem genQ_smoothFacts {m₁ : ℕ} (hgeo : SurfGeoQ f ι A m₁)
    (h1 : GenQ f ι A m₁ (fun _ τ => NoSingP (resMod ι A m₁) τ))
    (h3 : GenQ f ι A m₁ (fun σ τ => BaseSmoothP (ι ≫ f) (resMod ι A m₁) σ τ))
    (h4 : GenQ f ι A m₁ (fun σ τ => IrrFacts (ι ≫ f) (resMod ι A m₁) σ τ)) :
    GenQ f ι A m₁ (fun σ τ => SmoothFacts (ι ≫ f) (resMod ι A m₁) σ τ) := by
  obtain ⟨hZ, hd, hreg, h2⟩ := hgeo
  exact (((h1.and h2).and h3).and h4).mono fun σ τ ⟨⟨⟨a, b⟩, c⟩, d⟩ =>
    smoothFacts_of_parts (resMod ι A m₁) hZ hd hreg σ τ a b c d.1

end Surf

end KLOS.Lsim.Dense

end
