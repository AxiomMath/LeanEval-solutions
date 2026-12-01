module

public import StacksFrontier.AlgebraicGeometry.Picard.RelativeEffectiveCartier
public import StacksFrontier.AlgebraicGeometry.Divisors.RegularImmersion.FlatCartierFibre
public import StacksFrontier.AlgebraicGeometry.Divisors.DivisorPicardClassPullback
public import StacksFrontier.AlgebraicGeometry.Curves.NodalFamilyBaseChange
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.Lnt.G3.CartierLocal

set_option maxSynthPendingDepth 3

/-!
# The Cartier locus of a flat family of closed subschemes

Let `p : Y ⟶ W` be flat, locally of finite presentation and closed (e.g. `Y = X ×_K W` for `X`
proper over a field `K`), and let `Z ⊆ Y` be a closed subscheme flat and locally of finite
presentation over `W` (e.g. the universal family over a chart of a Hilbert scheme).  The
*Cartier locus* is the set of `w ∈ W` whose fibre `Z_w ⊆ Y_w` is an effective Cartier divisor.
It is open, and over it `Z` is a relative effective Cartier divisor (Stacks Tag 062Y).
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace Stacks.Divisors

universe u

namespace KLOS.Descent.Lnt.G3

variable {Y W : Scheme.{u}} (p : Y ⟶ W) (Z : Y.IdealSheafData)

/-- The points of `Y` having an open neighbourhood `V` on which `Z` restricts to a relative
effective Cartier divisor over `W`. -/
def relCartierSet : Set Y :=
  {y | ∃ V : Y.Opens, y ∈ V ∧ IsRelativeEffectiveCartierDivisor (V.ι ≫ p) (Z.comap V.ι)}

theorem isOpen_relCartierSet : IsOpen (relCartierSet p Z) := by
  refine isOpen_iff_forall_mem_open.2 fun y ⟨V, hyV, hV⟩ => ⟨V, fun v hv => ⟨V, hv, hV⟩, V.isOpen, hyV⟩

/-- The points `w` of `W` such that `Z` is a relative effective Cartier divisor on a neighbourhood
of the whole fibre `Y_w`.  (By Tag 062Y this is the set of `w` whose fibre `Z_w ⊆ Y_w` is an
effective Cartier divisor, see `mem_cartierLocus_iff_fibre`.) -/
def cartierLocus : Set W := (p.base '' ((Z.support : Set Y) \ relCartierSet p Z))ᶜ

theorem mem_cartierLocus_iff {w : W} : w ∈ cartierLocus p Z ↔
    ∀ y : Y, p y = w → y ∈ Z.support → y ∈ relCartierSet p Z := by
  simp only [cartierLocus, Set.mem_compl_iff, Set.mem_image, Set.mem_diff, not_exists, not_and]
  constructor
  · intro h y hy hs
    by_contra hc
    exact h y ⟨hs, hc⟩ hy
  · rintro h y ⟨hs, hc⟩ hy
    exact hc (h y hy hs)

/-- The Cartier locus is open (the projection is closed). -/
theorem isOpen_cartierLocus [UniversallyClosed p] : IsOpen (cartierLocus p Z) :=
  (p.isClosedMap _ (Z.support.isClosed.inter (isOpen_relCartierSet p Z).isClosed_compl)).isOpen_compl

/-- Flatness of the closed subscheme is inherited by its restriction to an open of `Y`. -/
theorem flat_comap_open (V : Y.Opens) [Flat (Z.subschemeι ≫ p)] :
    Flat ((Z.comap V.ι).subschemeι ≫ V.ι ≫ p) := by
  have h := AlgebraicGeometry.isPullback_comap_subschemeι Z V.ι
  have : IsOpenImmersion ((Z.comap V.ι).subschemeMap Z V.ι (Z.le_map_comap V.ι)) :=
    MorphismProperty.of_isPullback (P := @IsOpenImmersion) h.flip inferInstance
  rw [← Category.assoc, ← h.w, Category.assoc]
  infer_instance

section Core

variable [Flat p] [LocallyOfFinitePresentation p] [UniversallyClosed p]
  [Flat (Z.subschemeι ≫ p)] [LocallyOfFinitePresentation (Z.subschemeι ≫ p)]

/-- **Tag 062Y.** If the fibre `Z_w ⊆ Y_w` is an effective Cartier divisor, `w` is in the
Cartier locus. -/
theorem mem_cartierLocus_of_fibre {w : W}
    (h : IsEffectiveCartierDivisor (Z.comap (p.fiberι w))) : w ∈ cartierLocus p Z := by
  rw [mem_cartierLocus_iff]
  rintro y rfl hy
  have : LocallyOfFinitePresentation Z.subschemeι :=
    locallyOfFinitePresentation_of_comp Z.subschemeι p
  obtain ⟨V, hyV, -, hV⟩ := exists_isRelativeEffectiveCartierDivisor_of_flat_of_finitePresentation
    p Z y hy ⟨⊤, trivial, isPullbackDefined_of_flat (⊤ : (p.fiber (p y)).Opens).ι _ h⟩
    (Flat.stalkMap (Z.subschemeι ≫ p) (⟨y, hy⟩ : Z.subscheme))
  exact ⟨V, hyV, hV⟩

/-- Over the Cartier locus, `Z` is a relative effective Cartier divisor (Tag 062Y). -/
theorem isRelativeEffectiveCartierDivisor_preimage_cartierLocus :
    IsRelativeEffectiveCartierDivisor
      ((p ⁻¹ᵁ (⟨cartierLocus p Z, isOpen_cartierLocus p Z⟩ : W.Opens)).ι ≫ p)
      (Z.comap (p ⁻¹ᵁ (⟨cartierLocus p Z, isOpen_cartierLocus p Z⟩ : W.Opens)).ι) := by
  set V : Y.Opens := p ⁻¹ᵁ (⟨cartierLocus p Z, isOpen_cartierLocus p Z⟩ : W.Opens) with hV
  refine ⟨?_, flat_comap_open p Z V⟩
  have hC : ∀ x : (Z.comap V.ι).support, V.ι x.1 ∈ relCartierSet p Z := by
    rintro ⟨x, hx⟩
    have hxs : V.ι x ∈ Z.support := by
      rw [Scheme.IdealSheafData.support_comap] at hx
      exact hx
    exact (mem_cartierLocus_iff p Z).1 x.2 _ rfl hxs
  choose U hxU hU using hC
  refine isEffectiveCartierDivisor_of_forall_comap (Z.comap V.ι)
    (ι := (Z.comap V.ι).support) (V := fun x => (V.ι ⁻¹ᵁ U x).toScheme)
    (fun x => (V.ι ⁻¹ᵁ U x).ι) (fun y hy => ⟨⟨y, hy⟩, ?_⟩) fun x => ?_
  · rw [Scheme.Opens.range_ι]
    exact hxU ⟨y, hy⟩
  · have hle : Set.range ((V.ι ⁻¹ᵁ U x).ι ≫ V.ι) ⊆ Set.range (U x).ι := by
      rintro _ ⟨z, rfl⟩
      rw [Scheme.Opens.range_ι]
      exact z.2
    let h : (V.ι ⁻¹ᵁ U x).toScheme ⟶ (U x).toScheme := IsOpenImmersion.lift (U x).ι _ hle
    have hh : h ≫ (U x).ι = (V.ι ⁻¹ᵁ U x).ι ≫ V.ι := IsOpenImmersion.lift_fac _ _ hle
    have := isPullbackDefined_of_flat h _ (hU x).1
    change IsEffectiveCartierDivisor ((Z.comap (U x).ι).comap h) at this
    change IsEffectiveCartierDivisor ((Z.comap V.ι).comap (V.ι ⁻¹ᵁ U x).ι)
    rw [← Scheme.IdealSheafData.comap_comp] at this ⊢
    rwa [hh] at this

end Core


end KLOS.Descent.Lnt.G3

end
