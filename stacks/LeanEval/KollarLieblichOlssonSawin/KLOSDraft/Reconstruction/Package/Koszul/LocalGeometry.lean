module

public import StacksFrontier.AlgebraicGeometry.Divisors.FittingIdeals.Basic
public import StacksFrontier.AlgebraicGeometry.F6Rank89.IdealSheafStalk
public import StacksFrontier.AlgebraicGeometry.Divisors.EffectiveCartierWeilDivisor
public import StacksFrontier.AlgebraicGeometry.Divisors.EffectiveCartierStalk.Stalkwise
public import StacksFrontier.AlgebraicGeometry.Scheme.Points.StalkSpecialization
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Reconstruction.Package.Koszul.LocalAlgebra

set_option maxSynthPendingDepth 3

/-!
# Pointwise local algebra on the zero scheme of a good pair (KLOS 3.3.12 (1))

Let `Y` be an integral locally Noetherian scheme, `I_f, I_g` effective Cartier divisors with
`B = V(I_f ⊔ I_g)` reduced. At a generic point `z` of `V(I_g)` whose closure contains a point
`x ∈ V(I_f)` that is a generic point of a component of `B` with `dim 𝒪_{Y,x} = 2`, the local
ring `𝒪_{V(I_g),z}` is a field and `z ∉ V(I_f)`: indeed `𝒪_{V(I_g),x} = 𝒪_{Y,x} ⧸ (b)` is a
domain of dimension one (`KLOS.isDomain_quotient_span_singleton`), and `𝒪_{V(I_g),z}` is a
localization of it of dimension zero.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry TopologicalSpace IsLocalRing Ideal Stacks.Divisors

universe u

namespace KLOS

variable {Y : Scheme.{u}}

/-- The local ring of `V(I)` at `z` is `𝒪_{Y,y} ⧸ I_y`, `y` the image of `z`. -/
def subschemeStalkEquiv (I : Y.IdealSheafData) (z : I.subscheme) {y : Y}
    (h : I.subschemeι z = y) :
    Y.presheaf.stalk y ⧸ IdealSheafData.stalk I y ≃+* I.subscheme.presheaf.stalk z := by
  subst h
  have hker := IdealSheafData.stalk_ker_of_isClosedImmersion I.subschemeι z
  rw [Scheme.IdealSheafData.ker_subschemeι] at hker
  exact (Ideal.quotEquivOfEq hker).trans
    (RingHom.quotientKerEquivOfSurjective (I.subschemeι.stalkMap_surjective z))

/-- The stalk of a sum of ideal sheaves is the sum of the stalks. -/
theorem stalk_sup (I J : Y.IdealSheafData) (x : Y) :
    IdealSheafData.stalk (I ⊔ J) x = IdealSheafData.stalk I x ⊔ IdealSheafData.stalk J x := by
  obtain ⟨_, ⟨U, hU, rfl⟩, hxU, -⟩ :=
    Y.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ x) isOpen_univ
  rw [IdealSheafData.stalk_eq_map_germ _ x ⟨U, hU⟩ hxU,
    IdealSheafData.stalk_eq_map_germ I x ⟨U, hU⟩ hxU,
    IdealSheafData.stalk_eq_map_germ J x ⟨U, hU⟩ hxU, ← Ideal.map_sup]
  rfl

/-- For a closed immersion `f : Z ⟶ Y`, a point `z` is a generic point of `Z` (maximal for the
specialization order) iff the closure of `f z` is a maximal irreducible subset of the image. -/
theorem isMax_iff_maximal_closure {Z : Scheme.{u}} (f : Z ⟶ Y) [IsClosedImmersion f] (z : Z) :
    IsMax z ↔ Maximal (fun T : Set Y => IsIrreducible T ∧ T ⊆ Set.range f) (closure {f z}) := by
  have hemb : Topology.IsClosedEmbedding f := f.isClosedEmbedding
  have hrange : IsClosed (Set.range f) := hemb.isClosed_range
  have key : ∀ w w' : Z, f w ⤳ f w' ↔ w ⤳ w' := fun w w' => hemb.isInducing.specializes_iff
  have hcl : ∀ w : Z, closure {f w} ⊆ Set.range f := fun w =>
    closure_minimal (Set.singleton_subset_iff.2 ⟨w, rfl⟩) hrange
  constructor
  · intro hmax
    refine ⟨⟨isIrreducible_singleton.closure, hcl z⟩, fun T ⟨hT, hTs⟩ hle => ?_⟩
    have hg := hT.isGenericPoint_genericPoint_closure
    obtain ⟨w, hw⟩ : hT.genericPoint ∈ Set.range f :=
      closure_minimal hTs hrange hg.mem
    have hzT : f z ∈ T := hle (subset_closure rfl)
    have h1 : f w ⤳ f z := hw ▸ hg.specializes (subset_closure hzT)
    have h2 : z ⤳ w := by
      have := hmax (Scheme.le_iff_specializes.2 ((key w z).1 h1))
      exact Scheme.le_iff_specializes.1 this
    have h3 : closure {f w} ⊆ closure {f z} :=
      specializes_iff_closure_subset.1 ((key z w).2 h2)
    calc T ⊆ closure T := subset_closure
      _ = closure {f w} := by rw [← hg.def, hw]
      _ ⊆ closure {f z} := h3
  · intro hmax w hzw
    rw [Scheme.le_iff_specializes] at hzw ⊢
    have h1 : closure {f z} ⊆ closure {f w} :=
      specializes_iff_closure_subset.1 ((key w z).2 hzw)
    have h2 := hmax.2 ⟨isIrreducible_singleton.closure, hcl w⟩ h1
    exact (key z w).1 (specializes_iff_closure_subset.2 h2)

/-- The local ring at a point maximal for the specialization order has dimension zero. -/
theorem ringKrullDim_stalk_eq_zero_of_isMax {Z : Scheme.{u}} {z : Z} (hz : IsMax z) :
    ringKrullDim (Z.presheaf.stalk z) = 0 := by
  rw [ringKrullDim_stalk_eq_coheight, Order.coheight_eq_zero.2 hz]
  rfl

/-- The pointwise heart of KLOS 3.3.12 (1). -/
theorem isField_stalk_and_notMem_of_isMax [IsIntegral Y] [IsLocallyNoetherian Y]
    (If Ig : Y.IdealSheafData) (hf : IsEffectiveCartierDivisor If)
    (hg : IsEffectiveCartierDivisor Ig) (hB : IsReduced (If ⊔ Ig).subscheme)
    (hC : ∀ C, Maximal (fun T : Set Y => IsIrreducible T ∧ T ⊆ (Ig.support : Set Y)) C →
      ∃ x ∈ C, x ∈ If.support ∧
        Maximal (fun T : Set Y => IsIrreducible T ∧ T ⊆ (If.support : Set Y) ∩ Ig.support)
          (closure {x}) ∧
          ringKrullDim (Y.presheaf.stalk x) = 2)
    (z : Ig.subscheme) (hz : IsMax z) :
    IsField (Ig.subscheme.presheaf.stalk z) ∧ Ig.subschemeι z ∉ If.support := by
  classical
  have hemb : Topology.IsClosedEmbedding Ig.subschemeι := Ig.subschemeι.isClosedEmbedding
  have hrange : Set.range Ig.subschemeι = (Ig.support : Set Y) := Ig.range_subschemeι
  have hCz := (isMax_iff_maximal_closure Ig.subschemeι z).1 hz
  rw [hrange] at hCz
  obtain ⟨x, hxC, hxf, hxB, hdim⟩ := hC _ hCz
  have hxg : x ∈ (Ig.support : Set Y) := hCz.1.2 hxC
  obtain ⟨x', rfl⟩ : x ∈ Set.range Ig.subschemeι := hrange ▸ hxg
  have hzx : z ⤳ x' := hemb.isInducing.specializes_iff.1 (specializes_iff_mem_closure.2 hxC)
  obtain ⟨a, haspan, -⟩ := exists_stalk_eq_span_of_isEffectiveCartierDivisor hf
    (Ig.subschemeι x')
  obtain ⟨b, hbspan, hbreg⟩ := exists_stalk_eq_span_of_isEffectiveCartierDivisor hg
    (Ig.subschemeι x')
  have ha : a ∈ maximalIdeal (Y.presheaf.stalk (Ig.subschemeι x')) :=
    (stalk_le_maximalIdeal_iff_mem_support If _).2 hxf (haspan ▸ mem_span_singleton_self a)
  have hb : b ∈ maximalIdeal (Y.presheaf.stalk (Ig.subschemeι x')) :=
    (stalk_le_maximalIdeal_iff_mem_support Ig _).2 hxg (hbspan ▸ mem_span_singleton_self b)
  -- the point of `B` over `x`
  set B := If ⊔ Ig with hBdef
  have hBsupp : (B.support : Set Y) = (If.support : Set Y) ∩ Ig.support := by
    simp [B]
  obtain ⟨x'', hx''⟩ : Ig.subschemeι x' ∈ Set.range B.subschemeι := by
    rw [B.range_subschemeι, hBsupp]; exact ⟨hxf, hxg⟩
  have hBmax : IsMax x'' := by
    rw [isMax_iff_maximal_closure B.subschemeι x'', hx'', B.range_subschemeι, hBsupp]; exact hxB
  have hstalkB : IdealSheafData.stalk B (Ig.subschemeι x') = span {a} ⊔ span {b} := by
    rw [hBdef, stalk_sup, haspan, hbspan]
  let eB := (Ideal.quotEquivOfEq hstalkB.symm).trans (subschemeStalkEquiv B x'' hx'')
  haveI := hB
  have hredB : _root_.IsReduced (Y.presheaf.stalk (Ig.subschemeι x') ⧸ (span {a} ⊔ span {b})) :=
    isReduced_of_injective eB.toRingHom eB.injective
  have hdimB : ringKrullDim (Y.presheaf.stalk (Ig.subschemeι x') ⧸ (span {a} ⊔ span {b})) = 0 := by
    rw [ringKrullDim_eq_of_ringEquiv eB, ringKrullDim_stalk_eq_zero_of_isMax hBmax]
  obtain ⟨hdom, hdim1⟩ := isDomain_quotient_span_singleton ha hb hbreg hdim hredB hdimB
  let eZ := (Ideal.quotEquivOfEq hbspan.symm).trans (subschemeStalkEquiv Ig x' rfl)
  haveI : IsDomain (Ig.subscheme.presheaf.stalk x') :=
    MulEquiv.isDomain _ eZ.symm.toMulEquiv
  have hdimx' : ringKrullDim (Ig.subscheme.presheaf.stalk x') = 1 := by
    rw [← ringKrullDim_eq_of_ringEquiv eZ, hdim1]
  have hdimz := ringKrullDim_stalk_eq_zero_of_isMax hz
  refine ⟨?_, fun hzf => ?_⟩
  · letI : Algebra (Ig.subscheme.presheaf.stalk x') (Ig.subscheme.presheaf.stalk z) :=
      (Ig.subscheme.presheaf.stalkSpecializes hzx).hom.toAlgebra
    haveI : IsLocalization.AtPrime (Ig.subscheme.presheaf.stalk z)
        ((maximalIdeal (Ig.subscheme.presheaf.stalk z)).under
          (Ig.subscheme.presheaf.stalk x')) :=
      Stacks.StalkSpecialization.isLocalization_atPrime_stalkSpecializes hzx
    haveI : IsDomain (Ig.subscheme.presheaf.stalk z) :=
      IsLocalization.isDomain_of_atPrime _
        ((maximalIdeal (Ig.subscheme.presheaf.stalk z)).under (Ig.subscheme.presheaf.stalk x'))
    haveI : Ring.KrullDimLE 0 (Ig.subscheme.presheaf.stalk z) :=
      Ring.krullDimLE_iff.2 (by rw [hdimz]; rfl)
    exact Ring.KrullDimLE.isField_of_isReduced
  · have hzg : Ig.subschemeι z ∈ (Ig.support : Set Y) := hrange ▸ ⟨z, rfl⟩
    have hsub : closure {Ig.subschemeι z} ⊆ (If.support : Set Y) ∩ Ig.support :=
      closure_minimal (Set.singleton_subset_iff.2 ⟨hzf, hzg⟩)
        (If.support.isClosed.inter Ig.support.isClosed)
    have hle : closure {Ig.subschemeι x'} ⊆ closure {Ig.subschemeι z} :=
      specializes_iff_closure_subset.1 (specializes_iff_mem_closure.2 hxC)
    have h2 := hxB.2 ⟨isIrreducible_singleton.closure, hsub⟩ hle
    have hx'z : x' ⤳ z :=
      hemb.isInducing.specializes_iff.1 (specializes_iff_closure_subset.2 h2)
    have hzx' : z = x' := (hzx.antisymm hx'z).eq
    rw [hzx', hdimx'] at hdimz
    exact absurd hdimz (by decide)

end KLOS

end
