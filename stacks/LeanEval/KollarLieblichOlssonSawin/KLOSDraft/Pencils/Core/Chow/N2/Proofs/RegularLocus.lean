module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Core.Chow.Defs
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Core.Chow.N2.D1
public import StacksFrontier.AlgebraicGeometry.Variety.Smooth.SmoothLocus
public import StacksFrontier.AlgebraicGeometry.Chow.Setup.JacobsonDimension

set_option maxSynthPendingDepth 3

/-!
# N2: finitely many non-regular closed points on an integral curve (char 0)
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Classical Limits

universe u

namespace KLOS.Chow.N2

variable {k : Type u} [Field k]

/-- In a regular local ring of dimension one, the ring is a DVR. -/
theorem RegularLocus.dvr_of_regular_dim_one {R : Type*} [CommRing R] [IsDomain R] [IsRegularLocalRing R]
    (hdim : ringKrullDim R = 1) : IsDiscreteValuationRing R := by
  have hcot : Module.finrank (IsLocalRing.ResidueField R)
      (IsLocalRing.CotangentSpace R) = 1 := by
    have hreg := (IsRegularLocalRing.iff_finrank_cotangentSpace R).mp
      (inferInstance : IsRegularLocalRing R)
    rw [hdim] at hreg
    exact_mod_cast hreg
  exact (IsLocalRing.finrank_CotangentSpace_eq_one_iff).mp hcot

theorem finite_closedPoints_not_dvr_proof [CharZero k] {C : Scheme.{u}} (gC : C ⟶ Spec (.of k))
    [IsIntegral C] [LocallyOfFiniteType gC] [QuasiCompact gC]
    (hC : topologicalKrullDim C = 1) :
    {c : C | IsClosed ({c} : Set C) ∧ ¬ IsDiscreteValuationRing (C.presheaf.stalk c)}.Finite := by
  obtain ⟨hreg, hopen, hdense⟩ := smoothAt_locus_eq_regular_locus_and_isOpen_and_dense k gC
  set U := {x : C | InfinitesimalLifting.SmoothAt gC x} with hU
  have hsub : {c : C | IsClosed ({c} : Set C) ∧ ¬ IsDiscreteValuationRing (C.presheaf.stalk c)}
      ⊆ Uᶜ := by
    rintro c ⟨hc, hnd⟩ hcU
    apply hnd
    have hr : IsRegularLocalRing (C.presheaf.stalk c) := by
      have : c ∈ {x : C | IsRegularLocalRing (C.presheaf.stalk x)} := hreg ▸ hcU
      exact this
    have hd := Stacks.Chow.topologicalKrullDim_eq_ringKrullDim_stalk_of_isClosed
      (C := Stacks.Chow.fieldChowSituation k) (fun _ _ => rfl) gC (𝟙 C) c hc
    have hd1 : ringKrullDim (C.presheaf.stalk c) = 1 := hd ▸ hC
    exact RegularLocus.dvr_of_regular_dim_one hd1
  refine Set.Finite.subset ?_ hsub
  have hnoeth : TopologicalSpace.NoetherianSpace C := by
    have : IsLocallyNoetherian C := LocallyOfFiniteType.isLocallyNoetherian gC
    have : CompactSpace C := QuasiCompact.compactSpace_of_compactSpace gC
    have : AlgebraicGeometry.IsNoetherian C := AlgebraicGeometry.IsNoetherian.mk
    exact AlgebraicGeometry.IsNoetherian.noetherianSpace
  have hne : (U : Set C).Nonempty := hdense.nonempty
  have hclosed : IsClosed Uᶜ := hopen.isClosed_compl
  have hsingle : ∀ Z : Set C, Z ⊆ Uᶜ → IsIrreducible Z → Z.Subsingleton := by
    intro Z hZ hZirr
    have hirr : IsIrreducible (closure Z : Set C) := hZirr.closure
    have hsubc : closure Z ⊆ Uᶜ := closure_minimal hZ hclosed
    have hne' : closure Z ≠ (Set.univ : Set C) := by
      intro h
      obtain ⟨y, hy⟩ := hne
      have : y ∈ closure Z := h ▸ Set.mem_univ y
      exact hsubc this hy
    have huniv : IsIrreducible (Set.univ : Set C) := IrreducibleSpace.isIrreducible_univ C
    have hlt := dim_lt_of_ssubset gC huniv hirr isClosed_univ isClosed_closure
      (Set.subset_univ _) hne'
    have hdU : topologicalKrullDim (Set.univ : Set C) = 1 := by
      rw [← hC]
      exact IsHomeomorph.topologicalKrullDim_eq _ (Homeomorph.Set.univ C).isHomeomorph
    rw [hdU] at hlt
    obtain ⟨n, hn⟩ := dim_finite gC hirr isClosed_closure
    rw [hn] at hlt
    have hn0 : n = 0 := by simpa using hlt
    subst hn0
    have key : ∀ y ∈ closure Z, closure ({y} : Set C) = closure Z := by
      intro y hy
      by_contra hne2
      have hsub2 : closure ({y} : Set C) ⊆ closure Z :=
        closure_minimal (by simpa using hy) isClosed_closure
      have h3 := dim_lt_of_ssubset gC hirr (isIrreducible_singleton.closure)
        isClosed_closure isClosed_closure hsub2 hne2
      obtain ⟨m, hm⟩ := dim_finite gC (isIrreducible_singleton (x := y)).closure
        isClosed_closure
      rw [hm, hn] at h3
      simp at h3
      first | exact absurd h3 (by simp) | (norm_cast at h3; exact absurd h3 (by simp)) | exact absurd h3 (not_lt.2 bot_le)
    intro a ha b hb
    have h1 := key a (subset_closure ha)
    have h2 := key b (subset_closure hb)
    have : Inseparable a b := by
      rw [inseparable_iff_closure_eq, h1, h2]
    exact this.eq
  haveI : TopologicalSpace.NoetherianSpace (Uᶜ : Set C) := inferInstance
  have hfin : (irreducibleComponents (Uᶜ : Set C)).Finite :=
    TopologicalSpace.NoetherianSpace.finite_irreducibleComponents
  have hcov : (Uᶜ : Set C) = ⋃ Z ∈ irreducibleComponents (Uᶜ : Set C),
      (Subtype.val '' Z) := by
    ext x
    constructor
    · intro hx
      have : (⟨x, hx⟩ : (Uᶜ : Set C)) ∈ ⋃₀ irreducibleComponents (Uᶜ : Set C) := by
        rw [sUnion_irreducibleComponents]; trivial
      obtain ⟨Z, hZ, hxZ⟩ := this
      exact Set.mem_biUnion hZ ⟨_, hxZ, rfl⟩
    · intro hx
      obtain ⟨Z, _, ⟨y, _, rfl⟩⟩ := Set.mem_iUnion₂.1 hx
      exact y.2
  rw [hcov]
  refine hfin.biUnion fun Z hZ => ?_
  have hZirr : IsIrreducible (Subtype.val '' Z) := (hZ.1).image _ continuous_subtype_val.continuousOn
  exact (hsingle _ (by rintro _ ⟨y, _, rfl⟩; exact y.2) hZirr).finite

end KLOS.Chow.N2

end
