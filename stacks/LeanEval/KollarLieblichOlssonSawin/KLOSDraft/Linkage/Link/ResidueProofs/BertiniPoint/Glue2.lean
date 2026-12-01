module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Link.Nodes
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.Section16
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Link.ResidueProofs.Basic
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Link.ResidueProofs.BertiniPoint.Algebra
public import StacksFrontier.AlgebraicGeometry.Divisors.FittingIdeals.Basic
public import StacksFrontier.AlgebraicGeometry.AmpleDimensionOne.Basic
public import StacksFrontier.AlgebraicGeometry.Variety.Defs.Dimension.ClosedPoint
public import StacksFrontier.AlgebraicGeometry.Variety.Defs.Dimension.NonemptyOpen

set_option maxSynthPendingDepth 3

/-!
# Scheme-theoretic glue for the Bertini-through-a-point nodes

Local-ring descriptions of reduced closed subschemes: stalks of `redSub`, kernels of stalk maps of
closed immersions, reducedness of `interSch Z W` at a single point, regularity of the stalk of the
reduced complete intersection.
-/

@[expose] public noncomputable section
/-!
# Scheme-theoretic glue, second part (proofs of G2, G5–G8 of `Glue.lean`)
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry IsLocalRing Stacks.Ample KLOS.Bertini KLOS.Link

universe u

namespace KLOS.Link.Res.BP2

variable {X : Scheme.{u}}

theorem mem_zeroLocus_of_mem_vanishingSections {k : Type u} [Field k] (f : X ⟶ Spec (.of k))
    (L : X.Modules) [IsInvertibleModule X L] (I : X.IdealSheafData) (n : ℤ)
    (s : Stacks.SectionsVanishingOnSubscheme.vanishingSections k f I L n) (x : X)
    (hx : x ∈ I.support) :
    x ∈ KLOS.Bertini.zeroLocus (tensorPowModule X L n) (sec s) := by
  have := (AlgebraicGeometry.zeroScheme_isGreatest_vanishingClosedSubscheme X
    (tensorPowModule X L n) (sec s)).2 (show OrderDual.toDual I ∈ _ from s.2)
  exact Scheme.IdealSheafData.support_antitone (OrderDual.toDual_le_toDual.mp this) hx

theorem exists_stalk_zeroScheme_eq_span [IsLocallyNoetherian X] (M : X.Modules)
    [IsInvertibleModule X M] (s : Γ(M, ⊤)) (p : X) :
    ∃ t : X.presheaf.stalk p,
      IdealSheafData.stalk (Stacks.Chow.zeroSchemeOfSection X M s) p = Ideal.span {t} := by
  haveI : SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property M := ‹_›
  obtain ⟨U, hpU⟩ := Stacks.Divisors.exists_affineOpens_mem p
  obtain ⟨g, hpg, -, ⟨e⟩⟩ := exists_basicOpen_linearEquiv M U p hpU
  let V : X.affineOpens := ⟨X.basicOpen g, U.2.basicOpen g⟩
  refine ⟨X.presheaf.germ V.1 p hpg (e (M.presheaf.map (homOfLE le_top).op s)), ?_⟩
  rw [IdealSheafData.stalk_eq_map_germ _ p V hpg, Stacks.Chow.zeroSchemeOfSection_eq_zeroScheme,
    zeroScheme_ideal_of_trivialization X M s V e _ rfl, Ideal.map_span]
  simp

theorem bpGlue2_isReduced_redSub (Z : Set X) : IsReduced (redSub Z) :=
  inferInstanceAs (IsReduced (Scheme.IdealSheafData.vanishingIdeal _).subscheme)

section
attribute [local instance] specializationOrder

theorem bpGlue2_topologicalKrullDim_le_zero (S : Scheme.{u}) [IsIntegral S] (h : Subsingleton S) :
    topologicalKrullDim S ≤ 0 := by
  rw [← Stacks.AlgebraicGeometry.AmpleDimensionOne.krullDim_eq_topologicalKrullDim]
  exact Order.krullDim_nonpos_of_subsingleton

end

theorem bpGlue2_homeo_redSub (Z : Set X) (hZ : IsClosed Z) :
    ∃ e : redSub Z ≃ₜ Z, ∀ w, ((e w : Z) : X) = redSubι Z w := by
  have hr : Set.range (redSubι Z) = Z := by
    show Set.range (redIdeal Z).subschemeι = Z
    rw [Scheme.IdealSheafData.range_subschemeι, redIdeal,
      Scheme.IdealSheafData.coe_support_vanishingIdeal]
    exact hZ.closure_eq
  have hemb := (redSubι Z).isClosedEmbedding.isEmbedding
  refine ⟨(hemb.toHomeomorph).trans (Homeomorph.setCongr hr), fun w => rfl⟩

theorem finrank_cotangent_eq_one [IsLocallyNoetherian X] (Z : Set X)
    (hZ : IsClosed Z ∧ IsIrreducible Z) (hZd : topologicalKrullDim Z = 1) (z : redSub Z)
    (hz : IsClosed ({redSubι Z z} : Set X))
    (hzreg : IsRegularLocalRing ((redSub Z).presheaf.stalk z)) :
    Module.finrank (ResidueField ((redSub Z).presheaf.stalk z))
      (CotangentSpace ((redSub Z).presheaf.stalk z)) = 1 := by
  haveI := bpGlue2_isReduced_redSub Z
  obtain ⟨e, he⟩ := bpGlue2_homeo_redSub Z hZ.1
  haveI : IrreducibleSpace (redSub Z) := by
    haveI : IrreducibleSpace Z := Subtype.irreducibleSpace hZ.2
    exact e.symm.surjective.irreducibleSpace e.symm.continuous
  haveI : IsIntegral (redSub Z) := isIntegral_of_irreducibleSpace_of_isReduced _
  have hdim : topologicalKrullDim (redSub Z) = 1 := by
    rw [e.isHomeomorph.topologicalKrullDim_eq]; exact hZd
  have hne : z ≠ genericPoint (redSub Z) := by
    intro hzg
    have hcl : IsClosed ({z} : Set (redSub Z)) := by
      have := (redSubι Z).isClosedEmbedding.isClosed_iff_image_isClosed (s := {z}) |>.mpr
      simpa using this (by simpa using hz)
    have hsub : Subsingleton (redSub Z) := by
      refine ⟨fun a b => ?_⟩
      have h1 : closure ({genericPoint (redSub Z)} : Set (redSub Z)) = Set.univ :=
        (genericPoint_spec (redSub Z)).def
      rw [← hzg, hcl.closure_eq] at h1
      have ha : a ∈ ({z} : Set (redSub Z)) := h1 ▸ Set.mem_univ a
      have hb : b ∈ ({z} : Set (redSub Z)) := h1 ▸ Set.mem_univ b
      rw [ha, hb]
    have h1 := bpGlue2_topologicalKrullDim_le_zero (redSub Z) hsub
    rw [hdim] at h1
    norm_num at h1
  have hk := Stacks.AlgebraicGeometry.AmpleDimensionOne.ringKrullDim_stalk_eq_one_of_ne_genericPoint
    (redSub Z) hdim hne
  have := (IsRegularLocalRing.iff_finrank_cotangentSpace (R := (redSub Z).presheaf.stalk z)).mp hzreg
  rw [hk] at this
  exact_mod_cast this

theorem finrank_cotangent_eq_dim {k : Type u} [Field k] [IsIntegral X] (f : X ⟶ Spec (.of k))
    [LocallyOfFiniteType f] {n : ℕ} (hdim : topologicalKrullDim X = n) (p : X)
    (hp : IsClosed ({p} : Set X)) (hreg : IsRegularLocalRing (X.presheaf.stalk p)) :
    Module.finrank (ResidueField (X.presheaf.stalk p)) (CotangentSpace (X.presheaf.stalk p)) = n := by
  haveI : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  have h1 := topologicalKrullDim_eq_topologicalKrullDimAt_of_irreducible k X f p
  have h2 := topologicalKrullDimAt_eq_krullDimOfRing_stalk k X f p hp
  have h3 := (IsRegularLocalRing.iff_finrank_cotangentSpace (R := X.presheaf.stalk p)).mp hreg
  rw [← h2, ← h1, hdim] at h3
  exact_mod_cast h3

theorem bpGlue2_stalk_le_ker (I : X.IdealSheafData) (z : I.subscheme) :
    IdealSheafData.stalk I (I.subschemeι z) ≤ RingHom.ker (I.subschemeι.stalkMap z).hom := by
  obtain ⟨U, hU⟩ := Stacks.Divisors.exists_affineOpens_mem (I.subschemeι z)
  rw [IdealSheafData.stalk_eq_map_germ I _ U hU, Ideal.map_le_iff_le_comap]
  intro b hb
  rw [Ideal.mem_comap, RingHom.mem_ker]
  have hb0 : (I.subschemeι.app U).hom b = 0 := by
    have := (Scheme.IdealSheafData.ker_subschemeι_app I U).symm ▸ hb
    simpa using this
  rw [Scheme.Hom.germ_stalkMap_apply, hb0, map_zero]

theorem bpGlue2_stalk_le_ker_comp (I : X.IdealSheafData) {T : Scheme.{u}} (g : T ⟶ I.subscheme)
    (t' : T ⟶ X) (hg : g ≫ I.subschemeι = t') (y : T) :
    IdealSheafData.stalk I (t' y) ≤ RingHom.ker (t'.stalkMap y).hom := by
  subst hg
  intro a ha
  rw [RingHom.mem_ker]
  have := RingHom.mem_ker.mp (bpGlue2_stalk_le_ker I (g y) ha)
  rw [Scheme.Hom.stalkMap_comp]
  show (g.stalkMap y).hom ((I.subschemeι.stalkMap (g y)).hom a) = 0
  rw [this, map_zero]

theorem bpGlue2_range_redSubι (Z : Set X) (hZ : IsClosed Z) : Set.range (redSubι Z) = Z := by
  show Set.range (redIdeal Z).subschemeι = Z
  rw [Scheme.IdealSheafData.range_subschemeι, redIdeal,
    Scheme.IdealSheafData.coe_support_vanishingIdeal]
  exact hZ.closure_eq

theorem isReduced_interSch_of_stalk [IsLocallyNoetherian X] (Z W : Set X) (hZ : IsClosed Z)
    (hW : IsClosed W) (p : X) (hZW : Z ∩ W = {p})
    (h : maximalIdeal (X.presheaf.stalk p) ≤
      IdealSheafData.stalk (redIdeal Z) p ⊔ IdealSheafData.stalk (redIdeal W) p) :
    IsReduced (interSch Z W) := by
  haveI : IsClosedImmersion (redSubι Z) := inferInstanceAs (IsClosedImmersion (redIdeal Z).subschemeι)
  haveI : IsClosedImmersion (redSubι W) := inferInstanceAs (IsClosedImmersion (redIdeal W).subschemeι)
  let T := interSch Z W
  let t : T ⟶ X := Limits.pullback.fst (redSubι Z) (redSubι W) ≫ redSubι Z
  haveI : IsClosedImmersion t := inferInstanceAs (IsClosedImmersion (Limits.pullback.fst (redSubι Z) (redSubι W) ≫ redSubι Z))
  have hcond : Limits.pullback.snd (redSubι Z) (redSubι W) ≫ redSubι W = t :=
    (Limits.pullback.condition).symm
  haveI : ∀ y : T, _root_.IsReduced (T.presheaf.stalk y) := by
    intro y
    have hy : t y = p := by
      have h1 : t y ∈ Z := by
        rw [← bpGlue2_range_redSubι Z hZ]; exact ⟨_, rfl⟩
      have h2 : t y ∈ W := by
        rw [← bpGlue2_range_redSubι W hW, ← hcond]; exact ⟨_, rfl⟩
      have : t y ∈ Z ∩ W := ⟨h1, h2⟩
      rwa [hZW] at this
    subst hy
    have hJZ : IdealSheafData.stalk (redIdeal Z) (t y) ≤ RingHom.ker (t.stalkMap y).hom := by
      exact bpGlue2_stalk_le_ker_comp (redIdeal Z) (Limits.pullback.fst _ _) t rfl y
    have hJW : IdealSheafData.stalk (redIdeal W) (t y) ≤ RingHom.ker (t.stalkMap y).hom :=
      bpGlue2_stalk_le_ker_comp (redIdeal W) (Limits.pullback.snd _ _) t hcond y
    have hmJ : maximalIdeal (X.presheaf.stalk (t y)) ≤ RingHom.ker (t.stalkMap y).hom :=
      h.trans (sup_le hJZ hJW)
    have hJne : RingHom.ker (t.stalkMap y).hom ≠ ⊤ := by
      rw [Ne, Ideal.eq_top_iff_one, RingHom.mem_ker, map_one]
      exact one_ne_zero
    have hJm := IsLocalRing.le_maximalIdeal hJne
    refine ⟨fun r ⟨n, hn⟩ => ?_⟩
    obtain ⟨a, rfl⟩ := Scheme.Hom.stalkMap_surjective t y r
    have hpow : a ^ n ∈ RingHom.ker (t.stalkMap y).hom := by
      rw [RingHom.mem_ker, map_pow]; exact hn
    have : a ∈ maximalIdeal (X.presheaf.stalk (t y)) :=
      (maximalIdeal.isMaximal _).isPrime.mem_of_pow_mem n (hJm hpow)
    exact hmJ this
  exact isReduced_of_isReduced_stalk (X := T)

end KLOS.Link.Res.BP2

end
