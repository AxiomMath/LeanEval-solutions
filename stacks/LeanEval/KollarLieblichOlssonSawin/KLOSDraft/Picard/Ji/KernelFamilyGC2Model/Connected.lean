module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.Ji.KernelFamilyGC2Model.RatioData

set_option maxSynthPendingDepth 3

/-!
# Model of the generic fibre: dimension, connectedness and surjectivity

Part of the split of `KernelFamilyGC2Model`; see that file for the overview.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Order Classical Stacks.Ample
  KLOS.LeanEvalDefs KLOS.Bertini

universe u

namespace KLOS.Ji.GC

section Model

variable {X : Scheme.{u}} {k : Type u} [Field k] {f : X ⟶ Spec (.of k)}
  {L₀ : X.Modules} [IsInvertibleModule X L₀] {d : ℕ}
  {V : KLOS.Bertini.LinSys f (tensorPowModule X L₀ (d : ℤ))} {m : ℕ}
variable (hX : NPVar X k f) [IsProper f]
  (hm : 2 ≤ m) (hdim : topologicalKrullDim X = ((m + 1 : ℕ) : WithBot ℕ∞))
  (hL₀ : IsVeryAmpleModule f L₀) (hd : 2 ≤ d) (τ : Fin (m + 1) → V)
  (hfin : (baseLocus (L := tensorPowModule X L₀ (d : ℤ))
    (fun i => KLOS.Bertini.sec (τ i))).Finite)
  (hred : IsReduced (cut ⊥ (fun _ : Fin (m + 1) => tensorPowModule X L₀ (d : ℤ))
        (fun i => KLOS.Bertini.sec (τ i))).subscheme)
  (X' : Scheme.{u}) (p : X' ⟶ X) (q : X' ⟶ projectiveSpaceOver m (Spec (.of k)))
  (hG : IsGraphClosure (L := tensorPowModule X L₀ (d : ℤ)) (fun i => KLOS.Bertini.sec (τ i))
    f X' p q)
  (hq : IsDominant q)

include hX hm hdim hL₀ hd hfin hred hG hq

variable {τ X' p q} (D : RatioData τ p q hG.over_k)
include D


/-- **(Leaf 6a, `dim Z ≤ 1`.)**  `Z = (Z ∖ B_K) ∪ B_K` with `B_K` finite (`hfin`, base change) and
`Z ∖ B_K ≅ F ∖ E` (`RatioData.iso`); `F` is the generic fibre of `q : X' ⟶ ℙᵐ` with `dim X' = m+1`
(`X'` birational to `X`), so `dim F ≤ 1` (fibre-dimension inequality at the generic point of `ℙᵐ`).
Size: medium. -/
theorem RatioData.dim_modelZ_le : topologicalKrullDim (modelZ τ D.t) ≤ 1 := by
  haveI : IsIntegral X := hX.isIntegral
  haveI : IsLocallyNoetherian X := hX.isLocallyNoetherian
  haveI : LocallyOfFiniteType f := locallyOfFiniteType_of_isProjectiveHom hX.proj
  haveI := hG.isIntegral
  haveI := hG.isProper_p
  haveI := hG.isProper_q
  haveI := hq
  -- `dim F ≤ 1`
  have hX'dim : topologicalKrullDim X' = (((m + 1 : ℕ) : ℕ) : WithBot ℕ∞) := by
    rw [hG.dim_eq_aux hX hfin (by rw [hdim]; exact_mod_cast (by omega : 1 ≤ m + 1))]
    exact hdim
  have hFdim : topologicalKrullDim (q.fiber (genericPoint (projectiveSpaceOver m (Spec (.of k)))))
      ≤ 1 := by
    have := KLOS.Ji.Abstract.topologicalKrullDim_generic_fibre (k := k) (p ≫ f)
      (projectiveSpaceOver m (Spec (.of k)) ↘ Spec (.of k)) q hG.over_k hX'dim
      (KLOS.Ji.Abstract.topologicalKrullDim_projectiveSpaceOver_field m) (by omega)
    rw [this]
    norm_num
  -- the structure morphisms
  haveI : IsProper (Lefschetz.bcStruct f (genK k m)) :=
    (KLOS.Ji.BC.npvar_baseChange_of_npvar (K := genK k m) hX).isProper
  haveI : IsProper (modelHom τ D.t) := by
    unfold modelHom
    infer_instance
  have hc : D.π ≫ modelHom τ D.t = q.fiberToSpecResidueField (genericPoint _) := by
    unfold modelHom
    rw [← Category.assoc, D.comp]
    exact pullback.lift_snd _ _ _
  haveI : LocallyOfFiniteType (D.π ≫ modelHom τ D.t) := by
    rw [hc]
    exact inferInstanceAs (LocallyOfFiniteType (pullback.snd q _))
  haveI : JacobsonSpace (modelZ τ D.t) := LocallyOfFiniteType.jacobsonSpace (modelHom τ D.t)
  -- the base locus is finite
  have hB : (modelBase τ D.t).Finite := by
    haveI := hX.isProper
    have h1 := KLOS.Ji.BC.finite_preimage_baseChange (algebraMap k (genK k m)) f (isClosed_baseLocus _) hfin
    exact h1.preimage (((modelIdeal τ D.t).subschemeι.isClosedEmbedding.injective).injOn)
  have hBc := isClosed_modelBase τ D.t
  -- pointwise bound
  have hpt : ∀ z : modelZ τ D.t,
      topologicalKrullDim (closure {z} : Set (modelZ τ D.t)) ≤ 1 := by
    intro z
    by_cases hz : z ∈ modelBase τ D.t
    · have hbcl : IsClosed ({z} : Set (modelZ τ D.t)) := by
        have hsub : closure ({z} : Set (modelZ τ D.t)) ∩ closedPoints (modelZ τ D.t) ⊆
            modelBase τ D.t := fun x hx =>
          closure_minimal (Set.singleton_subset_iff.mpr hz) hBc hx.1
        have hfc : IsClosed (closure ({z} : Set (modelZ τ D.t)) ∩
            closedPoints (modelZ τ D.t)) := by
          have : closure ({z} : Set (modelZ τ D.t)) ∩ closedPoints (modelZ τ D.t) =
              ⋃ x ∈ closure ({z} : Set (modelZ τ D.t)) ∩ closedPoints (modelZ τ D.t),
                ({x} : Set (modelZ τ D.t)) := (Set.biUnion_of_singleton _).symm
          rw [this]
          exact (hB.subset hsub).isClosed_biUnion fun x hx => hx.2
        have h := JacobsonSpace.closure_inter_closedPoints
          (isClosed_closure : IsClosed (closure ({z} : Set (modelZ τ D.t))))
        rw [hfc.closure_eq] at h
        have hb' : z ∈ closure ({z} : Set (modelZ τ D.t)) ∩ closedPoints (modelZ τ D.t) := by
          rw [h]; exact subset_closure rfl
        exact hb'.2
      rw [hbcl.closure_eq]
      haveI : DiscreteTopology ({z} : Set (modelZ τ D.t)) := inferInstance
      exact (topologicalKrullDim_zero_of_discreteTopology _).trans zero_le_one
    · let V : (modelZ τ D.t).Opens := ⟨(modelBase τ D.t)ᶜ, hBc.isOpen_compl⟩
      have hzV : z ∈ (V : Set (modelZ τ D.t)) := hz
      haveI : IsIso (D.π ∣_ V) := D.iso hX hm hdim hL₀ hd hfin hred hG hq
      let W := D.π ⁻¹ᵁ V
      obtain ⟨w', hw'⟩ := ((inferInstance : Surjective (D.π ∣_ V)).surj) ⟨z, hzV⟩
      let h := Scheme.Hom.homeomorph (D.π ∣_ V)
      have hhw : h w' = ⟨z, hzV⟩ := (Scheme.Hom.homeomorph_apply _ _).trans hw'
      have e1 : topologicalKrullDim (closure {z} : Set (modelZ τ D.t)) =
          topologicalKrullDim (closure {(⟨z, hzV⟩ : V.toScheme)} : Set V.toScheme) := by
        have a := KLOS.Chow.N2.dim_closure_singleton (V.ι ≫ modelHom τ D.t) ⟨z, hzV⟩
        rw [KLOS.Chow.N2.DimUsc.trdegAt_comp (modelHom τ D.t) V.ι ⟨z, hzV⟩] at a
        rw [KLOS.Chow.N2.dim_closure_singleton (modelHom τ D.t) z]
        exact a.symm
      have e2 : topologicalKrullDim (closure {(⟨z, hzV⟩ : V.toScheme)} : Set V.toScheme) =
          topologicalKrullDim (closure {w'} : Set W.toScheme) := by
        rw [← hhw]
        have himg : h '' closure {w'} = closure {h w'} := by
          rw [h.image_closure, Set.image_singleton]
        exact (((Homeomorph.setCongr himg.symm).trans (h.image _).symm)).isHomeomorph.topologicalKrullDim_eq
      have e3 : topologicalKrullDim (closure {w'} : Set W.toScheme) =
          topologicalKrullDim (closure {W.ι w'} : Set (q.fiber (genericPoint _))) := by
        have a := KLOS.Chow.N2.dim_closure_singleton (W.ι ≫ (D.π ≫ modelHom τ D.t)) w'
        rw [KLOS.Chow.N2.DimUsc.trdegAt_comp (D.π ≫ modelHom τ D.t) W.ι w'] at a
        rw [KLOS.Chow.N2.dim_closure_singleton (D.π ≫ modelHom τ D.t) (W.ι w')]
        exact a
      rw [e1, e2, e3]
      exact (topologicalKrullDim_subspace_le _ _).trans hFdim
  have := topologicalKrullDim_le_of_forall_closure (X := modelZ τ D.t)
    (S := Set.univ) isClosed_univ (d := 1) (fun x _ => hpt x)
  rwa [(Homeomorph.Set.univ (modelZ τ D.t)).isHomeomorph.topologicalKrullDim_eq] at this

/-- **(Leaf 6b, `dim Z ≥ 1`.)**  `Z` is cut out in the `(m+1)`-dimensional integral `X_K` by `m`
equations and is nonempty (it receives the nonempty `F`), so by Krull's height theorem every
irreducible component of `Z` has dimension `≥ 1`.  Size: medium. -/
theorem RatioData.one_le_dim_modelZ : 1 ≤ topologicalKrullDim (modelZ τ D.t) := by
  haveI : LocallyOfFiniteType f := (hX.isProper).toLocallyOfFiniteType
  haveI hXK := KLOS.Ji.BC.npvar_baseChange_of_npvar (K := genK k m) hX
  haveI : IrreducibleSpace (Bertini.baseChange f (genK k m)) :=
    KLOS.Ji.BC.irreducibleSpace_baseChange_of_npvar hX
  haveI : LocallyOfFiniteType (Lefschetz.bcStruct f (genK k m)) := inferInstance
  haveI : IsLocallyNoetherian (Bertini.baseChange f (genK k m)) := inferInstance
  haveI : IsLocallyNoetherian (modelZ τ D.t) :=
    isLocallyNoetherian_of_isClosedImmersion (modelIdeal τ D.t).subschemeι
  have hXd : topologicalKrullDim (Bertini.baseChange f (genK k m)) = ((m + 1 : ℕ) : WithBot ℕ∞) := by
    rw [KLOS.Ji.BC.topologicalKrullDim_baseChange_eq f, hdim]
  haveI := hG.isProper_q
  -- a point of `Z`
  have hsurjq : Function.Surjective q := by
    have : Set.range q = Set.univ :=
      (hq.denseRange.closure_eq ▸ (q.isClosedMap.isClosed_range.closure_eq).symm)
    exact Set.range_eq_univ.1 this
  obtain ⟨x0, hx0⟩ := hsurjq (genericPoint _)
  haveI : Nonempty (q.fiber (genericPoint _)) :=
    ⟨(q.fiberHomeo (genericPoint _)).symm ⟨x0, hx0⟩⟩
  obtain ⟨w⟩ := this
  obtain ⟨p, hp, -⟩ := exists_specializes_closedPoint (modelZ τ D.t) (D.π w)
  set ι := (modelIdeal τ D.t).subschemeι
  have hpc : IsClosed ({ι p} : Set (Bertini.baseChange f (genK k m))) := by
    rw [← Set.image_singleton]
    exact ι.isClosedEmbedding.isClosedMap _ hp
  have hh : Order.height (ι p) = 0 := by
    rw [Order.height_eq_zero]
    intro y hy
    rw [Scheme.le_iff_specializes] at hy ⊢
    have := (specializes_iff_mem_closure.mp hy)
    rw [hpc.closure_eq] at this
    rw [Set.mem_singleton_iff.mp this]
  have hdimY := KLOS.height_add_coheight_eq (f := Lefschetz.bcStruct f (genK k m)) (ι p)
  rw [hXd, hh, ← ringKrullDim_stalk_eq_coheight] at hdimY
  have hrk : (Lefschetz.bcModule f (genK k m) (tensorPowModule X L₀ (d : ℤ))) = _ := rfl
  have key := KLOS.Ji.ringKrullDim_stalk_le_cut
    (fun _ : Fin m => Lefschetz.bcModule f (genK k m) (tensorPowModule X L₀ (d : ℤ)))
    (ratioSec τ D.t) p
  have hle := Stacks.AlgebraicGeometry.NormalizationQuotient.ringKrullDim_stalk_le_topologicalKrullDim
    (modelZ τ D.t) p
  refine le_trans ?_ hle
  have key' : ringKrullDim ((Bertini.baseChange f (genK k m)).presheaf.stalk (ι p)) ≤
      ringKrullDim ((modelZ τ D.t).presheaf.stalk p) + m := key
  rw [WithBot.coe_zero, zero_add] at hdimY
  rw [← hdimY] at key'
  exact KLOS.Ji.one_le_of_succ_le_add_nat _ m key'

/-- `dim Z = 1`. -/
theorem RatioData.dim_modelZ : topologicalKrullDim (modelZ τ D.t) = 1 :=
  le_antisymm (D.dim_modelZ_le hX hm hdim hL₀ hd hfin hred hG hq)
    (D.one_le_dim_modelZ hX hm hdim hL₀ hd hfin hred hG hq)

/-- **`Z` is geometrically connected over `K`**, by the (normal, complete-intersection) Bertini
connectedness theorem on the normal projective `X_K`, using `dim Z = 1`. -/
theorem RatioData.geometricallyConnected_model :
    GeometricallyConnected (modelHom τ D.t) := by
  haveI := hX.charZero
  haveI : CharZero (genK k m) := charZero_residueField_projectiveSpace m
  have hXK := KLOS.Ji.BC.npvar_baseChange_of_npvar (K := genK k m) hX
  haveI : IsProper (Lefschetz.bcStruct f (genK k m)) := hXK.isProper
  haveI : IsNormal (Bertini.baseChange f (genK k m)) := isNormal_of_isNormalScheme hXK.normal
  have hGI : GeometricallyIrreducible (Lefschetz.bcStruct f (genK k m)) :=
    KLOS.Ji.BC.geometricallyIrreducible_of_npvar hXK
  haveI : IsIntegral X := hX.isIntegral
  haveI : IsLocallyNoetherian X := hX.isLocallyNoetherian
  have hamp : Scheme.Modules.IsAmple (Bertini.baseChange f (genK k m))
      (Lefschetz.bcModule f (genK k m) (tensorPowModule X L₀ (d : ℤ))) :=
    KLOS.Ji.BC.isAmple_pullback_fst f (Spec.map (CommRingCat.ofHom (algebraMap k (genK k m)))) _ (KLOS.Ji.isAmple_tpow_of_veryAmple' L₀ hL₀ (by omega))
  have hZ := D.dim_modelZ hX hm hdim hL₀ hd hfin hred hG hq
  have hXd : topologicalKrullDim (Bertini.baseChange f (genK k m)) = ((m + 1 : ℕ) : WithBot ℕ∞) := by
    rw [(haveI : LocallyOfFiniteType f := (hX.isProper).toLocallyOfFiniteType; KLOS.Ji.BC.topologicalKrullDim_baseChange_eq f), hdim]
  exact geometricallyConnected_of_ample_sci (Lefschetz.bcStruct f (genK k m)) hGI
    (fun _ : Fin m => Lefschetz.bcModule f (genK k m) (tensorPowModule X L₀ (d : ℤ)))
    (fun _ => hamp) (ratioSec τ D.t)
    (by show 0 < topologicalKrullDim (modelZ τ D.t); rw [hZ]; exact_mod_cast Nat.one_pos)
    (by
      show ((m : ℕ) : WithBot ℕ∞) + topologicalKrullDim (modelZ τ D.t) = _
      rw [hZ, hXd]; norm_cast)

/-- **(Leaf 5a-i, the local ring of `(X_K)_L` at a point over the base locus.)**  For a point `x` of
`(X_K)_L = X_K ×_K L` lying over the base locus `B` of `τ`, the stalk `R = 𝒪_{(X_K)_L,x}` is a regular
local ring of dimension `m + 1` whose maximal ideal is generated by `m+1` elements `a₀,…,a_m`
(the pulled-back `τᵢ`, in a local trivialisation of `L`), and the image of the stalk of the ideal
of `Z` is generated by `a_{i+1} - cᵢ a₀` for some `cᵢ ∈ R` (the images of `tᵢ`).
Proof: by `hred`, `𝒪_{X,β}/(τ)` is a reduced Artinian local ring, so a field, so `(τᵢ) = 𝔪_β`
and `dim 𝒪_{X,β} = m+1` (closed point of a variety, `hdim`), hence `𝒪_{X,β}` is regular;
`isRegularLocalRing_stalk_bc` and `isRegularLocalRing_stalk_baseChange` (char `0`) give regularity of
`R`; `R/(τ) = (𝒪_{X,β}/(τ)) ⊗ …` is a localization of the reduced `κ(β) ⊗_k L`, so a field, so
`(τ) = 𝔪_R`, and `dim R = m+1` by flatness (`dim R = dim 𝒪_{X,β} + dim` of the fibre `= m+1`);
the last claim is `exists_stalk_cut_eq_span` with a trivialisation. -/
theorem RatioData.stalk_data (L : Type u) [Field L]
    (y : Spec (.of L) ⟶ Spec (.of (genK k m)))
    (x : ↥(pullback (Lefschetz.bcStruct f (genK k m)) y))
    (hx : Lefschetz.bcProj f (genK k m) (pullback.fst (Lefschetz.bcStruct f (genK k m)) y x) ∈
      baseLocus (L := tensorPowModule X L₀ (d : ℤ)) (fun i => KLOS.Bertini.sec (τ i))) :
    ∃ (a : Fin (m + 1) → (pullback (Lefschetz.bcStruct f (genK k m)) y).presheaf.stalk x)
      (c : Fin m → (pullback (Lefschetz.bcStruct f (genK k m)) y).presheaf.stalk x),
      IsRegularLocalRing ((pullback (Lefschetz.bcStruct f (genK k m)) y).presheaf.stalk x) ∧
      ringKrullDim ((pullback (Lefschetz.bcStruct f (genK k m)) y).presheaf.stalk x) =
        ((m + 1 : ℕ) : WithBot ℕ∞) ∧
      Ideal.span (Set.range a) = IsLocalRing.maximalIdeal
        ((pullback (Lefschetz.bcStruct f (genK k m)) y).presheaf.stalk x) ∧
      Ideal.map ((pullback.fst (Lefschetz.bcStruct f (genK k m)) y).stalkMap x).hom
        (IdealSheafData.stalk (modelIdeal τ D.t)
          (pullback.fst (Lefschetz.bcStruct f (genK k m)) y x)) =
        Ideal.span (Set.range fun i : Fin m => a i.succ - c i * a 0) := by
  classical
  haveI : LocallyOfFiniteType f := (hX.isProper).toLocallyOfFiniteType
  haveI : CharZero k := hX.charZero
  haveI : IsLocallyNoetherian (pullback (Lefschetz.bcStruct f (genK k m)) y) :=
    LocallyOfFiniteType.isLocallyNoetherian (pullback.snd (Lefschetz.bcStruct f (genK k m)) y)
  let x' := pullback.fst (Lefschetz.bcStruct f (genK k m)) y x
  let β := Lefschetz.bcProj f (genK k m) x'
  haveI : JacobsonSpace X := LocallyOfFiniteType.jacobsonSpace f
  have hβcl : IsClosed ({β} : Set X) :=
    isClosed_singleton_of_mem_finite_closed (isClosed_baseLocus _) hfin hx
  obtain ⟨hcutβ, hdimβ⟩ := stalk_base_cut_eq_max hX hdim τ hfin hred β hx
  obtain ⟨hmax, hdimR⟩ := stalk_max_map_of_closed L y x hβcl
  obtain ⟨φ, hφ, hcut⟩ := exists_stalkCoord_cut
    (Lefschetz.bcModule f (genK k m) (tensorPowModule X L₀ (d : ℤ))) x'
  let ρ := (pullback.fst (Lefschetz.bcStruct f (genK k m)) y).stalkMap x
  let u : Fin (m + 1) → Γ(Lefschetz.bcModule f (genK k m) (tensorPowModule X L₀ (d : ℤ)), ⊤) :=
    fun i => Lefschetz.bcSec f (genK k m) (tensorPowModule X L₀ (d : ℤ))
      (τ i : Stacks.Bertini.globalSections k f _)
  let a : Fin (m + 1) → (pullback (Lefschetz.bcStruct f (genK k m)) y).presheaf.stalk x :=
    fun i => ρ.hom (φ (u i))
  let c : Fin m → (pullback (Lefschetz.bcStruct f (genK k m)) y).presheaf.stalk x :=
    fun i => ρ.hom ((Bertini.baseChange f (genK k m)).presheaf.germ ⊤ x' trivial
      ((Lefschetz.bcStruct f (genK k m)).appTop
        ((Scheme.ΓSpecIso (.of (genK k m))).inv (D.t i))))
  have hspan : Ideal.span (Set.range a) = IsLocalRing.maximalIdeal
      ((pullback (Lefschetz.bcStruct f (genK k m)) y).presheaf.stalk x) := by
    have e1 : Ideal.map ρ.hom (Ideal.span (Set.range fun i => φ (u i))) = Ideal.span (Set.range a) := by
      rw [Ideal.map_span, ← Set.range_comp]; rfl
    have e2 := stalk_cut_bc τ x'
    rw [hcutβ] at e2
    have e3 : (pullback.fst (Lefschetz.bcStruct f (genK k m)) y ≫ Lefschetz.bcProj f (genK k m)).stalkMap x
        = (Lefschetz.bcProj f (genK k m)).stalkMap x' ≫ ρ := Scheme.Hom.stalkMap_comp _ _ _
    have e4 : Ideal.map ((pullback.fst (Lefschetz.bcStruct f (genK k m)) y ≫
          Lefschetz.bcProj f (genK k m)).stalkMap x).hom
        (IsLocalRing.maximalIdeal (X.presheaf.stalk β)) =
        Ideal.map ρ.hom (Ideal.map ((Lefschetz.bcProj f (genK k m)).stalkMap x').hom
          (IsLocalRing.maximalIdeal (X.presheaf.stalk β))) := by
      rw [Ideal.map_map, e3]; rfl
    rw [e4, e2] at hmax
    rw [← hmax, ← e1, ← hcut (m + 1) u]
  have hdimR' : ringKrullDim ((pullback (Lefschetz.bcStruct f (genK k m)) y).presheaf.stalk x) =
      ((m + 1 : ℕ) : WithBot ℕ∞) := hdimR.trans hdimβ
  refine ⟨a, c, ?_, hdimR', hspan, ?_⟩
  · haveI : IsNoetherianRing ((pullback (Lefschetz.bcStruct f (genK k m)) y).presheaf.stalk x) :=
      inferInstance
    refine IsRegularLocalRing.of_spanFinrank_maximalIdeal_le _ ?_
    rw [← hspan, hdimR']
    have h3 := Submodule.spanFinrank_span_le_encard
      (R := (pullback (Lefschetz.bcStruct f (genK k m)) y).presheaf.stalk x) (Set.range a)
    have h4 : (Set.range a).encard ≤ (m + 1 : ℕ) := by
      calc (Set.range a).encard = (a '' Set.univ).encard := by rw [Set.image_univ]
        _ ≤ (Set.univ : Set (Fin (m + 1))).encard := Set.encard_image_le _ _
        _ = (m + 1 : ℕ) := by simp
    exact_mod_cast h3.trans h4
  · show Ideal.map ρ.hom (IdealSheafData.stalk (cut ⊥ (fun _ : Fin m =>
        Lefschetz.bcModule f (genK k m) (tensorPowModule X L₀ (d : ℤ))) (ratioSec τ D.t)) x') = _
    rw [hcut m (ratioSec τ D.t), Ideal.map_span, ← Set.range_comp]
    congr 1
    ext w
    simp only [Set.mem_range, Function.comp]
    refine exists_congr fun i => ?_
    have hsm : ratioSec τ D.t i = u i.succ -
        ((Lefschetz.bcStruct f (genK k m)).appTop
          ((Scheme.ΓSpecIso (.of (genK k m))).inv (D.t i))) • u 0 := rfl
    rw [hsm, map_sub, hφ, map_sub, map_mul]

/-- **(Leaf 5a, the local ring of `Z_L` at a point over the base locus is a domain.)**
For a field extension `K ⊆ L` (via `y`) and a point `z` of `Z_L = Z ×_K L` above `B_K`, the stalk
`𝒪_{Z_L,z}` is a domain.  Proof: `Z_L ⊆ X_L` is cut out by the pulled-back `s_i = τ_{i+1} - t_i τ_0`.
Let `x` be the image of `z` in `X_L`, over a point `β ∈ B` (closed, `B` finite).  By `hred`,
`𝒪_{X,β}/(τ_0,…,τ_m)` is a reduced Artinian local ring, i.e. a field, so `(τ_i) = 𝔪_β`, and
`dim 𝒪_{X,β} = m + 1` (`hdim`, closed point of a variety); `𝒪_{X_L,x}` is regular
(`isRegularLocalRing_stalk_baseChange`, char `0`) of dimension `m+1` and its maximal ideal is
generated by the `τ_i` (`κ(β) ⊗_k L` is reduced), hence by `τ_0, s_1,…,s_m`.  Conclude with
`isDomain_quotient_of_span_gens` (pure algebra, `KernelFamilyGC2Branch`) and `𝒪_{Z_L,z} ≅ 𝒪_{X_L,x}/(s)`. -/
theorem RatioData.isDomain_stalk_of_mem_base (L : Type u) [Field L]
    (y : Spec (.of L) ⟶ Spec (.of (genK k m))) (z : ↥(pullback (modelHom τ D.t) y)) :
    pullback.fst (modelHom τ D.t) y z ∈ modelBase τ D.t →
      IsDomain ((pullback (modelHom τ D.t) y).presheaf.stalk z) := by
  intro hz
  obtain ⟨x, hx, ⟨e⟩⟩ := exists_stalk_equiv_pullback_comp (modelIdeal τ D.t)
    (Lefschetz.bcStruct f (genK k m)) y z
  have hxB : Lefschetz.bcProj f (genK k m) (pullback.fst (Lefschetz.bcStruct f (genK k m)) y x) ∈
      baseLocus (L := tensorPowModule X L₀ (d : ℤ)) (fun i => KLOS.Bertini.sec (τ i)) := by
    rw [hx]; exact hz
  obtain ⟨a, c, hreg, hdim', hspan, hJ⟩ := D.stalk_data hX hm hdim hL₀ hd hfin hred hG hq L y x hxB
  rw [hJ] at e
  haveI := hreg
  haveI := isDomain_quotient_of_span_gens hdim' a hspan c
  exact e.toMulEquiv.isDomain

/-- **(Leaf 5, single geometric branch at the base locus.)**  For every field extension `K ⊆ L`
and every point `z` of `Z_L` above `B_K`, any two generizations `w₁, w₂` of `z` have a common
generization.  Proof: by `hred` and `isRegularLocalRing_stalk_baseChange`, the `τᵢ` generate `𝔪_β` at
`β ∈ B`, so `Z_L` is regular of dimension one (a regular local ring, hence a domain) at `z`, so
the generizations of `z` form a chain / there is a unique generic point of the local scheme
`Spec 𝒪_{Z_L,z}`.  Size: large (needs the regular-sequence computation of `𝒪_{Z_L,z}`). -/
theorem RatioData.branch (L : Type u) [Field L] (y : Spec (.of L) ⟶ Spec (.of (genK k m)))
    (z : ↥(pullback (modelHom τ D.t) y)) :
    pullback.fst (modelHom τ D.t) y z ∈ modelBase τ D.t →
      ∀ w₁ w₂ : ↥(pullback (modelHom τ D.t) y), w₁ ⤳ z → w₂ ⤳ z → ∃ ξ, ξ ⤳ w₁ ∧ ξ ⤳ w₂ := by
  intro hz w₁ w₂ h₁ h₂
  haveI := D.isDomain_stalk_of_mem_base hX hm hdim hL₀ hd hfin hred hG hq L y z hz
  exact exists_common_generization_of_isDomain_stalk z inferInstance h₁ h₂

/-- **(Leaf 2, surjectivity.)**  `π` is surjective: it is proper, hence closed, and its image
contains the dense subset `Z ∖ B_K` (leaf `RatioData.iso`), and `Z ∖ B_K` is dense in `Z` since
every irreducible component of `Z` has dimension `≥ 1` (cut by `m` equations in the
`(m+1)`-dimensional integral `X_K`) while `B_K` is finite.  Size: small-medium. -/
theorem RatioData.surj : Surjective D.π := by
  haveI := hX.charZero
  haveI : CharZero (genK k m) := charZero_residueField_projectiveSpace m
  have hXK := KLOS.Ji.BC.npvar_baseChange_of_npvar (K := genK k m) hX
  haveI : IsProper (Lefschetz.bcStruct f (genK k m)) := hXK.isProper
  have hGI : GeometricallyIrreducible (Lefschetz.bcStruct f (genK k m)) :=
    KLOS.Ji.BC.geometricallyIrreducible_of_npvar hXK
  haveI : IsIntegral X := hX.isIntegral
  haveI : IsLocallyNoetherian X := hX.isLocallyNoetherian
  have hamp : Scheme.Modules.IsAmple (Bertini.baseChange f (genK k m))
      (Lefschetz.bcModule f (genK k m) (tensorPowModule X L₀ (d : ℤ))) :=
    KLOS.Ji.BC.isAmple_pullback_fst f (Spec.map (CommRingCat.ofHom (algebraMap k (genK k m)))) _ (KLOS.Ji.isAmple_tpow_of_veryAmple' L₀ hL₀ (by omega))
  have hr : ((m : ℕ) : WithBot ℕ∞) + 1 ≤ topologicalKrullDim (Bertini.baseChange f (genK k m)) := by
    rw [(haveI : LocallyOfFiniteType f := (hX.isProper).toLocallyOfFiniteType; KLOS.Ji.BC.topologicalKrullDim_baseChange_eq f), hdim]
    push_cast
    exact le_rfl
  have hgc := D.geometricallyConnected_model hX hm hdim hL₀ hd hfin hred hG hq
  haveI : IsProper (modelHom τ D.t) := by
    unfold modelHom
    infer_instance
  haveI : LocallyOfFiniteType (modelHom τ D.t) := inferInstance
  haveI : JacobsonSpace (modelZ τ D.t) := LocallyOfFiniteType.jacobsonSpace (modelHom τ D.t)
  haveI : GeometricallyConnected (modelHom τ D.t) := hgc
  haveI : ConnectedSpace (modelZ τ D.t) :=
    GeometricallyConnected.connectedSpace_of_subsingleton (f := modelHom τ D.t)
  haveI := hG.isProper_q
  have hBfin : (modelBase τ D.t).Finite := by
    haveI : LocallyOfFiniteType f := (hX.isProper).toLocallyOfFiniteType
    have h1 := KLOS.Ji.BC.finite_preimage_baseChange (algebraMap k (genK k m)) f
      (isClosed_baseLocus _) hfin
    exact h1.preimage (Scheme.Hom.isEmbedding _).injective.injOn
  have hRcl : IsClosed (Set.range D.π) :=
    (haveI := D.proper hX hm hdim hL₀ hd hfin hred hG hq; D.π.isClosedMap.isClosed_range)
  have hsub : (modelBase τ D.t)ᶜ ⊆ Set.range D.π := by
    intro z hz
    haveI := D.iso hX hm hdim hL₀ hd hfin hred hG hq
    set U : (modelZ τ D.t).Opens :=
      ⟨(modelBase τ D.t)ᶜ, (isClosed_modelBase τ D.t).isOpen_compl⟩
    obtain ⟨x, hx⟩ := (Scheme.Hom.homeomorph (D.π ∣_ U)).surjective (⟨z, hz⟩ : U)
    refine ⟨x.1, ?_⟩
    exact (morphismRestrict_base_coe D.π U x).symm.trans (congr_arg Subtype.val hx)
  have hne : (modelBase τ D.t)ᶜ.Nonempty := by
    have hsurjq : Function.Surjective q := by
      have : Set.range q = Set.univ :=
        (hq.denseRange.closure_eq ▸ (q.isClosedMap.isClosed_range.closure_eq).symm)
      exact Set.range_eq_univ.1 this
    obtain ⟨x, hx⟩ := hsurjq (genericPoint _)
    haveI : Nonempty (q.fiber (genericPoint _)) :=
      ⟨(q.fiberHomeo (genericPoint _)).symm ⟨x, hx⟩⟩
    obtain ⟨w, hw⟩ := (D.dense hX hm hdim hL₀ hd hfin hred hG hq).nonempty
    exact ⟨_, hw⟩
  have := eq_univ_of_connected_compl_finite hRcl hBfin
    (isClosed_singleton_of_finite_closed (isClosed_modelBase τ D.t) hBfin) hsub hne
  exact ⟨Set.range_eq_univ.1 this⟩

omit D

/-- **Assembly.**  A `RatioData` yields the `ConnectedModel` of the generic fibre; `geomConn` is
`RatioData.geometricallyConnected_model` (normal Bertini connectedness). -/
theorem connectedModel_of_ratioData (D : RatioData τ p q hG.over_k) :
    Nonempty (ConnectedModel (q.fiberToSpecResidueField (genericPoint _))) := by
  haveI := hX.charZero
  haveI : CharZero (genK k m) := charZero_residueField_projectiveSpace m
  have hXK := KLOS.Ji.BC.npvar_baseChange_of_npvar (K := genK k m) hX
  haveI : IsProper (Lefschetz.bcStruct f (genK k m)) := hXK.isProper
  have hGI : GeometricallyIrreducible (Lefschetz.bcStruct f (genK k m)) :=
    KLOS.Ji.BC.geometricallyIrreducible_of_npvar hXK
  haveI : IsIntegral X := hX.isIntegral
  haveI : IsLocallyNoetherian X := hX.isLocallyNoetherian
  have hamp : Scheme.Modules.IsAmple (Bertini.baseChange f (genK k m))
      (Lefschetz.bcModule f (genK k m) (tensorPowModule X L₀ (d : ℤ))) :=
    KLOS.Ji.BC.isAmple_pullback_fst f (Spec.map (CommRingCat.ofHom (algebraMap k (genK k m)))) _ (KLOS.Ji.isAmple_tpow_of_veryAmple' L₀ hL₀ (by omega))
  have hr : ((m : ℕ) : WithBot ℕ∞) + 1 ≤ topologicalKrullDim (Bertini.baseChange f (genK k m)) := by
    rw [(haveI : LocallyOfFiniteType f := (hX.isProper).toLocallyOfFiniteType; KLOS.Ji.BC.topologicalKrullDim_baseChange_eq f), hdim]
    push_cast
    exact le_rfl
  have hgc := D.geometricallyConnected_model hX hm hdim hL₀ hd hfin hred hG hq
  have hcl : IsClosed (modelBase τ D.t) := isClosed_modelBase τ D.t
  haveI := D.proper hX hm hdim hL₀ hd hfin hred hG hq
  haveI := D.surj hX hm hdim hL₀ hd hfin hred hG hq
  haveI : IsProper (modelHom τ D.t) := by unfold modelHom; infer_instance
  refine ⟨{
    Z := modelZ τ D.t
    g := modelHom τ D.t
    π := D.π
    comp := ?_
    geomConn := hgc
    lft := by show LocallyOfFiniteType (modelHom τ D.t); infer_instance
    qc := by show QuasiCompact (modelHom τ D.t); infer_instance
    proper := inferInstance
    surj := inferInstance
    B := modelBase τ D.t
    isClosed_B := hcl
    iso := D.iso hX hm hdim hL₀ hd hfin hred hG hq
    dense := D.dense hX hm hdim hL₀ hd hfin hred hG hq
    branch := fun L _ y z hz w₁ w₂ h₁ h₂ =>
      D.branch hX hm hdim hL₀ hd hfin hred hG hq L y z hz w₁ w₂ h₁ h₂ }⟩
  have key : D.π ≫ modelHom τ D.t =
      genFibreToBC p q hG.over_k ≫ Lefschetz.bcStruct f (genK k m) := by
    unfold modelHom
    rw [← Category.assoc, D.comp]
  exact key.trans (pullback.lift_snd _ _ _)


end Model

end KLOS.Ji.GC

end
