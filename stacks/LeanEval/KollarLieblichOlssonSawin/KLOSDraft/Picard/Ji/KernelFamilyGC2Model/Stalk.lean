module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.Ji.KernelFamilyGC2Model.Base

set_option maxSynthPendingDepth 3

/-!
# Model of the generic fibre: stalk computations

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

/-- A choice of the ratios `tᵢ ∈ K` together with the factorisation `π : F ⟶ Z(t)` of
`F ⟶ X_K`. -/
structure RatioData (τ : Fin (m + 1) → V) {X' : Scheme.{u}} (p : X' ⟶ X)
    (q : X' ⟶ projectiveSpaceOver m (Spec (.of k)))
    (hq : q ≫ projectiveSpaceOver m (Spec (.of k)) ↘ Spec (.of k) = p ≫ f) where
  t : Fin m → genK k m
  π : q.fiber (genericPoint _) ⟶ modelZ τ t
  comp : π ≫ (modelIdeal τ t).subschemeι = genFibreToBC p q hq

/-- **The ratio relation for a point of `Z`.**  If `(a, b) : T ⟶ X_K` factors through `Z(t)`, then
`a^* τᵢ₊₁ = b^* tᵢ · a^* τ₀`. -/
theorem ratio_rel_of_factors (τ : Fin (m + 1) → V) (t : Fin m → genK k m) {T : Scheme.{u}}
    (g : T ⟶ Bertini.baseChange f (genK k m)) (π : T ⟶ modelZ τ t)
    (hπ : π ≫ (modelIdeal τ t).subschemeι = g) (i : Fin m) :
    pullbackGlobalSections (g ≫ Lefschetz.bcProj f (genK k m)) (tensorPowModule X L₀ (d : ℤ))
        (KLOS.Bertini.sec (τ i.succ)) =
      (g ≫ Lefschetz.bcStruct f (genK k m)).appTop
          ((Scheme.ΓSpecIso (.of (genK k m))).inv (t i)) •
        pullbackGlobalSections (g ≫ Lefschetz.bcProj f (genK k m)) (tensorPowModule X L₀ (d : ℤ))
          (KLOS.Bertini.sec (τ 0)) := by
  have h0 := pullback_eq_zero_of_factors_cut
    (fun _ : Fin m => Lefschetz.bcModule f (genK k m) (tensorPowModule X L₀ (d : ℤ)))
    (ratioSec τ t) g π hπ i
  have h1 : pullbackGlobalSections g (Lefschetz.bcModule f (genK k m) (tensorPowModule X L₀ (d : ℤ)))
      (Lefschetz.bcSec f (genK k m) (tensorPowModule X L₀ (d : ℤ))
        (τ i.succ : Stacks.Bertini.globalSections k f _)) =
      g.appTop ((Lefschetz.bcStruct f (genK k m)).appTop ((Scheme.ΓSpecIso (.of (genK k m))).inv (t i))) •
        pullbackGlobalSections g (Lefschetz.bcModule f (genK k m) (tensorPowModule X L₀ (d : ℤ)))
          (Lefschetz.bcSec f (genK k m) (tensorPowModule X L₀ (d : ℤ))
            (τ 0 : Stacks.Bertini.globalSections k f _)) := by
    let A : Γ(Lefschetz.bcModule f (genK k m) (tensorPowModule X L₀ (d : ℤ)), ⊤) :=
      Lefschetz.bcSec f (genK k m) (tensorPowModule X L₀ (d : ℤ))
        (τ i.succ : Stacks.Bertini.globalSections k f _)
    let B : Γ(Lefschetz.bcModule f (genK k m) (tensorPowModule X L₀ (d : ℤ)), ⊤) :=
      Lefschetz.bcSec f (genK k m) (tensorPowModule X L₀ (d : ℤ))
        (τ 0 : Stacks.Bertini.globalSections k f _)
    have h0' : pullbackGlobalSections g (Lefschetz.bcModule f (genK k m) (tensorPowModule X L₀ (d : ℤ))) A -
      pullbackGlobalSections g (Lefschetz.bcModule f (genK k m) (tensorPowModule X L₀ (d : ℤ)))
        ((Lefschetz.bcStruct f (genK k m)).appTop ((Scheme.ΓSpecIso (.of (genK k m))).inv (t i)) • B) = 0 := by
      rw [← map_sub]; exact h0
    rw [sub_eq_zero, AlgebraicGeometry.SectionsEqualizer.pullbackGlobalSections_smul] at h0'
    exact h0'
  have h2 := (pullbackGlobalSections_comp_rel_iff g (Lefschetz.bcProj f (genK k m))
    (tensorPowModule X L₀ (d : ℤ)) (KLOS.Bertini.sec (τ i.succ)) (KLOS.Bertini.sec (τ 0))
    (g.appTop ((Lefschetz.bcStruct f (genK k m)).appTop
      ((Scheme.ΓSpecIso (.of (genK k m))).inv (t i))))).2 h1
  exact h2

/-- The coordinates `(1, t₁, …, t_m)` of the `K`-point `[1 : t]` as functions on `Spec K`. -/
def tcoord (t : Fin m → genK k m) : Fin (m + 1) → Γ(Spec (.of (genK k m)), ⊤) :=
  Fin.cons 1 fun j => (Scheme.ΓSpecIso (.of (genK k m))).inv (t j)

theorem span_tcoord (t : Fin m → genK k m) : Ideal.span (Set.range (tcoord t)) = ⊤ :=
  (Ideal.eq_top_iff_one _).2 (by
    have : tcoord t 0 = 1 := rfl
    exact this ▸ Ideal.subset_span (Set.mem_range_self 0))

/-- **The graph map at a point of `Z`, on the integral model.**  If `(a, b) : T ⟶ U_K` factors
through `Z(t)`, then `φ_U ∘ a = [1 : t] ∘ b` after composing to `ℙᵐ_ℤ`. -/
theorem comp_graphMap_toIntegral_eq (τ : Fin (m + 1) → V) (t : Fin m → genK k m) {T : Scheme.{u}}
    (a : T ⟶ (baseFreeOpen (L := tensorPowModule X L₀ (d : ℤ))
      (fun i => KLOS.Bertini.sec (τ i)) : Scheme.{u}))
    (b : T ⟶ Spec (.of (genK k m)))
    (hab : (a ≫ (baseFreeOpen (L := tensorPowModule X L₀ (d : ℤ))
      (fun i => KLOS.Bertini.sec (τ i))).ι) ≫ f = b ≫ Spec.map (CommRingCat.ofHom (algebraMap k (genK k m))))
    (π : T ⟶ modelZ τ t)
    (hπ : π ≫ (modelIdeal τ t).subschemeι = pullback.lift (a ≫ (baseFreeOpen (L := tensorPowModule X L₀ (d : ℤ))
        (fun i => KLOS.Bertini.sec (τ i))).ι) b hab) :
    a ≫ graphMap (L := tensorPowModule X L₀ (d : ℤ)) (fun i => KLOS.Bertini.sec (τ i)) f ≫
        projectiveSpaceOver.toIntegralAtUniverse m (Spec (.of k)) =
      b ≫ Stacks.ProjectiveSpaceModuli.homOfCoords (tcoord t) (span_tcoord t) := by
  rw [Stacks.ProjectiveSpaceModuli.comp_homOfCoords]
  unfold graphMap
  rw [Stacks.ProjectiveFromSections.toProjectiveSpaceOver_snd]
  refine comp_toProjectiveSpaceAtUniverse_eq_homOfCoords _ _ a _ ?_ ?_
  · exact map_one _
  · intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp only [tcoord, Fin.cons_zero, map_one, one_smul]
    · have h := ratio_rel_of_factors τ t _ π hπ j
      rw [pullback.lift_fst, pullback.lift_snd] at h
      exact (pullbackGlobalSections_comp_rel_iff a _ _ _ _ _).1 h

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

/-- **Stalk of a cut via a single coordinate.**  With `φ` as in `exists_stalkCoord`, the stalk at `z`
of the ideal of `V(s₁,…,s_n)` (all `sᵢ` sections of the same invertible `M`) is generated by the
`φ sᵢ`. -/
theorem exists_stalkCoord_cut {Y : Scheme.{u}} (M : Y.Modules)
    [AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFreeOfRank.{u, u, u} M 1] (z : Y) :
    ∃ φ : Γ(M, ⊤) →+ Y.presheaf.stalk z,
      (∀ (r : Γ(Y, ⊤)) (s : Γ(M, ⊤)), φ (r • s) = Y.presheaf.germ ⊤ z trivial r * φ s) ∧
      ∀ (n : ℕ) (s : Fin n → Γ(M, ⊤)),
        IdealSheafData.stalk (KLOS.Bertini.cut ⊥ (fun _ : Fin n => M) s) z =
          Ideal.span (Set.range fun i => φ (s i)) := by
  obtain ⟨φ, hφ, hz⟩ := exists_stalkCoord M z
  refine ⟨φ, hφ, fun n s => ?_⟩
  obtain ⟨U, hzU⟩ : ∃ U : Y.affineOpens, z ∈ U.1 := by
    obtain ⟨U, hU, hz, -⟩ := exists_isAffineOpen_mem_and_subset
      (X := Y) (x := z) (U := ⊤) trivial
    exact ⟨⟨U, hU⟩, hz⟩
  rw [IdealSheafData.stalk_eq_map_germ _ z U hzU]
  have h1 : (KLOS.Bertini.cut ⊥ (fun _ : Fin n => M) s).ideal U =
      ⨆ i, (Stacks.Chow.zeroSchemeOfSection Y M (s i)).ideal U := by
    simp only [KLOS.Bertini.cut, Scheme.IdealSheafData.ideal_sup, Finset.sup_univ_eq_iSup,
      Scheme.IdealSheafData.ideal_iSup, Scheme.IdealSheafData.ideal_bot, Pi.sup_apply, Pi.bot_apply,
      iSup_apply, bot_sup_eq]
  rw [h1, Ideal.map_iSup]
  have h2 : ∀ i, ((Stacks.Chow.zeroSchemeOfSection Y M (s i)).ideal U).map
      (Y.presheaf.germ U.1 z hzU).hom = Ideal.span {φ (s i)} := by
    intro i
    rw [← IdealSheafData.stalk_eq_map_germ _ z U hzU, hz]
  simp only [h2]
  apply le_antisymm
  · exact iSup_le fun i => Ideal.span_mono (by simp)
  · exact Ideal.span_le.2 (by rintro _ ⟨i, rfl⟩; exact Ideal.mem_iSup_of_mem i (Ideal.subset_span rfl))


include hX hdim hfin hred in
/-- **(Leaf 5a-i-a, the base locus stalk.)**  At a point `β` of the base locus `B` of `τ`, the stalk of
the ideal of `B = V(τ₀,…,τ_m)` is the maximal ideal of `𝒪_{X,β}` and `dim 𝒪_{X,β} = m + 1`.
Proof: `B` is finite and closed, so `β` is a closed point (`X` is Jacobson); `hred` makes
`𝒪_{X,β}/(τ)` (the stalk of the reduced scheme `B` at `β`) a reduced local ring of dimension `0`
(`B` is finite discrete), i.e. a field, so `(τ) = 𝔪_β`.  And `dim 𝒪_{X,β} = dim X = m+1` at a
closed point of the variety `X` (`KLOS.height_add_coheight_eq`, `hdim`). -/
theorem stalk_base_cut_eq_max (β : X)
    (hβ : β ∈ baseLocus (L := tensorPowModule X L₀ (d : ℤ)) (fun i => KLOS.Bertini.sec (τ i))) :
    IdealSheafData.stalk (cut ⊥ (fun _ : Fin (m + 1) => tensorPowModule X L₀ (d : ℤ))
        (fun i => KLOS.Bertini.sec (τ i))) β = IsLocalRing.maximalIdeal (X.presheaf.stalk β) ∧
      ringKrullDim (X.presheaf.stalk β) = ((m + 1 : ℕ) : WithBot ℕ∞) := by
  haveI : LocallyOfFiniteType f := (hX.isProper).toLocallyOfFiniteType
  haveI : JacobsonSpace X := LocallyOfFiniteType.jacobsonSpace f
  haveI : IsIntegral X := hX.isIntegral
  haveI : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  haveI hredI := hred
  set B := baseLocus (L := tensorPowModule X L₀ (d : ℤ)) (fun i => KLOS.Bertini.sec (τ i)) with hB
  have hBc : IsClosed B := isClosed_baseLocus _
  have hclosed : ∀ y ∈ B, IsClosed ({y} : Set X) := fun y hy =>
    isClosed_singleton_of_mem_finite_closed hBc hfin hy
  -- dimension of the stalk
  have hβcl := hclosed β hβ
  have key := Stacks.Chow.topologicalKrullDim_eq_ringKrullDim_stalk_of_isClosed
    (C := Stacks.Chow.fieldChowSituation k) (fun _ _ => rfl) f (𝟙 X) β hβcl
  refine ⟨?_, key.symm.trans hdim⟩
  -- the cut
  set I := cut ⊥ (fun _ : Fin (m + 1) => tensorPowModule X L₀ (d : ℤ))
        (fun i => KLOS.Bertini.sec (τ i)) with hI
  have hsupp : (I.support : Set X) = B := by
    have h1 : (I.support : Set X) = ⋂ i, KLOS.Bertini.zeroLocus (tensorPowModule X L₀ (d : ℤ))
        (KLOS.Bertini.sec (τ i)) := by
      rw [hI]
      unfold KLOS.Bertini.cut
      rw [Scheme.IdealSheafData.support_sup, Scheme.IdealSheafData.support_bot,
        Finset.sup_univ_eq_iSup, Scheme.IdealSheafData.support_iSup]
      ext x
      simp only [top_inf_eq, TopologicalSpace.Closeds.coe_iInf, Set.mem_iInter]
      rfl
    rw [h1]
    ext x
    simp only [Set.mem_iInter]
    refine forall_congr' fun i => ?_
    have : ((Stacks.Divisors.zeroScheme X (tensorPowModule X L₀ (d : ℤ))
        (KLOS.Bertini.sec (τ i))).support : Set X) =
        KLOS.Bertini.zeroLocus (tensorPowModule X L₀ (d : ℤ)) (KLOS.Bertini.sec (τ i)) := by
      unfold KLOS.Bertini.zeroLocus
      rw [Stacks.Chow.zeroSchemeOfSection_eq_zeroScheme]
    exact (Set.ext_iff.mp this x).symm
  have hrange : Set.range I.subschemeι.base = B := by
    rw [Scheme.IdealSheafData.range_subschemeι, hsupp]
  obtain ⟨z', hz'⟩ : β ∈ Set.range I.subschemeι.base := hrange ▸ hβ
  have hdisc : DiscreteTopology ↥(Set.range I.subschemeι.base) := by
    haveI : Finite ↥(Set.range I.subschemeι.base) := (hrange ▸ hfin : (Set.range I.subschemeι.base).Finite).to_subtype
    haveI : T1Space ↥(Set.range I.subschemeι.base) := ⟨fun y => by
      have := (hclosed y.1 (hrange ▸ y.2)).preimage (continuous_subtype_val (p := (· ∈ Set.range I.subschemeι.base)))
      convert this using 1
      ext w; simp [Subtype.ext_iff]⟩
    infer_instance
  have hdimZ : topologicalKrullDim I.subscheme ≤ 0 := by
    rw [Stacks.Divisors.topologicalKrullDim_eq_range_of_isClosedImmersion I.subschemeι]
    exact topologicalKrullDim_zero_of_discreteTopology _
  have hle := Stacks.AlgebraicGeometry.NormalizationQuotient.ringKrullDim_stalk_le_topologicalKrullDim
    I.subscheme z'
  haveI : Ring.KrullDimLE 0 (I.subscheme.presheaf.stalk z') := ⟨(hle.trans hdimZ)⟩
  have hfield : IsField (I.subscheme.presheaf.stalk z') := Ring.KrullDimLE.isField_of_isReduced
  have hz'' : I.subschemeι z' = β := hz'
  subst hz''
  obtain ⟨U, hU, hzU, -⟩ := exists_isAffineOpen_mem_and_subset
    (X := X) (x := I.subschemeι z') (U := ⊤) trivial
  have hker : IdealSheafData.stalk I (I.subschemeι z') =
      RingHom.ker (I.subschemeι.stalkMap z').hom := by
    rw [← stalk_ker_eq_of_affine_target I.subschemeι z' U hU hzU,
      Scheme.IdealSheafData.ker_subschemeι]
  rw [hker]
  have hsurj : Function.Surjective (I.subschemeι.stalkMap z').hom :=
    I.subschemeι.stalkMap_surjective z'
  have e := RingHom.quotientKerEquivOfSurjective hsurj
  have hmax : (RingHom.ker (I.subschemeι.stalkMap z').hom).IsMaximal :=
    Ideal.Quotient.maximal_of_isField _ (e.toMulEquiv.isField hfield)
  exact (IsLocalRing.eq_maximalIdeal hmax)

/-- **(Leaf 5a-i-b, the cut commutes with base change `X_K → X`.)**  The stalk at `x'` of the ideal of
`V(τ₀,…,τ_m) ⊆ X_K` (sections `bcSec τᵢ` of `L_K`) is generated by the image of the stalk of the ideal
of `V(τ) ⊆ X` at `β = bcProj x'`.  Proof: in a frame of `L` around `β`, pulled back to a frame of
`L_K` (`exists_stalkCoord`-style), the coordinates of `bcSec τᵢ` are the pulled-back coordinates
of `τᵢ`. -/
theorem stalk_cut_bc (x' : ↥(Bertini.baseChange f (genK k m))) :
    Ideal.map ((Lefschetz.bcProj f (genK k m)).stalkMap x').hom
        (IdealSheafData.stalk (cut ⊥ (fun _ : Fin (m + 1) => tensorPowModule X L₀ (d : ℤ))
          (fun i => KLOS.Bertini.sec (τ i))) (Lefschetz.bcProj f (genK k m) x')) =
      IdealSheafData.stalk (cut ⊥ (fun _ : Fin (m + 1) =>
          Lefschetz.bcModule f (genK k m) (tensorPowModule X L₀ (d : ℤ)))
        (fun i => Lefschetz.bcSec f (genK k m) (tensorPowModule X L₀ (d : ℤ))
          (τ i : Stacks.Bertini.globalSections k f _))) x' := by
  have hc : cut ⊥ (fun _ : Fin (m + 1) =>
          Lefschetz.bcModule f (genK k m) (tensorPowModule X L₀ (d : ℤ)))
        (fun i => Lefschetz.bcSec f (genK k m) (tensorPowModule X L₀ (d : ℤ))
          (τ i : Stacks.Bertini.globalSections k f _)) =
      (cut ⊥ (fun _ : Fin (m + 1) => tensorPowModule X L₀ (d : ℤ))
          (fun i => KLOS.Bertini.sec (τ i))).comap (Lefschetz.bcProj f (genK k m)) := by
    simp only [cut, Scheme.IdealSheafData.comap_sup, Scheme.IdealSheafData.comap_bot, bot_sup_eq]
    have key : ∀ (S : Finset (Fin (m + 1))),
        (S.sup fun i => Stacks.Chow.zeroSchemeOfSection _
          (Lefschetz.bcModule f (genK k m) (tensorPowModule X L₀ (d : ℤ)))
          (Lefschetz.bcSec f (genK k m) (tensorPowModule X L₀ (d : ℤ))
            (τ i : Stacks.Bertini.globalSections k f _))) =
        ((S.sup fun i => Stacks.Chow.zeroSchemeOfSection X (tensorPowModule X L₀ (d : ℤ))
          (KLOS.Bertini.sec (τ i))).comap (Lefschetz.bcProj f (genK k m))) := by
      intro S
      induction S using Finset.induction_on with
      | empty => simp
      | insert a S ha ih =>
        rw [Finset.sup_insert, Finset.sup_insert, Scheme.IdealSheafData.comap_sup, ih]
        congr 1
        exact Stacks.Chow.SectionZeroScheme.zeroSchemeOfSection_pullback _ _ 1 _
    exact key Finset.univ
  rw [hc, IdealSheafData.stalk_comap]

/-- **(Leaf 5a-i-c, the maximal ideal of a base-changed closed point.)**  Let `K ⊆ L` (via `y`) be
field extensions of `k` (char `0`) and `x` a point of `(X_K)_L` whose image `β ∈ X` is a closed
point.  Then the maximal ideal of `𝒪_{(X_K)_L,x}` is generated by `𝔪_β` and
`dim 𝒪_{(X_K)_L,x} = dim 𝒪_{X,β}`.
Proof: `𝒪_{X,β} → 𝒪_{W,x}` is flat local (`W → X` is a base change of `Spec L → Spec k`), the closed
fibre is a localisation of `κ(β) ⊗_k L`, which is reduced Artinian (`κ(β)/k` finite separable in
char `0`), hence a product of fields; so the closed fibre of the stalk map is a field, giving
`𝔪_β 𝒪_{W,x} = 𝔪_x`, and the dimension formula for flat local maps gives `dim` equality. -/
theorem stalk_max_map_of_closed [CharZero k] [LocallyOfFiniteType f] (L : Type u) [Field L]
    (y : Spec (.of L) ⟶ Spec (.of (genK k m)))
    (x : ↥(pullback (Lefschetz.bcStruct f (genK k m)) y))
    (hβ : IsClosed ({Lefschetz.bcProj f (genK k m) (pullback.fst (Lefschetz.bcStruct f (genK k m)) y x)} :
      Set X)) :
    Ideal.map ((pullback.fst (Lefschetz.bcStruct f (genK k m)) y ≫ Lefschetz.bcProj f (genK k m)).stalkMap x).hom
        (IsLocalRing.maximalIdeal (X.presheaf.stalk
          (Lefschetz.bcProj f (genK k m) (pullback.fst (Lefschetz.bcStruct f (genK k m)) y x)))) =
      IsLocalRing.maximalIdeal ((pullback (Lefschetz.bcStruct f (genK k m)) y).presheaf.stalk x) ∧
    ringKrullDim ((pullback (Lefschetz.bcStruct f (genK k m)) y).presheaf.stalk x) =
      ringKrullDim (X.presheaf.stalk
          (Lefschetz.bcProj f (genK k m) (pullback.fst (Lefschetz.bcStruct f (genK k m)) y x))) := by
  letI : Algebra k L := ((Spec.preimage y).hom.comp (algebraMap k (genK k m))).toAlgebra
  have hh : Spec.map (CommRingCat.ofHom (algebraMap k L)) =
      y ≫ Spec.map (CommRingCat.ofHom (algebraMap k (genK k m))) := by
    have : algebraMap k L = (Spec.preimage y).hom.comp (algebraMap k (genK k m)) := rfl
    rw [this]
    conv_lhs => rw [show CommRingCat.ofHom ((Spec.preimage y).hom.comp (algebraMap k (genK k m))) =
      CommRingCat.ofHom (algebraMap k (genK k m)) ≫ Spec.preimage y from rfl]
    rw [Spec.map_comp, Spec.map_preimage]
  have hW : IsPullback (pullback.snd (Lefschetz.bcStruct f (genK k m)) y)
      (pullback.fst (Lefschetz.bcStruct f (genK k m)) y ≫ Lefschetz.bcProj f (genK k m))
      (Spec.map (CommRingCat.ofHom (algebraMap k L))) f := by
    rw [hh]
    exact (IsPullback.paste_horiz
      (IsPullback.of_hasPullback (Lefschetz.bcStruct f (genK k m)) y)
      (IsPullback.of_hasPullback f (Spec.map (CommRingCat.ofHom (algebraMap k (genK k m)))))).flip
  exact KLOS.Ji.BC.stalk_max_map_of_isPullback f _ _ hW x hβ


include hX hm hdim hL₀ hd hfin hred hG hq

/-- **(Leaf 1a, the ratios.)**  There are `tᵢ ∈ K = k(ℙᵐ)` (namely `tᵢ = xᵢ/x₀`) such that the
sections `sᵢ = τᵢ − tᵢ τ₀` of `L_K` on `X_K` pull back to zero on the generic fibre `F`.
Proof sketch: on `X'` the sections `p^*τᵢ ⊗ q^*x₀ − p^*τ₀ ⊗ q^*xᵢ` of `p^*L ⊗ q^*O(1)` vanish on the
dense open `p⁻¹(U)` by `hG.compat`, hence everywhere (`X'` integral, line bundle); restrict to `F`,
where `q^*x₀` is a unit since `F` maps to the generic point of `ℙᵐ`. -/
theorem exists_ratio_pullback_eq_zero :
    ∃ t : Fin m → genK k m, ∀ i, AlgebraicGeometry.pullbackGlobalSections
      (genFibreToBC p q hG.over_k)
      (Lefschetz.bcModule f (genK k m) (tensorPowModule X L₀ (d : ℤ))) (ratioSec τ t i) = 0 := by
  haveI : IsIntegral X := hX.isIntegral
  haveI : IsLocallyNoetherian X := hX.isLocallyNoetherian
  haveI := hG.isIntegral
  haveI := hG.isProper_p
  haveI : LocallyOfFiniteType f := (hX.isProper).toLocallyOfFiniteType
  haveI : IsLocallyNoetherian X' := LocallyOfFiniteType.isLocallyNoetherian (p ≫ f)
  have h3 : 3 ≤ topologicalKrullDim X := by
    rw [hdim]; exact_mod_cast (by omega : 3 ≤ m + 1)
  have hU : Nonempty (baseFreeOpen (fun i => KLOS.Bertini.sec (τ i))) := by
    obtain ⟨u, hu⟩ := KLOS.Ji.baseFreeOpen_nonempty_of_finite'
      (fun i => KLOS.Bertini.sec (τ i)) hX h3 hfin
    exact ⟨⟨u, hu⟩⟩
  set ξ : X' := genericPoint X'
  have hξ : IsGenericPoint ξ (Set.univ : Set X') := genericPoint_spec X'
  have hqξ : q ξ = genericPoint _ := by
    have := hξ.image q.continuous
    have hc : closure (q '' Set.univ) = Set.univ := by
      have : DenseRange q := hq.denseRange
      simpa [DenseRange, Set.image_univ] using this.closure_eq
    rw [hc] at this
    exact this.eq (genericPoint_spec _)
  -- the chart `W = q⁻¹ D₊(x₀)` contains `ξ`
  set W : X'.Opens := KLOS.Ji.gInt q ⁻¹ᵁ KLOS.Ji.chartOpen m 0 with hW
  have hξW : ξ ∈ W := by
    obtain ⟨⟨z, hz⟩⟩ := nonempty_preimage_chartOpen k m 0
    obtain ⟨y, hy⟩ := (hq.denseRange).exists_mem_open
      (projectiveSpaceOver.toIntegralAtUniverse m (Spec (.of k)) ⁻¹ᵁ KLOS.Ji.chartOpen m 0).isOpen
      ⟨z, hz⟩
    exact ((hξ.mem_open_set_iff W.isOpen).mpr ⟨y, trivial, hy⟩)
  set gen := genericPoint (projectiveSpaceOver m (Spec (.of k))) with hgen
  set ι := q.fiberι gen with hι
  set sF := q.fiberToSpecResidueField gen with hsF
  set E : Spec (.of (genK k m)) ⟶ projectiveSpaceAtUniverse.{u} m :=
    (projectiveSpaceOver m (Spec (.of k))).fromSpecResidueField gen ≫
      projectiveSpaceOver.toIntegralAtUniverse m (Spec (.of k)) with hE
  have hgenC : projectiveSpaceOver.toIntegralAtUniverse m (Spec (.of k)) gen ∈
      KLOS.Ji.chartOpen m 0 := by
    have h := hξW
    change KLOS.Ji.gInt q ξ ∈ (KLOS.Ji.chartOpen m 0 : (projectiveSpaceAtUniverse.{u} m).Opens) at h
    rwa [KLOS.Ji.gInt, Scheme.Hom.comp_apply, hqξ] at h
  have hιq : ∀ y : q.fiber gen, q (ι y) = gen := fun y => by
    have : ι y ∈ Set.range ι := ⟨y, rfl⟩
    rw [Scheme.Hom.range_fiberι] at this
    exact this
  have hV : (⊤ : (q.fiber gen).Opens) ≤ ι ⁻¹ᵁ W := fun y _ => by
    show KLOS.Ji.gInt q (ι y) ∈ (KLOS.Ji.chartOpen m 0 : (projectiveSpaceAtUniverse.{u} m).Opens)
    rwa [KLOS.Ji.gInt, Scheme.Hom.comp_apply, hιq]
  have hEV : (⊤ : (Spec (.of (genK k m))).Opens) ≤ E ⁻¹ᵁ KLOS.Ji.chartOpen m 0 := fun y _ => by
    show E y ∈ (KLOS.Ji.chartOpen m 0 : (projectiveSpaceAtUniverse.{u} m).Opens)
    rw [hE, Scheme.Hom.comp_apply, Scheme.fromSpecResidueField_apply]
    exact hgenC
  let r : Fin m → Γ(X', W) := fun i =>
    (KLOS.Ji.gInt q).appLE (KLOS.Ji.chartOpen m 0) W le_rfl (KLOS.Ji.ratioFn m 0 i.succ)
  let x : Fin m → Γ(Spec (.of (genK k m)), ⊤) := fun i =>
    E.appLE (KLOS.Ji.chartOpen m 0) ⊤ hEV (KLOS.Ji.ratioFn m 0 i.succ)
  refine ⟨fun i => (Scheme.ΓSpecIso (.of (genK k m))).hom (x i), fun i => ?_⟩
  set g := genFibreToBC p q hG.over_k with hg
  have hgb : g ≫ Lefschetz.bcProj f (genK k m) = ι ≫ p := pullback.lift_fst _ _ _
  have hgs : g ≫ Lefschetz.bcStruct f (genK k m) = sF := pullback.lift_snd _ _ _
  have hc : g.appTop (Stacks.Bertini.baseRingHom (genK k m) (Lefschetz.bcStruct f (genK k m))
      ((Scheme.ΓSpecIso (.of (genK k m))).hom (x i))) = ι.appLE W ⊤ hV (r i) := by
    have e : ι ≫ KLOS.Ji.gInt q = sF ≫ E := by
      rw [hE, KLOS.Ji.gInt, ← Category.assoc, ← Category.assoc,
        Scheme.Hom.fiber_fac, Category.assoc]
    have h1 := ConcreteCategory.congr_hom
      (Scheme.Hom.appLE_comp_appLE ι (KLOS.Ji.gInt q) (KLOS.Ji.chartOpen m 0) W ⊤ le_rfl hV)
      (KLOS.Ji.ratioFn m 0 i.succ)
    rw [ConcreteCategory.comp_apply] at h1
    have h2 := KLOS.Ji.appLE_congr_hom e (KLOS.Ji.chartOpen m 0) ⊤
      (fun y _ => hV (Set.mem_univ y)) (fun y _ => by
        show (sF ≫ E) y ∈ (KLOS.Ji.chartOpen m 0 : (projectiveSpaceAtUniverse.{u} m).Opens)
        exact hEV (Set.mem_univ _))
    have h3 := ConcreteCategory.congr_hom
      (Scheme.Hom.appLE_comp_appLE sF E (KLOS.Ji.chartOpen m 0) ⊤ ⊤ hEV le_rfl)
      (KLOS.Ji.ratioFn m 0 i.succ)
    rw [ConcreteCategory.comp_apply] at h3
    have h4 : sF.appLE ⊤ ⊤ (le_top : (⊤ : (q.fiber gen).Opens) ≤ sF ⁻¹ᵁ ⊤) = sF.appTop :=
      Scheme.Hom.appLE_eq_app sF (U := ⊤)
    show _ = ι.appLE W ⊤ hV ((KLOS.Ji.gInt q).appLE (KLOS.Ji.chartOpen m 0) W le_rfl
      (KLOS.Ji.ratioFn m 0 i.succ))
    rw [h1]
    rw [h2, ← h3, h4]
    change (((Scheme.ΓSpecIso (.of (genK k m))).inv ≫ (Lefschetz.bcStruct f (genK k m)).appTop) ≫
      g.appTop).hom ((Scheme.ΓSpecIso (.of (genK k m))).hom (x i)) = _
    rw [Category.assoc, ← Scheme.Hom.comp_appTop, hgs, CommRingCat.comp_apply]
    exact congrArg (fun z => sF.appTop z) ((Scheme.ΓSpecIso (.of (genK k m))).hom_inv_id_apply (x i))
  have l1 := pullbackGlobalSections_eq_smul_of_res_eq ι ((Scheme.Modules.pullback p).obj
    (tensorPowModule X L₀ (d : ℤ))) W hV (r i)
    (pullbackGlobalSections p (tensorPowModule X L₀ (d : ℤ)) (KLOS.Bertini.sec (τ i.succ)))
    (pullbackGlobalSections p (tensorPowModule X L₀ (d : ℤ)) (KLOS.Bertini.sec (τ 0)))
    (KLOS.Ji.graph_relation hG ‹_› i.succ 0 hξW)
  rw [← hc] at l1
  have l2 := pullbackGlobalSections_comp_eq_smul ι p (tensorPowModule X L₀ (d : ℤ))
    (KLOS.Bertini.sec (τ i.succ)) (KLOS.Bertini.sec (τ 0)) _ l1
  rw [← hgb] at l2
  exact pullbackGlobalSections_sub_smul_eq_zero g (Lefschetz.bcProj f (genK k m))
    (tensorPowModule X L₀ (d : ℤ)) _ _ _ l2


end Model

end KLOS.Ji.GC

end
