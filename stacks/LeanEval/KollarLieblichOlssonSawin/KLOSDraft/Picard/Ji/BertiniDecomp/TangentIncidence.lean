module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.Tuple.Family.Dict
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.Ji.BertiniDecomp.Tangent
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.Ji.BertiniDecomp.TanSep
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.Ji.BertiniDecomp.TanSections
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Numerical.Defs
public import StacksFrontier.AlgebraicGeometry.Morphisms.Smooth.NonSmoothLocus
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.MordellWeil.GenCurveCut
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.Ji.BertiniDecomp.SRegLocal
public import StacksFrontier.AlgebraicGeometry.Chow.ChernCap42.DivisorOfSectionCycle
public import StacksFrontier.RingTheory.RegularLocalRing.KrullDimSurjection
public import StacksFrontier.AlgebraicGeometry.MoreMorphisms.ReducedFibreSmoothLocus
public import StacksFrontier.AlgebraicGeometry.GoodNeighbourhood.FibrewiseSmoothness
public import StacksFrontier.AlgebraicGeometry.GoodNeighbourhood.FlatTower

set_option maxSynthPendingDepth 3

/-!
# The tangent incidence `{(x, w) : w ∈ 𝔪ₓ² L}` as a closed subset of `X × V`

On the universal total space `T = 𝔸(V; X)` the universal section cuts out the closed subscheme
`𝒵 = V(σ) ⊆ T` (`KLOS.Bertini.Tuple.Family.UnivScheme`, `c = 1`).  We put
`tanIncidence = (zero section) ∪ (image in `T` of the non-smooth locus of `𝒵 → 𝔸(V; Spec k)`)`.
It is closed (non-smooth locus closed, zero section closed), and over a closed regular point `x`
and a rational member `w` it is `w ∈ 𝔪ₓ² L`: for `w ≠ 0` the member `Z(w)` is smooth at `x`
iff `w ∉ 𝔪ₓ²` (`x` regular, `k` algebraically closed), and `𝒵 → Param` is smooth at the point of
`x` iff its fibre `Z(w) → Spec k` is (`𝒵` is flat over the parameter space where the fibre
is a Cartier divisor).
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order KLOS.Bertini KLOS.Lsim.Avoid
  KLOS.Bertini.Tuple.Family CategoryTheory.Limits Stacks.Ample Stacks.Chow

universe u

namespace KLOS.Ji.TanInc

theorem exists_preimage_of_isPullback {A B C D : Scheme.{u}} {a : A ⟶ B} {b : A ⟶ C} {c : B ⟶ D}
    {d : C ⟶ D} (h : IsPullback a b c d) (x : B) (y : C) (hxy : c x = d y) :
    ∃ z, a z = x ∧ b z = y := by
  obtain ⟨z', h1, h2⟩ := Scheme.Pullback.exists_preimage_pullback x y hxy
  refine ⟨h.isoPullback.inv z', ?_, ?_⟩
  · rw [← Scheme.Hom.comp_apply, h.isoPullback_inv_fst]; exact h1
  · rw [← Scheme.Hom.comp_apply, h.isoPullback_inv_snd]; exact h2

/-- A `k`-rational point `tp` of a `k`-scheme `S` factors through the residue field of its image
through an isomorphism `Spec k ≅ Spec κ`. -/
theorem exists_iso_fromSpecResidueField {k : Type u} [Field k] {S : Scheme.{u}}
    (struct : S ⟶ Spec (.of k)) (tp : Spec (.of k) ⟶ S) (h : tp ≫ struct = 𝟙 _)
    (pt0 : Spec (.of k)) :
    ∃ e : Spec (.of k) ⟶ Spec (S.residueField (tp pt0)), IsIso e ∧
      e ≫ S.fromSpecResidueField (tp pt0) = tp := by
  obtain rfl : pt0 = IsLocalRing.closedPoint k := Subsingleton.elim _ _
  set ε := Scheme.descResidueField (Scheme.stalkClosedPointTo tp) with hε
  have he : Spec.map ε ≫ S.fromSpecResidueField (tp (IsLocalRing.closedPoint k)) = tp :=
    Scheme.descResidueField_stalkClosedPointTo_fromSpecResidueField k S tp
  refine ⟨Spec.map ε, ?_, he⟩
  have hinj : Function.Injective ε.hom := (ε.hom).injective
  set a := Spec.preimage (S.fromSpecResidueField (tp (IsLocalRing.closedPoint k)) ≫ struct) with ha
  have h1 : Spec.map ε ≫ Spec.map a = 𝟙 _ := by
    rw [ha, Spec.map_preimage, ← Category.assoc, he, h]
  have h2 : a ≫ ε = 𝟙 _ := by
    rw [← Spec.map_comp, ← Spec.map_id] at h1
    exact Spec.map_injective h1
  have hsurj : Function.Surjective ε.hom := fun y =>
    ⟨a.hom y, by simpa using congrArg (fun g => g.hom y) h2⟩
  haveI : IsIso ε := (ConcreteCategory.isIso_iff_bijective ε).2 ⟨hinj, hsurj⟩
  infer_instance

/-- The fibre of `π` over a `k`-rational point `tp` is the pullback of `π` along `tp`. -/
theorem exists_iso_fiber {k : Type u} [Field k] {X P S : Scheme.{u}} (f : X ⟶ Spec (.of k))
    (struct : S ⟶ Spec (.of k)) (π : P ⟶ S) (σ : X ⟶ P) (tp : Spec (.of k) ⟶ S)
    (hsq : IsPullback σ f π tp) (h : tp ≫ struct = 𝟙 _) (pt0 : Spec (.of k)) (s : S)
    (hs : tp pt0 = s) :
    ∃ e' : X ≅ π.fiber s, e'.hom ≫ π.fiberι s = σ := by
  subst hs
  obtain ⟨e, he, hfac⟩ := exists_iso_fromSpecResidueField struct tp h pt0
  have hsq' : IsPullback σ (f ≫ e) π (S.fromSpecResidueField (tp pt0)) :=
    hsq.of_iso (Iso.refl _) (Iso.refl _) (asIso e) (Iso.refl _)
      (by rw [Iso.refl_hom, Iso.refl_hom, Category.comp_id, Category.id_comp])
      (by rw [Iso.refl_hom, asIso_hom, Category.id_comp])
      (by rw [Iso.refl_hom, Iso.refl_hom, Category.comp_id, Category.id_comp])
      (by rw [Iso.refl_hom, asIso_hom, Category.comp_id, hfac])
  have hF : IsPullback (π.fiberι (tp pt0)) (π.fiberToSpecResidueField (tp pt0)) π
      (S.fromSpecResidueField (tp pt0)) := IsPullback.of_hasPullback _ _
  exact ⟨hsq'.isoIsPullback _ _ hF, hsq'.isoIsPullback_hom_fst _ _ hF⟩

variable {k : Type u} [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k))
  (L : X.Modules) [IsInvertibleModule X L] (V : KLOS.Bertini.LinSys f L) [FiniteDimensional k V]

/-- The total space `𝔸(V; X)` for one linear system. -/
abbrev TS : Scheme.{u} := TotalSpace f (Lc L 1) (Vc f L V 1)

/-- The zero section `{w = 0}` of `𝔸(V; X) → X`: the preimage of the origin of `𝔸(V; Spec k)`. -/
def zeroSec : Set (TS f L V) :=
  totalToParam f (Lc L 1) (Vc f L V 1) ⁻¹'
    Set.range (tuplePoint f (Lc L 1) (Vc f L V 1) (fun _ => (0 : V)))

instance [IsProper f] : LocallyOfFinitePresentation (univMap f L V 1) :=
  (finitePresentation_univMap f L V 1).1

/-- The image in `𝔸(V; X)` of the non-smooth locus of the universal zero scheme over the
parameter space. -/
def nonSmooth [IsProper f] : Set (TS f L V) :=
  (UnivIdeal f L V 1).subschemeι ''
    ((univMap f L V 1).smoothLocus : Set (UnivScheme f L V 1))ᶜ

/-- The tangent incidence. -/
def tanIncidence [IsProper f] : Set (TS f L V) := zeroSec f L V ∪ nonSmooth f L V

theorem isClosed_zeroSec : IsClosed (zeroSec f L V) := by
  have : IsClosedImmersion (tuplePoint f (Lc L 1) (Vc f L V 1) (fun _ => (0 : V))) :=
    isClosedImmersion_of_comp_eq_id (𝔸(Idx f (Lc L 1) (Vc f L V 1); Spec (.of k)) ↘ Spec (.of k))
      _ (tuplePoint_over f (Lc L 1) (Vc f L V 1) _)
  exact (Scheme.Hom.isClosedEmbedding _).isClosed_range.preimage
    (totalToParam f (Lc L 1) (Vc f L V 1)).continuous

theorem isClosed_nonSmooth [IsProper f] : IsClosed (nonSmooth f L V) := by
  exact (Scheme.Hom.isClosedEmbedding _).isClosedMap _
    (univMap f L V 1).isClosed_compl_smoothLocus

theorem isClosed_tanIncidence [IsProper f] : IsClosed (tanIncidence f L V) :=
  (isClosed_zeroSec f L V).union (isClosed_nonSmooth f L V)

instance lfp_subschemeι_comp [LocallyOfFiniteType f] (J : X.IdealSheafData) :
    LocallyOfFinitePresentation (J.subschemeι ≫ f) := by
  haveI : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  haveI : LocallyOfFinitePresentation f :=
    (LocallyOfFinitePresentation.iff_locallyOfFiniteType (f := f)).2 inferInstance
  infer_instance

theorem isLocallyConstructible_tanIncidence [IsProper f] :
    Topology.IsLocallyConstructible (tanIncidence f L V) := by
  haveI : LocallyOfFiniteType f := inferInstance
  haveI : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  haveI : IsLocallyNoetherian (TS f L V) :=
    LocallyOfFiniteType.isLocallyNoetherian (𝔸(Idx f (Lc L 1) (Vc f L V 1); X) ↘ X)
  haveI : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace f
  haveI : CompactSpace (TS f L V) :=
    QuasiCompact.compactSpace_of_compactSpace (𝔸(Idx f (Lc L 1) (Vc f L V 1); X) ↘ X)
  haveI : AlgebraicGeometry.IsNoetherian (TS f L V) := {}
  haveI := AlgebraicGeometry.IsNoetherian.noetherianSpace (X := TS f L V)
  refine Topology.IsConstructible.isLocallyConstructible ?_
  rw [← Topology.isConstructible_compl]
  exact (TopologicalSpace.NoetherianSpace.isCompact _).isConstructible
    (isClosed_tanIncidence f L V).isOpen_compl

/-- `Z(w)` is smooth over `k` at `x` (`w` a member of `V`): every point of the zero scheme of `w`
over `x` is a smooth point of `Z(w) → Spec k`. -/
def ZeroSmoothAt [LocallyOfFiniteType f] (w : V) (x : X) : Prop :=
  ∀ q : (KLOS.Bertini.Tuple.tupleIdeal L (fun _ : Fin 1 => sec w)).subscheme,
    (KLOS.Bertini.Tuple.tupleIdeal L (fun _ : Fin 1 => sec w)).subschemeι q = x →
      q ∈ ((KLOS.Bertini.Tuple.tupleIdeal L (fun _ : Fin 1 => sec w)).subschemeι ≫ f).smoothLocus

theorem totalToParam_tupleSection (w : V) (x : X) :
    totalToParam f (Lc L 1) (Vc f L V 1) (tupleSection f (Lc L 1) (Vc f L V 1) (fun _ => w) x) =
      tuplePoint f (Lc L 1) (Vc f L V 1) (fun _ => w) (f x) := by
  have h := congrArg (fun g : X ⟶ ParamSpace f (Lc L 1) (Vc f L V 1) => g x)
    (tupleSection_comm f (Lc L 1) (Vc f L V 1) (fun _ => w))
  simpa only [Scheme.Hom.comp_apply] using h

/-- **Rational points of `𝔸(V; Spec k)` determine the vector**: the point `tuplePoint w` is the
origin only for `w = 0`. -/
theorem tuplePoint_eq_zero_iff (p0 : Spec (.of k)) (w : V) :
    tuplePoint f (Lc L 1) (Vc f L V 1) (fun _ => w) p0 =
      tuplePoint f (Lc L 1) (Vc f L V 1) (fun _ => (0 : V)) p0 ↔ w = 0 := by
  have key : ∀ (a b : Idx f (Lc L 1) (Vc f L V 1) → k), ratPoint a p0 = ratPoint b p0 → a = b := by
    intro a b h
    rw [ratPoint_eq_specMap_eval, ratPoint_eq_specMap_eval] at h
    have h' := congrArg (AffineSpace.SpecIso (Idx f (Lc L 1) (Vc f L V 1)) (.of k)).hom.base h
    simp only [← Scheme.Hom.comp_apply, Iso.inv_hom_id_assoc] at h'
    have h'' : (Spec.map (CommRingCat.ofHom (MvPolynomial.eval a))) p0 =
        (Spec.map (CommRingCat.ofHom (MvPolynomial.eval b))) p0 := by
      simpa [← Scheme.Hom.comp_apply] using h'
    have hp0 := @Ideal.eq_bot_of_prime k _ (PrimeSpectrum.asIdeal (R := k) p0)
      (PrimeSpectrum.isPrime (R := k) p0)
    funext j
    have hm : (MvPolynomial.X j - MvPolynomial.C (a j) : MvPolynomial _ k) ∈
        PrimeSpectrum.asIdeal ((Spec.map (CommRingCat.ofHom (MvPolynomial.eval a))) p0) := by
      show MvPolynomial.eval a _ ∈ PrimeSpectrum.asIdeal (R := k) p0
      rw [hp0]; simp
    rw [h''] at hm
    have hm' : MvPolynomial.eval b (MvPolynomial.X j - MvPolynomial.C (a j)) ∈
        PrimeSpectrum.asIdeal (R := k) p0 := hm
    rw [hp0] at hm'
    simp [sub_eq_zero] at hm'
    exact hm'.symm
  have hr : ∀ v : V, tuplePoint f (Lc L 1) (Vc f L V 1) (fun _ => v) p0 =
      ratPoint (fun j : Idx f (Lc L 1) (Vc f L V 1) => coords (k := k) v j.2.down) p0 :=
    fun _ => rfl
  rw [hr, hr]
  constructor
  · intro h
    have h2 := key _ _ h
    apply (Module.finBasis k V).repr.injective
    ext i
    have := congrFun h2 ⟨0, ⟨i⟩⟩
    simpa [coords] using this
  · rintro rfl
    rfl

theorem tupleSection_mem_zeroSec_iff (w : V) (x : X) :
    tupleSection f (Lc L 1) (Vc f L V 1) (fun _ => w) x ∈ zeroSec f L V ↔ w = 0 := by
  rw [zeroSec, Set.mem_preimage, totalToParam_tupleSection]
  constructor
  · rintro ⟨q, hq⟩
    rw [Subsingleton.elim q (f x)] at hq
    exact (tuplePoint_eq_zero_iff f L V (f x) w).1 hq.symm
  · rintro rfl
    exact ⟨f x, rfl⟩

/-- Smoothness of a base change at a point lying over a flat open piece: if `j : Q ⟶ Z` is an open
immersion with `j ≫ h` flat, then for the cartesian square `(i, g, h, t)` and `z ∈ Q` over `i q`,
the base change `g` is smooth at `q` iff `h` is smooth at `i q`. -/
theorem mem_smoothLocus_iff_of_flat_open {X' Z T S Q : Scheme.{u}} {i : X' ⟶ Z} {g : X' ⟶ T}
    {h : Z ⟶ S} {t : T ⟶ S} (sq : IsPullback i g h t) (j : Q ⟶ Z) [IsOpenImmersion j]
    [Flat (j ≫ h)] [LocallyOfFinitePresentation h] [LocallyOfFinitePresentation g]
    (q : X') (z : Q) (hz : j z = i q) : q ∈ g.smoothLocus ↔ i q ∈ h.smoothLocus := by
  have h1 := IsPullback.of_hasPullback i j
  have sq' : IsPullback (pullback.snd i j) (pullback.fst i j ≫ g) (j ≫ h) t :=
    (h1.paste_horiz sq.flip).flip
  obtain ⟨z1, hz1, hz1'⟩ := Scheme.Pullback.exists_preimage_pullback q z hz.symm
  have e1 := Scheme.Hom.smoothLocus_eq_preimage_of_isPullback sq' (Or.inl inferInstance)
  have e2 := Scheme.Hom.preimage_smoothLocus_eq (pullback.fst i j) g
  have e3 := Scheme.Hom.preimage_smoothLocus_eq j h
  have a1 : z1 ∈ (pullback.fst i j ≫ g).smoothLocus ↔ q ∈ g.smoothLocus := by
    rw [← e2]; show pullback.fst i j z1 ∈ g.smoothLocus ↔ _; rw [hz1]
  have a2 : z ∈ (j ≫ h).smoothLocus ↔ i q ∈ h.smoothLocus := by
    rw [← e3]; show j z ∈ h.smoothLocus ↔ _; rw [hz]
  have a3 : z1 ∈ (pullback.fst i j ≫ g).smoothLocus ↔ z ∈ (j ≫ h).smoothLocus := by
    rw [e1]; show pullback.snd i j z1 ∈ (j ≫ h).smoothLocus ↔ _; rw [hz1']
  exact a1.symm.trans (a3.trans a2)

/-- The fibre square of the universal family over the point of a rational member, with the
compatibility of the inclusion into the universal zero scheme with the sections. -/
theorem exists_incl [IsProper f] (w : V) :
    ∃ i : (KLOS.Bertini.Tuple.tupleIdeal L (fun _ : Fin 1 => sec w)).subscheme ⟶
        UnivScheme f L V 1,
      IsPullback i ((KLOS.Bertini.Tuple.tupleIdeal L (fun _ : Fin 1 => sec w)).subschemeι ≫ f)
        (univMap f L V 1) (tuplePoint f (Lc L 1) (Vc f L V 1) (fun _ => w)) ∧
      i ≫ (UnivIdeal f L V 1).subschemeι =
        (KLOS.Bertini.Tuple.tupleIdeal L (fun _ : Fin 1 => sec w)).subschemeι ≫
          tupleSection f (Lc L 1) (Vc f L V 1) (fun _ => w) := by
  have key : ∀ J : X.IdealSheafData,
      (UnivIdeal f L V 1).comap (tupleSection f (Lc L 1) (Vc f L V 1) (fun _ => w)) = J →
      ∃ i : J.subscheme ⟶ UnivScheme f L V 1,
        IsPullback i (J.subschemeι ≫ f) (univMap f L V 1)
          (tuplePoint f (Lc L 1) (Vc f L V 1) (fun _ => w)) ∧
        i ≫ (UnivIdeal f L V 1).subschemeι =
          J.subschemeι ≫ tupleSection f (Lc L 1) (Vc f L V 1) (fun _ => w) := by
    intro J hJ
    subst hJ
    exact ⟨_, (isPullback_comap _ _).paste_vert
      (isPullback_tupleSection f (Lc L 1) (Vc f L V 1) _), (isPullback_comap _ _).w⟩
  exact key _ (comap_tupleSection_univIdeal f L V 1 (fun _ => w))

theorem tupleIdeal_fin_one (w : V) :
    KLOS.Bertini.Tuple.tupleIdeal L (fun _ : Fin 1 => sec w) = zeroSchemeOfSection X L (sec w) := by
  simp [KLOS.Bertini.Tuple.tupleIdeal]

theorem tupleSection_mem_range_iff (w : V) (x : X) :
    tupleSection f (Lc L 1) (Vc f L V 1) (fun _ => w) x ∈
        Set.range (UnivIdeal f L V 1).subschemeι ↔ x ∈ locus w := by
  rw [Scheme.IdealSheafData.range_subschemeι]
  have h := comap_tupleSection_univIdeal f L V 1 (fun _ => w)
  have h2 : (UnivIdeal f L V 1).comap (tupleSection f (Lc L 1) (Vc f L V 1) (fun _ => w)) =
      zeroSchemeOfSection X L (sec w) := by
    rw [h]; exact tupleIdeal_fin_one f L V w
  have h3 := congrArg (fun J : X.IdealSheafData => x ∈ J.support) h2
  simp only [Scheme.IdealSheafData.support_comap, Set.mem_preimage, eq_iff_iff] at h3
  exact h3

/-- The invertible module on `𝔸(V; X)` of which the universal tuple ideal (`c = 1`) is the zero
scheme of a section: the pullback of `pr_X^* L` along `ρ₀`. -/
def univModule : (TS f L V).Modules :=
  (Scheme.Modules.pullback (rho f (Lc L 1) (Vc f L V 1) 0)).obj
    ((Scheme.Modules.pullback (familyOf f V).parameterProjection).obj L)

instance : SheafOfModules.IsInvertible (TS f L V).sheaf.obj (TS f L V).ringCatSheaf.property
    (univModule f L V) := by
  have h1 : SheafOfModules.IsInvertible (familyOf f V).parameterSpace.sheaf.obj
      (familyOf f V).parameterSpace.ringCatSheaf.property
      ((Scheme.Modules.pullback (familyOf f V).parameterProjection).obj L) :=
    Stacks.AlgebraicGeometry.AmpleLimit.algebraicGeometryIsInvertible_pullback
      (h := inferInstance) _ L
  exact Stacks.AlgebraicGeometry.AmpleLimit.algebraicGeometryIsInvertible_pullback
    (h := h1) _ _

/-- The universal section of `univModule`. -/
def univSection : Γ(univModule f L V, ⊤) :=
  pullbackGlobalSections (rho f (Lc L 1) (Vc f L V 1) 0) _ (familyOf f V).universalSection

theorem univIdeal_eq : UnivIdeal f L V 1 =
    Stacks.Divisors.zeroScheme (TS f L V) (univModule f L V) (univSection f L V) := by
  unfold UnivIdeal
  rw [Finset.univ_unique, Finset.sup_singleton]
  exact (Stacks.Divisors.zeroScheme_pullback _ _ _).symm

theorem pullbackGlobalSections_univSection_ne_zero [IsIntegral X] (w : V) (hw : w ≠ 0) :
    pullbackGlobalSections (tupleSection f (Lc L 1) (Vc f L V 1) (fun _ => w)) _
      (univSection f L V) ≠ 0 := by
  intro h0
  have h1 := Stacks.Divisors.zeroScheme_pullback
    (tupleSection f (Lc L 1) (Vc f L V 1) (fun _ => w)) (univModule f L V) (univSection f L V)
  rw [h0, Stacks.Divisors.zeroScheme_zero_eq_bot, ← univIdeal_eq,
    comap_tupleSection_univIdeal f L V 1 (fun _ => w)] at h1
  have h2 : zeroSchemeOfSection X L (sec w) = ⊥ := by
    rw [← tupleIdeal_fin_one f L V w]; exact h1.symm
  have hs : sec w ≠ 0 := fun h => hw (Subtype.ext h)
  refine Stacks.ChernCap42.genericPoint_notMem_range_subschemeι_zeroScheme L (sec w) hs ?_
  show genericPoint X ∈ Set.range (zeroSchemeOfSection X L (sec w)).subschemeι
  rw [h2, Scheme.IdealSheafData.range_subschemeι]
  simp

/-- Near `(x, w)` the universal zero scheme is flat over the parameter space (`w ≠ 0`, `X`
integral): the fibre of the universal section is `w`, a regular section of `L`. -/
theorem exists_flat_nbhd [IsProper f] [IsIntegral X] (w : V) (hw : w ≠ 0) (x : X)
    (hx : x ∈ locus w) :
    ∃ W : (TS f L V).Opens, tupleSection f (Lc L 1) (Vc f L V 1) (fun _ => w) x ∈ W ∧
      Flat (((UnivIdeal f L V 1).comap W.ι).subschemeι ≫ W.ι ≫
        totalToParam f (Lc L 1) (Vc f L V 1)) := by
  set σ := tupleSection f (Lc L 1) (Vc f L V 1) (fun _ => w) with hσ
  set π := totalToParam f (Lc L 1) (Vc f L V 1) with hπ
  haveI : Flat π := MorphismProperty.IsStableUnderBaseChange.of_isPullback (P := @Flat)
    (AffineSpace.isPullback_map (n := Idx f (Lc L 1) (Vc f L V 1)) f).flip inferInstance
  have hp : σ x ∈ (Stacks.Divisors.zeroScheme (TS f L V) (univModule f L V)
      (univSection f L V)).support := by
    have := (tupleSection_mem_range_iff f L V w x).2 hx
    rw [Scheme.IdealSheafData.range_subschemeι] at this
    rw [← univIdeal_eq]; exact this
  obtain ⟨e', he'⟩ := exists_iso_fiber f (𝔸(Idx f (Lc L 1) (Vc f L V 1); Spec (.of k)) ↘ Spec (.of k))
    π σ (tuplePoint f (Lc L 1) (Vc f L V 1) (fun _ => w))
    (isPullback_tupleSection f (Lc L 1) (Vc f L V 1) _)
    (tuplePoint_over f (Lc L 1) (Vc f L V 1) _) (f x) (π (σ x))
    (totalToParam_tupleSection f L V w x).symm
  have hfi : π.fiberι (π (σ x)) = e'.inv ≫ σ := (Iso.eq_inv_comp e').2 he'
  set U : (π.fiber (π (σ x))).Opens := ⊤ with hU
  have hzU : π.asFiber (σ x) ∈ U := trivial
  haveI : Nonempty U.toScheme := ⟨⟨π.asFiber (σ x), hzU⟩⟩
  haveI : Nonempty (π.fiber (π (σ x))) := ⟨π.asFiber (σ x)⟩
  haveI : IsIntegral (π.fiber (π (σ x))) := isIntegral_of_isOpenImmersion e'.inv
  haveI : IsIntegral U.toScheme := isIntegral_of_isOpenImmersion U.ι
  have hg : pullbackGlobalSections (U.ι ≫ π.fiberι (π (σ x))) (univModule f L V)
      (univSection f L V) ≠ 0 := by
    rw [hfi, ← Category.assoc]
    exact GoodNeighbourhood.pullbackGlobalSections_comp_ne_zero_of_isOpenImmersion
      (U.ι ≫ e'.inv) σ _ _ (pullbackGlobalSections_univSection_ne_zero f L V w hw)
  obtain ⟨W, hpW, hW⟩ := exists_flat_zeroScheme_of_fibre π (univModule f L V) (univSection f L V)
    (σ x) hp U hzU hg
  exact ⟨W, hpW, by rw [univIdeal_eq]; exact hW⟩

/-- **(Fibre dictionary.)**  The point `(x, w)` of `𝔸(V; X)` lies in the image of the non-smooth
locus of the universal zero scheme `𝒵 → 𝔸(V; Spec k)` iff `x ∈ Z(w)` and `Z(w) → Spec k` is not
smooth at `x` (`w ≠ 0`, `X` integral: then `𝒵` is flat over the parameter space near the point,
since the fibre of `σ` is the nonzero section `w` of `L` on the integral `X`, an effective Cartier
divisor [Stacks 062Y]; `AlgebraicGeometry.exists_flat_zeroScheme_of_fibre`; then smoothness of a
flat family at a point is smoothness of the fibre there [Stacks 02V4], here via
`Scheme.Hom.smoothLocus_eq_preimage_of_isPullback` for the fibre square `isPullback_univMap`). -/
theorem tupleSection_mem_nonSmooth_iff [IsProper f] [IsIntegral X] [LocallyOfFiniteType f] (w : V) (hw : w ≠ 0) (x : X) :
    tupleSection f (Lc L 1) (Vc f L V 1) (fun _ => w) x ∈ nonSmooth f L V ↔
      (x ∈ locus w ∧ ¬ ZeroSmoothAt f L V w x) := by
  set J := KLOS.Bertini.Tuple.tupleIdeal L (fun _ : Fin 1 => sec w) with hJ
  set σ := tupleSection f (Lc L 1) (Vc f L V 1) (fun _ => w) with hσ
  obtain ⟨i, hi, hcomm⟩ := exists_incl f L V w
  haveI : LocallyOfFinitePresentation (J.subschemeι ≫ f) := lfp_subschemeι_comp f J
  have hinj : Function.Injective (UnivIdeal f L V 1).subschemeι :=
    (UnivIdeal f L V 1).subschemeι.isEmbedding.injective
  constructor
  · rintro ⟨pt, hpt, hp⟩
    have hx : x ∈ locus w := (tupleSection_mem_range_iff f L V w x).1 ⟨pt, hp⟩
    refine ⟨hx, fun hZS => hpt ?_⟩
    obtain ⟨W, hxW, hflat⟩ := exists_flat_nbhd f L V w hw x hx
    have hsq := isPullback_comap (UnivIdeal f L V 1) W.ι
    set j := Scheme.IdealSheafData.subschemeMap ((UnivIdeal f L V 1).comap W.ι)
      (UnivIdeal f L V 1) W.ι ((UnivIdeal f L V 1).le_map_comap W.ι) with hj
    haveI : IsOpenImmersion j := MorphismProperty.of_isPullback hsq.flip inferInstance
    haveI : Flat (j ≫ univMap f L V 1) := by
      have : j ≫ univMap f L V 1 = ((UnivIdeal f L V 1).comap W.ι).subschemeι ≫ W.ι ≫
          totalToParam f (Lc L 1) (Vc f L V 1) := by
        rw [univMap, ← Category.assoc, hsq.w, Category.assoc]
      rw [this]; exact hflat
    obtain ⟨z, hz, -⟩ := exists_preimage_of_isPullback hsq pt ⟨σ x, hxW⟩ hp
    obtain ⟨q0, hq0⟩ : x ∈ Set.range J.subschemeι := by
      rw [Scheme.IdealSheafData.range_subschemeι, hJ, tupleIdeal_fin_one]; exact hx
    have hi_q0 : i q0 = pt := hinj (by
      rw [← Scheme.Hom.comp_apply, hcomm, Scheme.Hom.comp_apply, hq0]; exact hp.symm)
    have := (mem_smoothLocus_iff_of_flat_open hi j q0 z (hz.trans hi_q0.symm)).1 (hZS q0 hq0)
    rwa [hi_q0] at this
  · rintro ⟨hx, hn⟩
    simp only [ZeroSmoothAt, not_forall] at hn
    obtain ⟨q, hq, hqs⟩ := hn
    refine ⟨i q, ?_, ?_⟩
    · intro hs
      haveI := smooth_smoothLocus_ι_comp (univMap f L V 1)
      exact hqs ((mem_smoothLocus_iff_of_flat_open hi (univMap f L V 1).smoothLocus.ι q
        ⟨i q, hs⟩ rfl).2 hs)
    · rw [← Scheme.Hom.comp_apply, hcomm, Scheme.Hom.comp_apply, hq]

open IsLocalRing in
/-- For a regular local ring `R` and `0 ≠ c ∈ 𝔪`, the quotient `R/(c)` is regular iff `c ∉ 𝔪²`. -/
theorem isRegularLocalRing_quotient_span_iff (R : Type*) [CommRing R] [IsRegularLocalRing R]
    (c : R) (hc : c ∈ maximalIdeal R) (hc0 : c ≠ 0) :
    IsRegularLocalRing (R ⧸ Ideal.span {c}) ↔ c ∉ maximalIdeal R ^ 2 := by
  constructor
  · intro hreg hc2
    haveI : IsDomain R := IsRegularLocalRing.isDomain R
    have hnz : c ∈ nonZeroDivisors R := mem_nonZeroDivisors_of_ne_zero hc0
    have h1 := ringKrullDim_quotient_succ_le_of_nonZeroDivisor hnz
    haveI := hreg
    haveI : IsLocalHom (Ideal.Quotient.mk (Ideal.span {c})) :=
      IsLocalHom.of_surjective _ Ideal.Quotient.mk_surjective
    have h2 := IsLocalRing.ringKrullDim_le_of_surjective_of_ker_le_maximalIdeal_sq
      (A := R) (B := R ⧸ Ideal.span {c}) (Ideal.Quotient.mk (Ideal.span {c}))
      Ideal.Quotient.mk_surjective (by
        rw [Ideal.mk_ker]
        exact (Ideal.span_singleton_le_iff_mem _).2 hc2)
    -- finiteness
    have hfin : ∃ n : ℕ, ringKrullDim (R ⧸ Ideal.span {c}) = n := by
      refine ⟨(maximalIdeal (R ⧸ Ideal.span {c})).spanFinrank, ?_⟩
      exact (IsRegularLocalRing.spanFinrank_maximalIdeal).symm
    obtain ⟨n, hn⟩ := hfin
    rw [hn] at h1 h2
    have : ((n : ℕ) : WithBot ℕ∞) + 1 ≤ n := h1.trans h2
    have h3 : ((n + 1 : ℕ) : WithBot ℕ∞) ≤ (n : ℕ) := by exact_mod_cast this
    have h4 : n + 1 ≤ n := by exact_mod_cast h3
    omega
  · intro h2
    exact (quotient_isRegularLocalRing R c hc h2).1

open KLOS.Bertini.S16 in
/-- The germ of a section is the frame coordinate times a stalk element. -/
theorem exists_Γgerm_eq_coord_smul {Y : Scheme.{u}} {M : Y.Modules}
    [AlgebraicGeometry.SheafOfModules.IsInvertible Y.sheaf.obj Y.ringCatSheaf.property M]
    {y : Y} (F : Frame M y) (s : Γ(M, ⊤)) :
    ∃ g : TopCat.Presheaf.stalk (C := Ab.{u}) M.presheaf y,
      (M.presheaf.Γgerm y).hom s = F.coord s • g := by
  obtain ⟨b, hb⟩ := (F.ψ_bijective F.U.1 le_rfl).2 1
  set sU := M.presheaf.map (homOfLE (le_top : F.U.1 ≤ ⊤)).op s with hsU
  have h1 : sU = (F.ψ F.U.1 le_rfl sU) • b := by
    apply (F.ψ_bijective F.U.1 le_rfl).1
    rw [LinearMap.map_smul, hb, smul_eq_mul, mul_one]
  have h2 : (M.presheaf.Γgerm y).hom s = (M.presheaf.germ F.U.1 y F.hy).hom sU :=
    (TopCat.Presheaf.germ_res_apply M.presheaf (homOfLE (le_top : F.U.1 ≤ ⊤)) y F.hy s).symm
  refine ⟨(M.presheaf.germ F.U.1 y F.hy).hom b, ?_⟩
  rw [h2, h1, Stacks.ModuleStalk.germ_smul]
  rfl

open KLOS.Bertini.S16 in
/-- Conversely, if the germ lies in `𝔪² Mₓ`, the frame coordinate lies in `𝔪²`. -/
theorem coord_mem_sq_of_germ_mem {Y : Scheme.{u}} {M : Y.Modules}
    [AlgebraicGeometry.SheafOfModules.IsInvertible Y.sheaf.obj Y.ringCatSheaf.property M]
    {y : Y} (F : Frame M y) (s : Γ(M, ⊤))
    (h : (M.presheaf.Γgerm y).hom s ∈ KLOS.Ji.maxSqSmul M y) :
    F.coord s ∈ IsLocalRing.maximalIdeal (Y.presheaf.stalk y) ^ 2 := by
  obtain ⟨κ, hκ⟩ := F.exists_kappa
  have h1 : κ ((M.presheaf.Γgerm y).hom s) = F.coord s := by
    have := hκ F.U.1 le_rfl F.hy (M.presheaf.map (homOfLE (le_top : F.U.1 ≤ ⊤)).op s)
    rw [TopCat.Presheaf.germ_res_apply] at this
    exact this
  rw [← h1]
  unfold KLOS.Ji.maxSqSmul at h
  refine Submodule.smul_induction_on h (fun r hr n _ => ?_) (fun a b ha hb => ?_)
  · rw [LinearMap.map_smul]
    exact Ideal.mul_mem_right _ _ hr
  · rw [map_add]; exact add_mem ha hb

/-- **(Local algebra.)**  For `k` algebraically closed, `X` integral of finite type, `x` a
regular point and `0 ≠ w ∈ V` with `x ∈ Z(w)`: `Z(w) → Spec k` is smooth at `x` iff
`w ∉ 𝔪ₓ² L`.  (Smooth ⟺ regular for the perfect field `k`
(`KLOS.mem_smoothLocus_iff_regular'`); with a frame `F` of `L` at `x` the stalk of `Z(w)` is
`𝒪ₓ/(F.coord w)`, which is regular iff `F.coord w ∉ 𝔪ₓ²`
(`isRegularLocalRing_quotient_span_iff`).) -/
theorem zeroSmoothAt_iff_notMem_tanSub [IsAlgClosed k] [IsIntegral X] [LocallyOfFiniteType f]
    (w : V) (hw : w ≠ 0) (x : X) (hx : x ∈ locus w) (hr : KLOS.IsRegPt x) :
    ZeroSmoothAt f L V w x ↔
      (w : Stacks.Bertini.globalSections k f L) ∉ KLOS.Ji.tanSub f L x := by
  haveI hinv : AlgebraicGeometry.SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property L :=
    (inferInstance : IsInvertibleModule X L)
  haveI : IsRegularLocalRing (X.presheaf.stalk x) := hr
  obtain ⟨F⟩ := KLOS.Bertini.S16.exists_frame L x
  set s : Γ(L, ⊤) := sec w with hs
  have hZ : KLOS.Bertini.Tuple.tupleIdeal L (fun _ : Fin 1 => s) =
      Stacks.Chow.zeroSchemeOfSection X L s := by
    simp [KLOS.Bertini.Tuple.tupleIdeal]
  set Z := KLOS.Bertini.Tuple.tupleIdeal L (fun _ : Fin 1 => s) with hZdef
  have hst : IdealSheafData.stalk Z x = Ideal.span {F.coord s} := by
    rw [hZ]; exact F.stalk_zeroScheme s
  have hsupp : x ∈ (Z.support : Set X) := by
    rw [hZdef, KLOS.Bertini.Tuple.support_tupleIdeal]
    exact Set.mem_iInter.2 fun _ => hx
  have hcm : F.coord s ∈ IsLocalRing.maximalIdeal (X.presheaf.stalk x) := by
    have := (IdealSheafData.stalk_le_maximalIdeal_iff_mem_support Z x).2 hsupp
    rw [hst] at this
    exact this (Ideal.subset_span rfl)
  have hc0 : F.coord s ≠ 0 := by
    intro h0
    obtain ⟨g, hg⟩ := exists_Γgerm_eq_coord_smul F s
    rw [h0, zero_smul] at hg
    refine Stacks.ChernCap42.germ_ne_zero_of_ne_zero L s ?_ x hg
    intro h
    exact hw (Subtype.ext h)
  have hiff : (w : Stacks.Bertini.globalSections k f L) ∈ KLOS.Ji.tanSub f L x ↔
      F.coord s ∈ IsLocalRing.maximalIdeal (X.presheaf.stalk x) ^ 2 :=
    ⟨fun h => coord_mem_sq_of_germ_mem F s h,
     fun h => KLOS.Ji.SReg.germ_mem_maxSq_of_coord F s h⟩
  rw [hiff, ← isRegularLocalRing_quotient_span_iff _ _ hcm hc0]
  have hreg : ∀ q : Z.subscheme, Z.subschemeι q = x →
      (q ∈ (Z.subschemeι ≫ f).smoothLocus ↔ IsRegularLocalRing (X.presheaf.stalk x ⧸ Ideal.span {F.coord s})) := by
    intro q hq
    rw [KLOS.Bertini.CutAsm.mem_smoothLocus_iff_regular']
    rw [← hst]
    exact ⟨fun h => hq ▸ KLOS.Bertini.S16.regular_quotient_of_isRegular Z q h,
      fun h => KLOS.Bertini.S16.isRegular_of_quotient' Z q x hq h⟩
  unfold ZeroSmoothAt
  constructor
  · intro h
    obtain ⟨q, hq⟩ : x ∈ Set.range Z.subschemeι := by
      rw [Scheme.IdealSheafData.range_subschemeι]; exact hsupp
    exact (hreg q hq).1 (h q hq)
  · intro h q hq
    exact (hreg q hq).2 h

theorem tanSub_le_locus (w : V) (x : X)
    (h : (w : Stacks.Bertini.globalSections k f L) ∈ KLOS.Ji.tanSub f L x) : x ∈ locus w := by
  rw [locus, KLOS.Ji.Tan.zeroLocus_iff_germ_mem]
  exact KLOS.Ji.Tan.maxPowSmul_mono L x (by norm_num : 1 ≤ 2) h

/-- **Leaf D1c(i-b).**  Pointwise description of the tangent incidence. -/
theorem tupleSection_mem_tanIncidence_iff [IsAlgClosed k] [IsProper f] [IsIntegral X]
    (x : X) (hr : KLOS.IsRegPt x) (w : V) :
    tupleSection f (Lc L 1) (Vc f L V 1) (fun _ => w) x ∈ tanIncidence f L V ↔
      (w : Stacks.Bertini.globalSections k f L) ∈ KLOS.Ji.tanSub f L x := by
  haveI : LocallyOfFiniteType f := inferInstance
  by_cases hw : w = 0
  · subst hw
    simp only [tanIncidence, Set.mem_union, tupleSection_mem_zeroSec_iff, true_or, true_iff]
    exact Submodule.zero_mem _
  · simp only [tanIncidence, Set.mem_union, tupleSection_mem_zeroSec_iff, hw, false_or]
    rw [tupleSection_mem_nonSmooth_iff f L V w hw x]
    constructor
    · rintro ⟨hx, hn⟩
      by_contra hnot
      exact hn ((zeroSmoothAt_iff_notMem_tanSub f L V w hw x hx hr).2 hnot)
    · intro ht
      have hx := tanSub_le_locus f L V w x ht
      exact ⟨hx, fun hs => (zeroSmoothAt_iff_notMem_tanSub f L V w hw x hx hr).1 hs ht⟩

end KLOS.Ji.TanInc

end
