module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.Jouanolou.PencilProofs.Leaves
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.Jouanolou.PencilProofs.FamilyProof
public import StacksFrontier.AlgebraicGeometry.MoreMorphisms.GenericFibre.GenericFibreResidueFieldCriterion

set_option maxSynthPendingDepth 3
/-!
# Leaves for `pencil_spread` (N3-G): spreading out over `𝔸¹`

For `g ∈ Γ(X, U)` let `q : U → 𝔸¹_k`, `T ↦ g`.  If `k(T) = k(g)` is algebraically closed in `K(X)`
then the generic fibre of `q` is geometrically irreducible
(`Algebra.IsGeometricallyIrreducible.of_algebraicClosure_eq_bot`,
`geometricallyIrreducible_fiber_iff_isGeometricallyIrreducible_residueField`), so by Stacks 0559
the fibres over a nonempty open of `𝔸¹_k` — all `k`-points but finitely many — are irreducible.
-/

open CategoryTheory AlgebraicGeometry Topology Limits
universe u
@[expose] public noncomputable section
namespace KLOS.Bertini.Jouanolou.PencilProofs
variable {k : Type u} [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k))

/-- `k → Γ(U, ⊤)` for the open subscheme `U`. -/
def kU (U : X.Opens) : k →+* Γ(U.toScheme, ⊤) := ((Scheme.ΓSpecIso (.of k)).inv ≫ (U.ι ≫ f).appTop).hom

/-- The function `g ∈ Γ(X, U)` as a global section of the open subscheme. -/
def gU (U : X.Opens) (g : Γ(X, U)) : Γ(U.toScheme, ⊤) := U.topIso.inv g

/-- `k[T] → Γ(U, ⊤)`, `T ↦ g`. -/
def polyU (U : X.Opens) (g : Γ(X, U)) : Polynomial k →+* Γ(U.toScheme, ⊤) :=
  Polynomial.eval₂RingHom (kU f U) (gU U g)

/-- The morphism `U → 𝔸¹_k` given by `g`. -/
def qU (U : X.Opens) (g : Γ(X, U)) : U.toScheme ⟶ Spec (.of (Polynomial k)) :=
  U.toScheme.toSpecΓ ≫ Spec.map (CommRingCat.ofHom (polyU f U g))

/-- The `k`-point `T = c` of `𝔸¹_k`. -/
def vpt (c : k) : Spec (.of (Polynomial k)) :=
  (Spec.map (CommRingCat.ofHom (Polynomial.evalRingHom c))).base (genericPoint (Spec (.of k)))

theorem qU_comp_C (U : X.Opens) (g : Γ(X, U)) :
    qU f U g ≫ Spec.map (CommRingCat.ofHom Polynomial.C) = U.ι ≫ f := by
  have h1 : CommRingCat.ofHom Polynomial.C ≫ CommRingCat.ofHom (polyU f U g) =
      (Scheme.ΓSpecIso (.of k)).inv ≫ (U.ι ≫ f).appTop := by
    ext a
    simp [polyU, kU]
  unfold qU
  rw [Category.assoc]
  erw [← Spec.map_comp, h1, Spec.map_comp, ← Category.assoc, ← Scheme.toSpecΓ_naturality]
  simp

theorem quasiCompact_qU (U : X.Opens) (g : Γ(X, U)) (hUc : IsCompact (U : Set X)) :
    QuasiCompact (qU f U g) := by
  haveI : CompactSpace U.toScheme := isCompact_iff_compactSpace.mp hUc
  haveI : QuasiCompact (U.ι ≫ f) := inferInstance
  haveI : QuasiCompact (qU f U g ≫ Spec.map (CommRingCat.ofHom Polynomial.C)) := by
    rw [qU_comp_C]
    infer_instance
  exact QuasiCompact.of_comp (qU f U g) (Spec.map (CommRingCat.ofHom Polynomial.C))

theorem mem_vpt (c : k) (p : Polynomial k) : p ∈ (vpt c).asIdeal ↔ p.eval c = 0 := by
  have h : (vpt c).asIdeal = Ideal.comap (Polynomial.evalRingHom c)
      (genericPoint (Spec (.of k))).asIdeal := rfl
  have hb : (genericPoint (Spec (.of k)) : PrimeSpectrum k).asIdeal = ⊥ :=
    @Ideal.eq_bot_of_prime k _ _ (PrimeSpectrum.isPrime _)
  rw [h, Ideal.mem_comap, hb]
  simp

/-- A nonempty open of `𝔸¹_k` contains all `k`-points but finitely many. -/
theorem finite_not_mem_open (V : (Spec (.of (Polynomial k))).Opens) (hV : Nonempty V) :
    {c : k | vpt c ∉ V}.Finite := by
  classical
  obtain ⟨⟨P, hP⟩⟩ := hV
  let Vs : Set (PrimeSpectrum (Polynomial k)) := (V : Set (Spec (.of (Polynomial k))))
  have hVs : IsOpen Vs := V.isOpen
  obtain ⟨_, ⟨p, rfl⟩, hPp, hpV⟩ :=
    (PrimeSpectrum.isTopologicalBasis_basic_opens (R := Polynomial k)).exists_subset_of_mem_open
      (show P ∈ Vs from hP) hVs
  have hp0 : p ≠ 0 := by
    rintro rfl
    exact hPp (P.asIdeal.zero_mem)
  refine (p.roots.toFinset.finite_toSet).subset fun c hc => ?_
  have hc' : vpt c ∉ Vs := hc
  have : p ∈ (vpt c).asIdeal := by
    by_contra hnot
    exact hc' (hpV hnot)
  simp [(mem_vpt c p).1 this, hp0]


theorem germ_topIso_inv (U : X.Opens) (g : Γ(X, U)) (y : U.toScheme) :
    (U.stalkIso y).hom (U.toScheme.presheaf.germ ⊤ y trivial (U.topIso.inv g)) =
      X.presheaf.germ U y.1 y.2 g := by
  have h := congrArg (fun φ => φ (U.topIso.inv g)) (Scheme.Opens.germ_stalkIso_hom U (V := ⊤) y trivial)
  simp only [CommRingCat.comp_apply] at h
  rw [h]
  simp only [Scheme.Opens.topIso, Functor.mapIso_inv, Iso.op_inv, eqToIso.hom]
  erw [TopCat.Presheaf.germ_res_apply]

theorem mem_max_iff (U : X.Opens) (g : Γ(X, U)) (y : U.toScheme) :
    U.toScheme.presheaf.germ ⊤ y trivial (U.topIso.inv g) ∈
        IsLocalRing.maximalIdeal (U.toScheme.presheaf.stalk y) ↔
      X.presheaf.germ U y.1 y.2 g ∈ IsLocalRing.maximalIdeal (X.presheaf.stalk y.1) := by
  rw [← germ_topIso_inv U g y]
  set a := U.toScheme.presheaf.germ ⊤ y trivial (U.topIso.inv g)
  let e := (U.stalkIso y).commRingCatIsoToRingEquiv
  show a ∈ IsLocalRing.maximalIdeal _ ↔ e a ∈ IsLocalRing.maximalIdeal _
  rw [IsLocalRing.mem_maximalIdeal, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, mem_nonunits_iff]
  exact not_congr (MulEquiv.isUnit_map e.toMulEquiv).symm

theorem mem_qU (U : X.Opens) (g : Γ(X, U)) (y : U.toScheme) (P : Polynomial k) :
    P ∈ (qU f U g y).asIdeal ↔
      U.toScheme.presheaf.germ ⊤ y trivial (polyU f U g P) ∈
        IsLocalRing.maximalIdeal (U.toScheme.presheaf.stalk y) := by
  have hq : U.toScheme.fromSpecStalk y ≫ qU f U g =
      Spec.map (CommRingCat.ofHom (polyU f U g) ≫ U.toScheme.presheaf.germ ⊤ y trivial) := by
    have h1 := Scheme.fromSpecStalk_toSpecΓ U.toScheme y
    exact ((Category.assoc _ _ _).symm.trans (congrArg (fun m => m ≫ Spec.map (CommRingCat.ofHom (polyU f U g))) h1)).trans
      (Spec.map_comp _ _).symm
  have hy : qU f U g y = (Spec.map (CommRingCat.ofHom (polyU f U g) ≫
      U.toScheme.presheaf.germ ⊤ y trivial)) (IsLocalRing.closedPoint (U.toScheme.presheaf.stalk y)) := by
    rw [← hq]
    show qU f U g y = (qU f U g) ((U.toScheme.fromSpecStalk y) _)
    rw [Scheme.fromSpecStalk_closedPoint]
  rw [hy]
  rfl

theorem topIso_inv_restrict (U : X.Opens) (a : Γ(X, ⊤)) :
    U.topIso.inv (X.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op a) = U.ι.appTop a := by
  rw [Scheme.Opens.ι_appTop]
  simp only [Scheme.Opens.topIso, Functor.mapIso_inv, Iso.op_inv, eqToIso.hom]
  rw [← CommRingCat.comp_apply]
  erw [← X.presheaf.map_comp]
  rfl

theorem topIso_inv_constSec (U : X.Opens) (c : k) :
    U.topIso.inv (constSec f U c) = kU f U c := by
  unfold constSec kU
  rw [topIso_inv_restrict]
  simp [Scheme.Hom.comp_appTop]
  rfl

theorem polyU_X_sub_C (U : X.Opens) (g : Γ(X, U)) (c : k) :
    polyU f U g (Polynomial.X - Polynomial.C c) = U.topIso.inv (g - constSec f U c) := by
  simp only [map_sub]
  rw [topIso_inv_constSec]
  simp [polyU, gU]

theorem vpt_asIdeal (c : k) : (vpt c).asIdeal = Ideal.span {Polynomial.X - Polynomial.C c} := by
  rw [← Polynomial.ker_evalRingHom]
  ext p
  rw [mem_vpt]
  simp [RingHom.mem_ker]

instance vpt_isMaximal (c : k) : (vpt c).asIdeal.IsMaximal := by
  have : (vpt c).asIdeal = RingHom.ker (Polynomial.evalRingHom c) := by
    rw [vpt_asIdeal, Polynomial.ker_evalRingHom]
  rw [this]
  exact RingHom.ker_isMaximal_of_surjective _ (fun a => ⟨Polynomial.C a, by simp⟩)

theorem qU_eq_vpt_iff (U : X.Opens) (g : Γ(X, U)) (y : U.toScheme) (c : k) :
    qU f U g y = vpt c ↔ U.toScheme.presheaf.germ ⊤ y trivial (U.topIso.inv (g - constSec f U c)) ∈
        IsLocalRing.maximalIdeal (U.toScheme.presheaf.stalk y) := by
  rw [← polyU_X_sub_C, ← mem_qU]
  constructor
  · intro h
    rw [h, mem_vpt]
    simp
  · intro h
    apply PrimeSpectrum.ext
    have hle : (vpt c).asIdeal ≤ (qU f U g y).asIdeal := by
      rw [vpt_asIdeal, Ideal.span_le]
      simpa using h
    exact ((vpt_isMaximal c).eq_of_le (qU f U g y).isPrime.ne_top hle).symm
theorem image_fibre_qU (U : X.Opens) (g : Γ(X, U)) (c : k) :
    U.ι '' (qU f U g ⁻¹' {vpt c}) = zeroSet U (g - constSec f U c) := by
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    have h := (qU_eq_vpt_iff f U g y c).1 hy
    exact ⟨y.2, (mem_max_iff U (g - constSec f U c) y).1 h⟩
  · rintro ⟨hx, h⟩
    refine ⟨⟨x, hx⟩, ?_, rfl⟩
    exact (qU_eq_vpt_iff f U g ⟨x, hx⟩ c).2 ((mem_max_iff U (g - constSec f U c) ⟨x, hx⟩).2 h)

/-- `constSec` as a ring homomorphism. -/
def constHom (U : X.Opens) : k →+* Γ(X, U) :=
  (X.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op).hom.comp
    (f.appTop.hom.comp (Scheme.ΓSpecIso (.of k)).inv.hom)

theorem constSec_eq (U : X.Opens) (c : k) : constSec f U c = constHom f U c := rfl

theorem germ_constSec [IsIntegral X] (U : X.Opens) (hU : genericPoint X ∈ U) (c : k) :
    X.presheaf.germ U (genericPoint X) hU (constSec f U c) =
      (KLOS.functionFieldAlgebra f).algebraMap c := by
  unfold constSec
  exact TopCat.Presheaf.germ_res_apply X.presheaf (homOfLE (le_top : U ≤ ⊤)) (genericPoint X) hU _

theorem polyU_eq (U : X.Opens) (g : Γ(X, U)) (P : Polynomial k) :
    polyU f U g P = U.topIso.inv (P.eval₂ (constHom f U) g) := by
  have h1 : (kU f U) = U.topIso.inv.hom.comp (constHom f U) := by
    ext c
    exact (topIso_inv_constSec f U c).symm
  unfold polyU
  rw [Polynomial.coe_eval₂RingHom]
  have := Polynomial.hom_eval₂ P (constHom f U) U.topIso.inv.hom g
  change _ = U.topIso.inv.hom (Polynomial.eval₂ (constHom f U) g P)
  rw [this, ← h1]
  rfl

/-- The generic point of `X`, as a point of `U`. -/
def y0 [IrreducibleSpace X] (U : X.Opens) (hU : genericPoint X ∈ U) : U.toScheme := ⟨genericPoint X, hU⟩

theorem stalk_polyU [IsIntegral X] (U : X.Opens) (hU : genericPoint X ∈ U) (g : Γ(X, U)) :
    letI := KLOS.functionFieldAlgebra f
    ∀ [Algebra (RatFunc k) X.functionField] [IsScalarTower k (RatFunc k) X.functionField],
    algebraMap (RatFunc k) X.functionField RatFunc.X =
        X.presheaf.germ U (genericPoint X) hU g → ∀ P : Polynomial k,
    (U.stalkIso (y0 U hU)).hom
        (U.toScheme.presheaf.germ ⊤ (y0 U hU) trivial (polyU f U g P)) =
      algebraMap (RatFunc k) X.functionField (algebraMap (Polynomial k) (RatFunc k) P) := by
  letI := KLOS.functionFieldAlgebra f
  intro _ _ hgerm P
  rw [polyU_eq, germ_topIso_inv U _ (y0 U hU)]
  have h1 := Polynomial.hom_eval₂ P (constHom f U) (X.presheaf.germ U (genericPoint X) hU).hom g
  change (X.presheaf.germ U (genericPoint X) hU).hom (Polynomial.eval₂ (constHom f U) g P) = _
  rw [h1]
  have hc : (X.presheaf.germ U (genericPoint X) hU).hom.comp (constHom f U) = algebraMap k X.functionField :=
    RingHom.ext (germ_constSec f U hU)
  rw [hc, ← hgerm]
  change Polynomial.aeval (algebraMap (RatFunc k) X.functionField RatFunc.X) P = _
  rw [Polynomial.aeval_algebraMap_apply]
  congr 1
  rw [← RatFunc.algebraMap_X, Polynomial.aeval_algebraMap_apply]
  simp

theorem asIdeal_genericPoint_polynomial :
    (genericPoint (Spec (.of (Polynomial k))) : PrimeSpectrum (Polynomial k)).asIdeal = ⊥ :=
  le_bot_iff.mp
    ((PrimeSpectrum.le_iff_specializes _ (⟨⊥, inferInstance⟩ : PrimeSpectrum (Polynomial k))).mpr
      (genericPoint_specializes (⟨⊥, inferInstance⟩ : PrimeSpectrum (Polynomial k))))

theorem mem_max_stalk_iff (U : X.Opens) (y : U.toScheme) (a : U.toScheme.presheaf.stalk y) :
    a ∈ IsLocalRing.maximalIdeal (U.toScheme.presheaf.stalk y) ↔
      (U.stalkIso y).hom a ∈ IsLocalRing.maximalIdeal (X.presheaf.stalk y.1) := by
  let e := (U.stalkIso y).commRingCatIsoToRingEquiv
  show a ∈ IsLocalRing.maximalIdeal _ ↔ e a ∈ IsLocalRing.maximalIdeal _
  rw [IsLocalRing.mem_maximalIdeal, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, mem_nonunits_iff]
  exact not_congr (MulEquiv.isUnit_map e.toMulEquiv).symm

theorem qU_generic [IsIntegral X] (U : X.Opens) (hU : genericPoint X ∈ U) (g : Γ(X, U)) :
    letI := KLOS.functionFieldAlgebra f
    ∀ [Algebra (RatFunc k) X.functionField] [IsScalarTower k (RatFunc k) X.functionField],
    algebraMap (RatFunc k) X.functionField RatFunc.X =
        X.presheaf.germ U (genericPoint X) hU g →
    qU f U g (y0 U hU) = genericPoint (Spec (.of (Polynomial k))) := by
  letI := KLOS.functionFieldAlgebra f
  intro _ _ hgerm
  apply PrimeSpectrum.ext
  rw [asIdeal_genericPoint_polynomial, eq_bot_iff]
  intro P hP
  rw [mem_qU, mem_max_stalk_iff, stalk_polyU f U hU g hgerm P] at hP
  have h0 : algebraMap (RatFunc k) X.functionField (algebraMap (Polynomial k) (RatFunc k) P) = 0 := by
    have := (IsLocalRing.maximalIdeal_eq_bot (R := X.functionField)) ▸ hP
    exact Ideal.mem_bot.1 this
  have := (map_eq_zero_iff _ (algebraMap (RatFunc k) X.functionField).injective).1 h0
  exact (map_eq_zero_iff _ (IsFractionRing.injective (Polynomial k) (RatFunc k))).1 this

theorem qU_appTop_inv (U : X.Opens) (g : Γ(X, U)) (P : Polynomial k) :
    (qU f U g).appTop ((Scheme.ΓSpecIso (.of (Polynomial k))).inv P) = polyU f U g P := by
  unfold qU
  rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, Scheme.toSpecΓ_appTop]
  have := Scheme.ΓSpecIso_naturality (CommRingCat.ofHom (polyU f U g))
  have h2 := congrArg (fun m => (CommRingCat.Hom.hom m) ((Scheme.ΓSpecIso (.of (Polynomial k))).inv P)) this
  simp only [CommRingCat.comp_apply] at h2
  refine h2.trans ?_
  change (polyU f U g) ((Scheme.ΓSpecIso (CommRingCat.of (Polynomial k))).hom ((Scheme.ΓSpecIso (CommRingCat.of (Polynomial k))).inv P)) = _
  rw [← CommRingCat.comp_apply]
  simp


theorem field_square [IsIntegral X] (U : X.Opens) (hU : genericPoint X ∈ U) (g : Γ(X, U)) :
    letI := KLOS.functionFieldAlgebra f
    ∀ [Algebra (RatFunc k) X.functionField] [IsScalarTower k (RatFunc k) X.functionField],
    algebraMap (RatFunc k) X.functionField RatFunc.X =
        X.presheaf.germ U (genericPoint X) hU g →
    ∀ (y : U.toScheme) (hy : y = y0 U hU)
      (hq : qU f U g y = genericPoint (Spec (.of (Polynomial k))))
      (hbij : Function.Bijective (U.toScheme.residue y)),
    letI := residueFieldAlgebraOfEq (qU f U g) hq
    ∃ (eB : RatFunc k ≃+* (Spec (.of (Polynomial k))).residueField (genericPoint (Spec (.of (Polynomial k)))))
      (eT : X.functionField ≃+* U.toScheme.residueField y),
      ∀ a, eT (algebraMap (RatFunc k) X.functionField a) =
        algebraMap ((Spec (.of (Polynomial k))).residueField (genericPoint (Spec (.of (Polynomial k)))))
          (U.toScheme.residueField y) (eB a) := by
  letI := KLOS.functionFieldAlgebra f
  intro _ _ hgerm y hy hq hbij
  subst hy
  letI := residueFieldAlgebraOfEq (qU f U g) hq
  letI : Algebra (CommRingCat.of (Polynomial k)) ((Spec (.of (Polynomial k))).residueField
      (genericPoint (Spec (.of (Polynomial k))))) :=
    specResidueFieldAlgebra (CommRingCat.of (Polynomial k)) (genericPoint (Spec (.of (Polynomial k))))
  haveI : IsFractionRing (CommRingCat.of (Polynomial k)) ((Spec (.of (Polynomial k))).residueField
      (genericPoint (Spec (.of (Polynomial k))))) :=
    isFractionRing_specResidueField_genericPoint _
  let eB := IsLocalization.algEquiv (nonZeroDivisors (Polynomial k)) (RatFunc k)
    ((Spec (.of (Polynomial k))).residueField (genericPoint (Spec (.of (Polynomial k)))))
  let eT : X.functionField ≃+* U.toScheme.residueField (y0 U hU) :=
    RingEquiv.ofBijective ((U.toScheme.residue (y0 U hU)).hom.comp (U.stalkIso (y0 U hU)).inv.hom)
      (hbij.comp (ConcreteCategory.bijective_of_isIso (U.stalkIso (y0 U hU)).inv))
  refine ⟨eB.toRingEquiv, eT, fun a => ?_⟩
  have hring : (eT.toRingHom.comp (algebraMap (RatFunc k) X.functionField)) =
      (algebraMap _ (U.toScheme.residueField (y0 U hU))).comp eB.toRingEquiv.toRingHom := by
    refine IsLocalization.ringHom_ext (nonZeroDivisors (Polynomial k)) (RingHom.ext fun P => ?_)
    simp only [RingHom.comp_apply]
    have hL : eT.toRingHom ((algebraMap (RatFunc k) X.functionField) ((algebraMap (Polynomial k) (RatFunc k)) P)) =
        U.toScheme.residue (y0 U hU) (U.toScheme.presheaf.germ ⊤ (y0 U hU) trivial (polyU f U g P)) := by
      rw [← stalk_polyU f U hU g hgerm P]
      have := Iso.hom_inv_id_apply (U.stalkIso (y0 U hU)) (U.toScheme.presheaf.germ ⊤ (y0 U hU) trivial (polyU f U g P))
      show (U.toScheme.residue (y0 U hU)).hom ((U.stalkIso (y0 U hU)).inv.hom ((U.stalkIso (y0 U hU)).hom.hom _)) = _
      rw [this]
    have hR : (algebraMap _ (U.toScheme.residueField (y0 U hU)))
        (eB.toRingEquiv.toRingHom ((algebraMap (Polynomial k) (RatFunc k)) P)) =
        U.toScheme.residue (y0 U hU) (U.toScheme.presheaf.germ ⊤ (y0 U hU) trivial (polyU f U g P)) := by
      have h1 : eB.toRingEquiv.toRingHom ((algebraMap (Polynomial k) (RatFunc k)) P) =
          algebraMap (Polynomial k) _ P := eB.commutes P
      rw [h1]
      have hev := Scheme.Γevaluation_residueFieldCongr (X := Spec (.of (Polynomial k))) hq
      have hnat := Scheme.Γevaluation_naturality (qU f U g) (y0 U hU)
      have hs := qU_appTop_inv f U g P
      set s := (Scheme.ΓSpecIso (.of (Polynomial k))).inv P with hsdef
      have e1 : algebraMap (Polynomial k) ((Spec (.of (Polynomial k))).residueField
          (genericPoint (Spec (.of (Polynomial k))))) P =
          (Spec (.of (Polynomial k))).Γevaluation (genericPoint (Spec (.of (Polynomial k)))) s := rfl
      rw [e1]
      show (Scheme.Hom.residueFieldMapOfEq (qU f U g) hq).hom _ = _
      rw [← hev]
      unfold Scheme.Hom.residueFieldMapOfEq
      simp only [CommRingCat.hom_comp, RingHom.comp_apply]
      have hih := Iso.hom_inv_id_apply (Scheme.residueFieldCongr hq)
        ((Spec (.of (Polynomial k))).Γevaluation ((qU f U g) (y0 U hU)) s)
      have h3 := congrArg (fun m => CommRingCat.Hom.hom m s) hnat
      simp only [CommRingCat.comp_apply, CommRingCat.hom_comp, RingHom.comp_apply] at h3
      rw [hs] at h3
      refine (congrArg (CommRingCat.Hom.hom (Scheme.Hom.residueFieldMap (qU f U g) (y0 U hU))) hih).trans (h3.trans ?_)
      rfl
    rw [hL, hR]
  exact congrArg (fun φ => φ a) hring

theorem gi_generic [IsIntegral X] [LocallyOfFiniteType f] (U : X.Opens)
    (hU : genericPoint X ∈ U) (g : Γ(X, U)) :
    letI := KLOS.functionFieldAlgebra f
    ∀ [Algebra (RatFunc k) X.functionField] [IsScalarTower k (RatFunc k) X.functionField],
      algebraMap (RatFunc k) X.functionField RatFunc.X =
          X.presheaf.germ U (genericPoint X) hU g →
      algebraicClosure (RatFunc k) X.functionField = ⊥ →
      haveI : Nonempty U := ⟨⟨genericPoint X, hU⟩⟩
      GeometricallyIrreducible
        ((qU f U g).fiberToSpecResidueField (genericPoint (Spec (.of (Polynomial k))))) := by
  letI := KLOS.functionFieldAlgebra f
  intro _ _ hgerm hclosed
  haveI : Nonempty U := ⟨⟨genericPoint X, hU⟩⟩
  have hι : genericPoint U.toScheme = y0 U hU :=
    Subtype.ext (Scheme.Opens.ι_genericPoint U)
  have hq : qU f U g (genericPoint U.toScheme) = genericPoint (Spec (.of (Polynomial k))) := by
    rw [hι]
    exact qU_generic f U hU g hgerm
  have hbij : Function.Bijective (U.toScheme.residue (genericPoint U.toScheme)) :=
    Stacks.Chow.bijective_residue_genericPoint U.toScheme
  rw [geometricallyIrreducible_fiber_iff_isGeometricallyIrreducible_residueField (qU f U g) hq]
  letI := residueFieldAlgebraOfEq (qU f U g) hq
  apply Algebra.IsGeometricallyIrreducible.of_algebraicClosure_eq_bot
  obtain ⟨eB, eT, hcompat⟩ := field_square f U hU g hgerm _ hι hq hbij
  exact IsAlgClosedIn.of_ringEquiv_square eB eT hcompat hclosed
theorem spread_of_ratio [IsIntegral X] [LocallyOfFiniteType f] (U : X.Opens)
    (hU : genericPoint X ∈ U) (hUc : IsCompact (U : Set X)) (g : Γ(X, U)) :
    letI := KLOS.functionFieldAlgebra f
    ∀ [Algebra (RatFunc k) X.functionField] [IsScalarTower k (RatFunc k) X.functionField],
      algebraMap (RatFunc k) X.functionField RatFunc.X =
          X.presheaf.germ U (genericPoint X) hU g →
      algebraicClosure (RatFunc k) X.functionField = ⊥ →
      ∃ S : Set k, S.Finite ∧ ∀ c : k, c ∉ S → IsIrreducible (zeroSet U (g - constSec f U c)) := by
  letI := KLOS.functionFieldAlgebra f
  intro _ _ hgerm hclosed
  haveI : Nonempty U := ⟨⟨genericPoint X, hU⟩⟩
  haveI : LocallyOfFiniteType (qU f U g) := by
    have h1 := qU_comp_C f U g
    have : LocallyOfFiniteType (qU f U g ≫ Spec.map (CommRingCat.ofHom Polynomial.C)) := by
      rw [h1]
      infer_instance
    exact LocallyOfFiniteType.of_comp (f := qU f U g) (g := Spec.map (CommRingCat.ofHom Polynomial.C)) this
  haveI := quasiCompact_qU f U g hUc
  obtain ⟨V, hVne, hV⟩ := geometricallyIrreducibleAfterShrinking (qU f U g) inferInstance inferInstance
    inferInstance _ (genericPoint_spec _) (gi_generic f U hU g hgerm hclosed)
  refine ⟨{c : k | vpt c ∉ V}, finite_not_mem_open V hVne, fun c hc => ?_⟩
  have hcV : vpt c ∈ V := by simpa using hc
  rw [← image_fibre_qU]
  have hgi := (geometricallyIrreducible_morphismRestrict_iff_forall (qU f U g) V).1 hV ⟨vpt c, hcV⟩
  have hgi' : GeometricallyIrreducible ((qU f U g).fiberToSpecResidueField (vpt c)) := hgi
  haveI := hgi'
  have hirr : IrreducibleSpace ((qU f U g).fiber (vpt c)) :=
    GeometricallyIrreducible.irreducibleSpace_of_subsingleton
      ((qU f U g).fiberToSpecResidueField (vpt c))
  have hset : IsIrreducible (qU f U g ⁻¹' {vpt c}) := by
    rw [← Scheme.Hom.range_fiberι]
    exact (irr_iff_range _ (Scheme.Hom.fiberι (qU f U g) (vpt c)).isEmbedding).1 hirr
  exact hset.image U.ι U.ι.continuous.continuousOn

end KLOS.Bertini.Jouanolou.PencilProofs
end
