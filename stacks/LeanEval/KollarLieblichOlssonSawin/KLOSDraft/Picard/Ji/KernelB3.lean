module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.Ji.Main
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.Ji.Graph
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Numerical.Defs
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.Defs
public import StacksFrontier.AlgebraicGeometry.AmplePullback.Affine
public import StacksFrontier.AlgebraicGeometry.Variety.NumericalIntersections.Positivity
public import StacksFrontier.AlgebraicGeometry.Variety.NumericalIntersectionLeadingTerm
public import StacksFrontier.AlgebraicGeometry.GroupScheme.AbelianVariety.ZPowFiniteLocallyFree
public import StacksFrontier.AlgebraicGeometry.Divisors.Meromorphic.SectionPullbackRegularGeneral
public import StacksFrontier.AlgebraicGeometry.InvertiblePullbackFlat.GenericStalkGenerator
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.DetectProofs.CiRestrict
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Numerical.Curves.WeilSection.TensorPowerClass

set_option maxSynthPendingDepth 3

/-!
# Ji, step (b3): ampleness kills the multiple of `H`

Proof of `eq_zero_of_isPrincipal_restrict_smul` (statement of `Ji/Kernel.lean`), with the two
bridging lemmas `weilClass_tensorPower_restrict_eq_zero` and
`selfIntersectionNumber_eq_zero_of_weilClass_eq_zero` proved.  Both need normality
(`IsNormalScheme X` resp. `IsNormalScheme Z`), see their docstrings.

The argument: `N = ι^* L` is ample on the proper integral `Z` of dimension `d ≥ 1`, so
`(N^d · Z) > 0` (Stacks 0BEV), hence `((N^{⊗ n})^d · Z) = n^d (N^d · Z) > 0` for `n = |a| ≥ 1`;
but the hypothesis makes `N^{⊗ n}` Weil-trivial, whence `((N^{⊗ n})^d · Z) = 0`.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Classical Stacks.Ample
  KLOS.LeanEvalDefs

universe u

namespace KLOS.Ji

/-- Tensor powers of invertible modules are invertible, at the `X.sheaf.obj` spelling. -/
instance isInvertible_sheaf_tensorPower (Z : Scheme.{u}) (N : Z.Modules)
    [SheafOfModules.IsInvertible Z.presheaf Z.ringCatSheaf.2 N] (n : ℤ) :
    SheafOfModules.IsInvertible Z.sheaf.obj Z.ringCatSheaf.property
      (Stacks.SheafOfModules.Invertible.tensorPower Z.presheaf Z.ringCatSheaf.2 N n) :=
  Stacks.SheafOfModules.Invertible.tensorPower_isInvertible Z.presheaf Z.ringCatSheaf.2 N n

section BridgeInfra

open TopologicalSpace Opposite

attribute [-instance] Stacks.SheafOfModules.TensorStalkRingedSpace.stalkModule
attribute [local instance 2000] Stacks.ModuleStalk.moduleStalk

section XSide

variable {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X] (L : X.Modules)
  [SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property L]

theorem ord_eq_of_genericValue_eq (s : MeromorphicSection X.sheaf L)
    (hs : IsRegularMeromorphicSection X.sheaf L s) (Z : PrimeDivisor X)
    (m : L.presheaf.stalk Z.genericPoint)
    (hm : Submodule.span (X.presheaf.stalk Z.genericPoint) {m} = ⊤) (a : X.functionField)
    (h : meromorphicGenericValue X L s = a • L.presheaf.stalkSpecializes
      ((genericPoint_spec X).specializes trivial) m) :
    orderOfVanishingMeromorphic X L s hs Z = X.ord a Z.genericPoint := by
  have hqc : L.IsQuasicoherent := isQuasicoherent_of_isInvertible L
  exact (orderOfVanishingMeromorphicData X L s hs Z).property.2 m hm a
    ((constantGenericStalkModuleSection_meromorphicGenericValue X L s).trans
      (congrArg _ h))

/-- `L.val` with the ring presheaf in the form instance search expects. -/
abbrev LM : PresheafOfModules (X.presheaf ⋙ forget₂ CommRingCat RingCat) := L.val


/-- `μ ∈ L(V)` trivializes `L` over `V`. -/
def IsTrivSec (V : X.Opens) (μ : (LM L).obj (op V)) : Prop :=
  ∀ (V' : X.Opens) (h : V' ≤ V), Function.Bijective
    fun c : X.presheaf.obj (op V') => c • Stacks.ModuleStalk.res (LM L) h μ

variable {L} in
theorem IsTrivSec.bijective_germ {V : X.Opens} {μ : (LM L).obj (op V)} (h : IsTrivSec L V μ)
    (x : X) (hx : x ∈ V) :
    Function.Bijective fun r : X.presheaf.stalk x =>
      r • Stacks.ModuleStalk.germ (LM L) V x hx μ :=
  Stacks.ModuleStalk.bijective_smul_germ (O := X.presheaf) (M := LM L) μ h x hx

theorem exists_isTrivSec (x : X) : ∃ (V : X.Opens) (_ : x ∈ V) (μ : (LM L).obj (op V)),
    IsTrivSec L V μ := by
  have hL : Stacks.SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 L :=
    (Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ L).2 ‹_›
  obtain ⟨W, hxW, a, ha⟩ := Stacks.SheafOfModules.exists_bijective_smul_of_isInvertible
    (X := X.toRingedSpace) L x
  exact ⟨W, hxW, a, ha⟩

variable {L} in
theorem IsTrivSec.span_germ {V : X.Opens} {μ : (LM L).obj (op V)} (h : IsTrivSec L V μ)
    (x : X) (hx : x ∈ V) :
    Submodule.span (X.presheaf.stalk x) {Stacks.ModuleStalk.germ (LM L) V x hx μ} = ⊤ := by
  refine eq_top_iff.2 fun n _ => Submodule.mem_span_singleton.2 ?_
  exact (h.bijective_germ x hx).2 n

theorem mem_of_specializes {V : X.Opens} {x y : X} (h : y ⤳ x) (hx : x ∈ V) : y ∈ V :=
  h.mem_open V.isOpen hx

theorem exists_goodGenericValue (W : WeilDivisor X)
    (hcl : weilDivisorClassOfInvertibleSheaf X L = (W : weilDivisorClassGroup X)) :
    ∃ v : L.presheaf.stalk (genericPoint X), v ≠ 0 ∧
      ∀ (V : X.Opens) (μ : (LM L).obj (op V)) (_ : IsTrivSec L V μ) (Z : PrimeDivisor X)
        (hZ : Z.genericPoint ∈ V) (a : X.functionField),
        v = a • Stacks.ModuleStalk.germ (LM L) V (genericPoint X)
          (mem_of_specializes (genericPoint_specializes _) hZ) μ →
          X.ord a Z.genericPoint = W.val Z := by
  obtain ⟨s0, hs0⟩ := exists_isRegularMeromorphicSection_of_isIntegral X L
  have h1 := weilDivisorClassOfInvertibleSheaf_eq X L s0 hs0
  rw [hcl] at h1
  have h2 : -(weilDivisorOfMeromorphicSection X L s0 hs0 : weilDivisorClassGroup X) +
      (W : weilDivisorClassGroup X) = 0 := by
    rw [← h1]; exact neg_add_cancel _
  have h3 : ((-(weilDivisorOfMeromorphicSection X L s0 hs0) + W : WeilDivisor X) :
      weilDivisorClassGroup X) = 0 := by
    rw [QuotientAddGroup.mk_add, QuotientAddGroup.mk_neg]; exact h2
  obtain ⟨f, hf⟩ := (mk_eq_zero_iff X _).1 h3
  have hqc : L.IsQuasicoherent := isQuasicoherent_of_isInvertible L
  set φ : X.functionField := (Stacks.Chow.rationalFunctionsEquivFunctionField X).val f with hφ
  have hφ0 : φ ≠ 0 := (f.isUnit.map (Stacks.Chow.rationalFunctionsEquivFunctionField X).val).ne_zero
  have hv0 : meromorphicGenericValue X L s0 ≠ 0 :=
    ne_zero_of_isRegularMeromorphicSection L s0 hs0
      (constantGenericStalkModuleSection_meromorphicGenericValue X L s0)
  refine ⟨φ • meromorphicGenericValue X L s0, smul_ne_zero hφ0 hv0, ?_⟩
  intro V μ hμ Z hZ a ha
  have hη : genericPoint X ∈ V := mem_of_specializes (genericPoint_specializes _) hZ
  obtain ⟨b, hb⟩ := (hμ.bijective_germ (genericPoint X) hη).2 (meromorphicGenericValue X L s0)
  have hb' : meromorphicGenericValue X L s0 = b • Stacks.ModuleStalk.germ (LM L) V
      (genericPoint X) hη μ := hb.symm
  have hspec : L.presheaf.stalkSpecializes ((genericPoint_spec X).specializes trivial)
      (Stacks.ModuleStalk.germ (LM L) V Z.genericPoint hZ μ) =
      Stacks.ModuleStalk.germ (LM L) V (genericPoint X) hη μ :=
    TopCat.Presheaf.germ_stalkSpecializes_apply (LM L).presheaf hZ _ μ
  have hord := ord_eq_of_genericValue_eq L s0 hs0 Z _ (hμ.span_germ Z.genericPoint hZ) b
    (by rw [hspec]; exact hb')
  have hb0 : b ≠ 0 := fun h => hv0 (by rw [hb', h]; exact zero_smul _ _)
  have hab : a = φ * b := by
    refine (hμ.bijective_germ (genericPoint X) hη).1 ?_
    show a • _ = (φ * b) • _
    rw [mul_smul, ← hb', ← ha]
    rfl
  have hfZ := congrArg (fun D : WeilDivisor X => D.val Z) hf
  simp only [AddSubgroup.coe_add, AddSubgroup.coe_neg, Pi.add_apply, Pi.neg_apply,
    principalDivisor_apply, weilDivisorOfMeromorphicSection_apply] at hfZ
  rw [hab, Scheme.ord_mul hφ0 hb0]
  rw [hord, ← hφ] at hfZ
  omega

end XSide

section ZSide

variable {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X] (L : X.Modules)
  [SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property L]
  {Z : Scheme.{u}} [IsIntegral Z] [IsLocallyNoetherian Z] (ι : Z ⟶ X)

/-- The pullback of a local section of `L` to a local section of `ι^* L`. -/
def pbSec (V : X.Opens) (μ : (LM L).obj (op V)) :
    (LM ((Scheme.Modules.pullback ι).obj L)).obj (op (ι ⁻¹ᵁ V)) :=
  ((((RingedSpaceModuleAdjunction.modulePullbackPushforwardAdjunction
          ι.toLRSHom.toShHom).unit.app L).val.app (op V)).hom μ)

variable {L} in
theorem IsTrivSec.pb_bijective_germ {V : X.Opens} {μ : (LM L).obj (op V)}
    (hμ : IsTrivSec L V μ) (z : Z) (hz : ι z ∈ V) :
    Function.Bijective fun r : Z.presheaf.stalk z =>
      r • Stacks.ModuleStalk.germ (LM ((Scheme.Modules.pullback ι).obj L)) (ι ⁻¹ᵁ V) z hz
        (pbSec L ι V μ) :=
  by
  have := bijective_smul_germ_modulePullbackUnit ι.toLRSHom L z V hz μ hμ
  refine cast ?_ this
  rfl

theorem pb_germ_smul (V : X.Opens) (μ : (LM L).obj (op V)) (c : X.presheaf.obj (op V))
    (x : Z) (hx : x ∈ ι ⁻¹ᵁ V) :
    Stacks.ModuleStalk.germ (LM ((Scheme.Modules.pullback ι).obj L)) (ι ⁻¹ᵁ V) x hx
        (pbSec L ι V (c • μ)) =
      (ι.stalkMap x).hom (X.presheaf.germ V (ι x) hx c) •
        Stacks.ModuleStalk.germ (LM ((Scheme.Modules.pullback ι).obj L)) (ι ⁻¹ᵁ V) x hx
          (pbSec L ι V μ) := by
  have h0 := modulePullbackUnitApp_smul ι.toLRSHom L V c μ
  obtain ⟨r, hr1, hr2⟩ : ∃ r : Z.presheaf.obj (op (ι ⁻¹ᵁ V)),
      r = pullbackSectionOver ι.toLRSHom (ι ⁻¹ᵁ V) V le_rfl c ∧
        pbSec L ι V (c • μ) = r • pbSec L ι V μ := ⟨_, rfl, h0⟩
  have hg : Z.presheaf.germ (ι ⁻¹ᵁ V) x hx r =
      (ι.stalkMap x).hom (X.presheaf.germ V (ι x) hx c) := by
    rw [hr1]
    refine Eq.trans ?_ (Scheme.Hom.germ_stalkMap_apply ι V x hx c).symm
    show Z.presheaf.germ (ι ⁻¹ᵁ V) x hx (Z.presheaf.map (homOfLE le_rfl).op (ι.c.app (op V) c)) = _
    rw [Z.presheaf.germ_res_apply]
  rw [hr2, Stacks.ModuleStalk.presheafGerm_smul, hg]

theorem pb_germ_res {V V' : X.Opens} (h : V' ≤ V) (μ : (LM L).obj (op V)) (x : Z)
    (hx : x ∈ ι ⁻¹ᵁ V') :
    Stacks.ModuleStalk.germ (LM ((Scheme.Modules.pullback ι).obj L)) (ι ⁻¹ᵁ V') x hx
        (pbSec L ι V' (Stacks.ModuleStalk.res (LM L) h μ)) =
      Stacks.ModuleStalk.germ (LM ((Scheme.Modules.pullback ι).obj L)) (ι ⁻¹ᵁ V) x (h hx)
          (pbSec L ι V μ) := by
  have hnat := PresheafOfModules.naturality_apply
    (((RingedSpaceModuleAdjunction.modulePullbackPushforwardAdjunction
          ι.toLRSHom.toShHom).unit.app L).val) (homOfLE h).op μ
  have h2 : pbSec L ι V' (Stacks.ModuleStalk.res (LM L) h μ) =
      Stacks.ModuleStalk.res (LM ((Scheme.Modules.pullback ι).obj L))
        (show ι ⁻¹ᵁ V' ≤ ι ⁻¹ᵁ V from fun _ hz => h hz) (pbSec L ι V μ) := hnat
  rw [h2]
  exact Stacks.ModuleStalk.germ_res _ _ hx _

end ZSide

section Main

open KLOS.Lsim.CiR

variable {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X]
  (L : X.Modules) [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 L]
  {Z : Scheme.{u}} [IsIntegral Z] [IsLocallyNoetherian Z] [IsNormal Z] (ι : Z ⟶ X)
  [IsClosedImmersion ι]

theorem exists_section_restrictDiv (H : Div X) (hH : HasDivClass L H)
    (hξ : ι (genericPoint Z) ∉ H.supp) :
    ∃ (t : MeromorphicSection Z.sheaf ((Scheme.Modules.pullback ι).obj L))
      (ht : IsRegularMeromorphicSection Z.sheaf ((Scheme.Modules.pullback ι).obj L) t),
      ∀ w : CodimOne Z, (∃ g, IsLocEq ι H w.1 g) ∧
        orderOfVanishingMeromorphic Z ((Scheme.Modules.pullback ι).obj L) t ht
          (codimOneEquivPrimeDivisor Z w) = restrictDiv ι H w := by
  obtain ⟨W, hW, hcl⟩ := hH
  obtain ⟨v, hv0, hv⟩ := exists_goodGenericValue L W hcl
  have hv' : ∀ (V : X.Opens) (μ : (LM L).obj (op V)), IsTrivSec L V μ → ∀ (y : CodimOne X)
      (hy : y.1 ∈ V) (a : X.functionField),
      v = a • Stacks.ModuleStalk.germ (LM L) V (genericPoint X)
        (mem_of_specializes (genericPoint_specializes _) hy) μ →
      X.ord a y.1 = H y := by
    intro V μ hμ y hy a ha
    have hy' : (codimOneEquivPrimeDivisor X y).genericPoint ∈ V := by
      rw [genericPoint_codimOneEquivPrimeDivisor]; exact hy
    have := hv V μ hμ (codimOneEquivPrimeDivisor X y) hy' a ha
    rw [genericPoint_codimOneEquivPrimeDivisor, hW y] at this
    exact this
  clear hv
  set ξ : X := ι (genericPoint Z) with hξdef
  obtain ⟨V0, hξ0, μ0, hμ0⟩ := exists_isTrivSec L ξ
  have hηX0 : genericPoint X ∈ V0 := mem_of_specializes (genericPoint_specializes ξ) hξ0
  obtain ⟨a0, ha0⟩ := (hμ0.bijective_germ _ hηX0).2 v
  have ha0' : v = a0 • Stacks.ModuleStalk.germ (LM L) V0 (genericPoint X) hηX0 μ0 := ha0.symm
  have ha0ne : a0 ≠ 0 := fun h => hv0 (by rw [ha0', h]; exact zero_smul _ _)
  obtain ⟨g, hg, hgf⟩ : ∃ g : X.presheaf.stalk ξ, IsUnit g ∧ stalkToFunctionField ξ g = a0 := by
    refine exists_unit_of_orders ι H hξ (genericPoint Z) a0 ha0ne fun y hy => ?_
    exact hv' V0 μ0 hμ0 y (mem_of_specializes (specializes_iff_mem_closure.2 hy) hξ0) a0 ha0'
  have hηZ0 : genericPoint Z ∈ ι ⁻¹ᵁ V0 := hξ0
  set N := (Scheme.Modules.pullback ι).obj L with hN
  set G0 := Stacks.ModuleStalk.germ (LM N) (ι ⁻¹ᵁ V0) (genericPoint Z) hηZ0 (pbSec L ι V0 μ0)
    with hG0
  set τ : N.presheaf.stalk (genericPoint Z) := (ι.stalkMap (genericPoint Z)).hom g • G0 with hτ
  have hspecG0 : Submodule.span (Z.presheaf.stalk (genericPoint Z)) {G0} = ⊤ := by
    refine eq_top_iff.2 fun n _ => Submodule.mem_span_singleton.2 ?_
    exact (hμ0.pb_bijective_germ ι (genericPoint Z) hξ0).2 n
  have hτspan : Submodule.span (Z.presheaf.stalk (genericPoint Z)) {τ} = ⊤ := by
    rw [hτ]
    exact (Submodule.span_singleton_smul_eq (hg.map (ι.stalkMap (genericPoint Z)).hom) G0).trans
      hspecG0
  haveI : N.IsQuasicoherent := isQuasicoherent_of_isInvertible N
  have ht := isRegularMeromorphicSection_of_span_eq_top_genericPoint Z N hτspan
  suffices key : ∀ P : PrimeDivisor Z, (∃ g, IsLocEq ι H ((codimOneEquivPrimeDivisor Z).symm P).1 g) ∧
      orderOfVanishingMeromorphic Z N
      (meromorphicSectionOfGenericStalk Z N τ) ht P =
        restrictDiv ι H ((codimOneEquivPrimeDivisor Z).symm P) from
    ⟨_, ht, fun w => by simpa using key (codimOneEquivPrimeDivisor Z w)⟩
  intro P
  set w : CodimOne Z := (codimOneEquivPrimeDivisor Z).symm P with hwdef
  have hwP : w.1 = P.genericPoint := rfl
  obtain ⟨Vw, hxw, μw, hμw⟩ := exists_isTrivSec L (ι w.1)
  have hξw : ξ ∈ Vw := mem_of_specializes (ξ_specializes ι w.1) hxw
  have hηXw : genericPoint X ∈ Vw := mem_of_specializes (genericPoint_specializes ξ) hξw
  obtain ⟨aw, haw⟩ := (hμw.bijective_germ _ hηXw).2 v
  have haw' : v = aw • Stacks.ModuleStalk.germ (LM L) Vw (genericPoint X) hηXw μw := haw.symm
  have hawne : aw ≠ 0 := fun h => hv0 (by rw [haw', h]; exact zero_smul _ _)
  obtain ⟨gw, hgw, hgwf⟩ : ∃ g : X.presheaf.stalk ξ, IsUnit g ∧ stalkToFunctionField ξ g = aw := by
    refine exists_unit_of_orders ι H hξ w.1 aw hawne fun y hy => ?_
    exact hv' Vw μw hμw y (mem_of_specializes (specializes_iff_mem_closure.2 hy) hxw) aw haw'
  have hloc : IsLocEq ι H w.1 gw := ⟨hgw, fun y hy => by
    rw [hgwf]
    exact hv' Vw μw hμw y (mem_of_specializes (specializes_iff_mem_closure.2 hy) hxw) aw haw'⟩
  refine ⟨⟨gw, hloc⟩, ?_⟩
  rw [restrictDiv_eq ι H w hloc]
  -- compare the two trivializations on `V0 ⊓ Vw`
  have hξ' : ξ ∈ V0 ⊓ Vw := ⟨hξ0, hξw⟩
  have hη' : genericPoint X ∈ V0 ⊓ Vw := ⟨hηX0, hηXw⟩
  obtain ⟨c, hc⟩ := (hμ0 (V0 ⊓ Vw) inf_le_left).2
    (Stacks.ModuleStalk.res (LM L) (inf_le_right : V0 ⊓ Vw ≤ Vw) μw)
  have hc' : c • Stacks.ModuleStalk.res (LM L) (inf_le_left : V0 ⊓ Vw ≤ V0) μ0 =
      Stacks.ModuleStalk.res (LM L) (inf_le_right : V0 ⊓ Vw ≤ Vw) μw := hc
  have hgermX : Stacks.ModuleStalk.germ (LM L) Vw (genericPoint X) hηXw μw =
      X.presheaf.germ (V0 ⊓ Vw) (genericPoint X) hη' c •
        Stacks.ModuleStalk.germ (LM L) V0 (genericPoint X) hηX0 μ0 := by
    rw [← Stacks.ModuleStalk.germ_res (LM L) (inf_le_right : V0 ⊓ Vw ≤ Vw) hη' μw, ← hc',
      Stacks.ModuleStalk.presheafGerm_smul, Stacks.ModuleStalk.germ_res]
  have ha0w : a0 = aw * X.presheaf.germ (V0 ⊓ Vw) (genericPoint X) hη' c := by
    refine (hμ0.bijective_germ _ hηX0).1 ?_
    show a0 • _ = (aw * _) • _
    rw [mul_smul, ← hgermX, ← haw', ← ha0']
  set u : X.presheaf.stalk ξ := X.presheaf.germ (V0 ⊓ Vw) ξ hξ' c with hu
  have hstfu : stalkToFunctionField ξ u =
      X.presheaf.germ (V0 ⊓ Vw) (genericPoint X) hη' c := by
    exact TopCat.Presheaf.germ_stalkSpecializes_apply X.presheaf hξ' (genericPoint_specializes ξ) c
  have hgg : g = gw * u := by
    refine stf_injective ξ ?_
    rw [map_mul, hgf, hgwf, hstfu, ha0w]
  -- the pulled back sections
  have hxw' : w.1 ∈ ι ⁻¹ᵁ Vw := hxw
  have hηZw : genericPoint Z ∈ ι ⁻¹ᵁ Vw := hξw
  set Gw := Stacks.ModuleStalk.germ (LM N) (ι ⁻¹ᵁ Vw) (genericPoint Z) hηZw (pbSec L ι Vw μw)
    with hGw
  have hGwG0 : Gw = (ι.stalkMap (genericPoint Z)).hom u • G0 := by
    have h1 := pb_germ_res L ι (inf_le_right : V0 ⊓ Vw ≤ Vw) μw (genericPoint Z) hξ'
    have h2 := pb_germ_res L ι (inf_le_left : V0 ⊓ Vw ≤ V0) μ0 (genericPoint Z) hξ'
    have h3 := pb_germ_smul L ι (V0 ⊓ Vw)
      (Stacks.ModuleStalk.res (LM L) (inf_le_left : V0 ⊓ Vw ≤ V0) μ0) c (genericPoint Z) hξ'
    rw [hc'] at h3
    rw [hGw, ← h1, h3, h2]
  have hτGw : τ = (ι.stalkMap (genericPoint Z)).hom gw • Gw := by
    rw [hτ, hGwG0, hgg, map_mul, mul_smul]
  set m := Stacks.ModuleStalk.germ (LM N) (ι ⁻¹ᵁ Vw) w.1 hxw' (pbSec L ι Vw μw) with hm
  have hmspan : Submodule.span (Z.presheaf.stalk w.1) {m} = ⊤ := by
    refine eq_top_iff.2 fun n _ => Submodule.mem_span_singleton.2 ?_
    exact (hμw.pb_bijective_germ ι w.1 hxw).2 n
  have hspec : N.presheaf.stalkSpecializes ((genericPoint_spec Z).specializes trivial) m = Gw :=
    TopCat.Presheaf.germ_stalkSpecializes_apply (LM N).presheaf hxw' _ _
  have hgv : meromorphicGenericValue Z N (meromorphicSectionOfGenericStalk Z N τ) = τ := by
    rw [← meromorphicSectionOfConstantGenericStalk_eq_meromorphicSectionOfGenericStalk]
    exact meromorphicGenericValue_meromorphicSectionOfConstantGenericStalk Z N τ
  have := ord_eq_of_genericValue_eq N (meromorphicSectionOfGenericStalk Z N τ) ht P m hmspan
    ((ι.stalkMap (genericPoint Z)).hom gw) (by rw [hgv]; exact hτGw.trans (congrArg _ hspec.symm))
  exact this

theorem restrictDiv_zsmul (H : Div X) (w : CodimOne Z) (hl : ∃ g, IsLocEq ι H w.1 g) (a : ℤ) :
    restrictDiv ι (a • H) w = a * restrictDiv ι H w := by
  obtain ⟨g, hg⟩ := hl
  rw [restrictDiv_eq ι H w hg]
  obtain ⟨n, rfl | rfl⟩ := Int.eq_nat_or_neg a
  · have h1 := hg.pow ι n
    rw [natCast_zsmul, restrictDiv_eq ι _ w h1, vz_pow ι w hg.1]
  · obtain ⟨u, rfl⟩ := hg.1
    have h1 := (hg.pow ι n)
    have h2 : IsLocEq ι (n • H) w.1 ((u ^ n : (X.presheaf.stalk (ι (genericPoint Z)))ˣ) :
        X.presheaf.stalk (ι (genericPoint Z))) := by
      simpa using h1
    have h3 := h2.inv ι
    rw [neg_zsmul, natCast_zsmul, restrictDiv_eq ι _ w h3, vz_inv ι w, Units.val_pow_eq_pow_val,
      vz_pow ι w u.isUnit]
    push_cast
    ring

theorem weilClass_tensorPower_restrict_eq_zero_aux (H : Div X) (hH : HasDivClass L H)
    (hξ : ι (genericPoint Z) ∉ H.supp) (a : ℤ)
    (h : IsPrincipal Z (restrictDiv ι (a • H))) :
    weilDivisorClassOfInvertibleSheaf Z
      (Stacks.SheafOfModules.Invertible.tensorPower Z.presheaf Z.ringCatSheaf.2
        ((Scheme.Modules.pullback ι).obj L) (a.natAbs : ℤ)) = 0 := by
  obtain ⟨t, ht, hord⟩ := exists_section_restrictDiv L ι H hH hξ
  set Wt := weilDivisorOfMeromorphicSection Z ((Scheme.Modules.pullback ι).obj L) t ht
    with hWt
  have hcl : weilDivisorClassOfInvertibleSheaf Z ((Scheme.Modules.pullback ι).obj L) =
      (Wt : weilDivisorClassGroup Z) :=
    weilDivisorClassOfInvertibleSheaf_eq Z _ t ht
  have hD : ((a • Wt : WeilDivisor Z) : weilDivisorClassGroup Z) = 0 := by
    rw [← isPrincipal_iff_class_eq_zero]
    obtain ⟨f, hf0, hf⟩ := h
    refine ⟨f, hf0, fun w => ?_⟩
    rw [hf w, restrictDiv_zsmul ι H w (hord w).1 a, ← (hord w).2]
    simp [hWt]
  have hD' : a • (Wt : weilDivisorClassGroup Z) = 0 := by
    rw [← QuotientAddGroup.mk_zsmul]; exact hD
  rw [weilDivisorClassOfInvertibleSheaf_tensorPower ((Scheme.Modules.pullback ι).obj L) a.natAbs, hcl]
  rcases Int.natAbs_eq a with h1 | h1
  · rw [h1] at hD'
    simpa using hD'
  · rw [h1] at hD'
    simpa using hD'

end Main

end BridgeInfra


variable {X : Scheme.{u}} {k : Type u} [Field k]

section B3

variable {L : X.Modules} [SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property L]
  [Stacks.Ample.IsInvertibleModule X L] {f : X ⟶ Spec (.of k)}

/-- **Bridge 1 (restriction of Weil divisors vs. restriction of sheaves).**  If `H` is a Weil
divisor with `O_X(H) ≅ L` in `Cl(X)` (so `H` is Cartier, with local equations given by a rational
section of `L`), `Z ⊆ X` is a closed integral subscheme with `ι(η_Z) ∉ supp H`, and the
restriction `(a H)|_Z` (as computed by `restrictDiv` from local equations) is principal on `Z`,
then the Weil class of `(ι^* L)^{⊗ |a|}` in `Cl(Z)` vanishes: the Weil divisor of the rational
section `s|_Z` of `ι^* L` is exactly `restrictDiv ι H` (both are computed by `ord_w` of a local
equation), whence `a • [ι^* L] = 0`.  Normality of `X` and `Z` is needed: `restrictDiv` has the
junk value `0` when no local equation exists, which can only be excluded on normal `X`. -/
theorem weilClass_tensorPower_restrict_eq_zero [IsIntegral X] [IsLocallyNoetherian X]
    (hXn : IsNormalScheme X) (H : Div X) (hH : HasDivClass L H)
    {Z : Scheme.{u}} (ι : Z ⟶ X) [IsClosedImmersion ι] [IsIntegral Z] [IsLocallyNoetherian Z]
    (hZn : IsNormalScheme Z)
    (hξ : ι (genericPoint Z) ∉ H.supp) (a : ℤ)
    (h : IsPrincipal Z (restrictDiv ι (a • H)))
    :
    weilDivisorClassOfInvertibleSheaf Z
      (Stacks.SheafOfModules.Invertible.tensorPower Z.presheaf Z.ringCatSheaf.2
        ((Scheme.Modules.pullback ι).obj L) (a.natAbs : ℤ)) = 0 := by
  haveI : IsNormal X := isNormal_of_isNormalScheme hXn
  haveI : IsNormal Z := isNormal_of_isNormalScheme hZn
  exact weilClass_tensorPower_restrict_eq_zero_aux L ι H hH hξ a h

/-- **Bridge 2 (Weil-trivial invertible sheaves have vanishing top self-intersection).**  Let `Z`
be a proper integral scheme over `k` of dimension `d ≥ 1` and `M` an invertible sheaf with trivial
Weil divisor class (`M ≅ O(Δ)` with `Δ = div s` a principal Weil divisor, i.e. `Δ = ν_* ...`).
Then `(M^d · Z) = 0`: writing `div(s) = D₊ - D₋` with `D± ≥ 0` Cartier divisors with equal
cycles `[D₊] = [D₋]` (Weil-trivial), `(M^d · Z) = (M^{d-1} · D₊) - (M^{d-1} · D₋) = 0`
(Stacks 0BEL/0BEM, intersection numbers depend only on the cycle). -/
theorem selfIntersectionNumber_eq_zero_of_weilClass_eq_zero {Z : Scheme.{u}}
    [IsIntegral Z] [IsLocallyNoetherian Z] (hZn : IsNormalScheme Z) (p : Z ⟶ Spec (.of k))
    [IsProper p] (d : ℕ)
    (hd : 1 ≤ d) (hdim : topologicalKrullDim Z = (d : WithBot ℕ∞)) (M : Z.Modules)
    [SheafOfModules.IsInvertible Z.presheaf Z.ringCatSheaf.2 M]
    (h : weilDivisorClassOfInvertibleSheaf Z M = 0) :
    selfIntersectionNumber k p (𝟙 Z) d hdim.le M = 0 := by
  haveI : IsNormal Z := isNormal_of_isNormalScheme hZn
  haveI : SheafOfModules.IsInvertible Z.sheaf.obj Z.ringCatSheaf.property M := inferInstance
  obtain ⟨e⟩ := nonempty_iso_unit_of_weilDivisorClassOfInvertibleSheaf_eq_zero Z M h
  have e' : M ≅ (Stacks.SheafOfModules.Invertible.tensorPower Z.presheaf Z.ringCatSheaf.2 M
      (0 : ℕ) : Z.Modules) := e
  have h1 := selfIntersectionNumber_eq_of_iso k p (𝟙 Z) d hdim.le M _ e'
  have h2 := selfIntersectionNumber_tensorPower k p (𝟙 Z) d hdim.le M 0
  rw [h1]
  simpa [Nat.pos_iff_ne_zero.mp hd] using h2

/-- **(b3) Ampleness kills the multiple of `H`.**  If `Z ⊆ X` is a projective integral subscheme of
positive dimension and `L` is ample with `H ∼ L`, then `a H|_Z` principal on `Z` forces `a = 0`
(its degree on a curve in `Z` is `a · deg L|_curve`). -/
theorem eq_zero_of_isPrincipal_restrict_smul' [IsIntegral X] [IsLocallyNoetherian X]
    (hXn : IsNormalScheme X) (hL : Scheme.Modules.IsAmple X L) (H : Div X) (hH : HasDivClass L H)
    {Z : Scheme.{u}} (ι : Z ⟶ X) [IsClosedImmersion ι] [IsIntegral Z] [IsLocallyNoetherian Z]
    (hZn : IsNormalScheme Z) (hZ : 1 ≤ topologicalKrullDim Z) (hproj : IsProper (ι ≫ f))
    (hξ : ι (genericPoint Z) ∉ H.supp) (a : ℤ)
    (h : IsPrincipal Z (restrictDiv ι (a • H))) : a = 0 := by
  by_contra ha
  set N : Z.Modules := (Scheme.Modules.pullback ι).obj L with hN
  have hamp : Scheme.Modules.IsAmple Z N :=
    Scheme.Modules.isAmple_pullback_of_isClosedImmersion ι L hL
  haveI : IsProper (ι ≫ f) := hproj
  haveI : LocallyOfFiniteType (ι ≫ f) := inferInstance
  have hlt := topologicalKrullDim_lt_top_of_isIntegral k (ι ≫ f) (𝟙 Z)
  obtain ⟨d, hd⟩ : ∃ d : ℕ, topologicalKrullDim Z = (d : WithBot ℕ∞) := by
    generalize topologicalKrullDim Z = x at hZ hlt
    induction x using WithBot.recBotCoe with
    | bot => exact absurd hZ (by simp)
    | coe e =>
      induction e using ENat.recTopCoe with
      | top => exact absurd hlt (by simp)
      | coe n => exact ⟨n, rfl⟩
  have hd1 : 1 ≤ d := by
    rw [hd] at hZ
    exact_mod_cast hZ
  have hpos := selfIntersectionNumber_pos k (ι ≫ f) (𝟙 Z) d hd N hamp
  have hn : (a.natAbs : ℤ) ≠ 0 := by simpa using ha
  have hpow := selfIntersectionNumber_tensorPower k (ι ≫ f) (𝟙 Z) d hd.le N a.natAbs
  have hzero := selfIntersectionNumber_eq_zero_of_weilClass_eq_zero (k := k) hZn (ι ≫ f) d hd1 hd
    (Stacks.SheafOfModules.Invertible.tensorPower Z.presheaf Z.ringCatSheaf.2 N (a.natAbs : ℤ))
    (weilClass_tensorPower_restrict_eq_zero hXn H hH ι hZn hξ a h)
  rw [hzero] at hpow
  have : (0 : ℤ) < (a.natAbs : ℤ) ^ d * selfIntersectionNumber k (ι ≫ f) (𝟙 Z) d hd.le N :=
    mul_pos (pow_pos (by positivity) _) hpos
  omega

end B3

end KLOS.Ji

end
