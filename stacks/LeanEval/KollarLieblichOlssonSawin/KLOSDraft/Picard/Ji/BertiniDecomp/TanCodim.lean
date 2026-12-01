module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.Ji.BertiniDecomp.Setup
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.Ji.BertiniDecomp.TanJet
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.Ji.BertiniDecomp.VeroneseSep

set_option maxSynthPendingDepth 3

/-!
# The tangent subsystem has codimension `≥ n + 1` (Ji Lemma 2.12/2.13)

For a regular closed point `x` of an `n`-dimensional `X` and `V ⊇ Veronese`, the evaluation
`V → L_x / 𝔪ₓ² L_x` (`L = L₀^d`) is surjective onto a space of dimension `n + 1`, with kernel
`V ⊓ tanSub`.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Stacks.Ample KLOS.Bertini

universe u

namespace KLOS.Ji

open Stacks.ImmersionEvaluationSurjective Stacks.ModuleStalk

section Generator

variable {X : Scheme.{u}}

/-- In the stalk of an invertible module, an element outside `𝔪ₓ · Lₓ` generates. -/
theorem exists_smul_eq_of_notMem_maximalSmul (M : X.Modules) [IsInvertibleModule X M] (x : X)
    (a : TopCat.Presheaf.stalk (C := Ab.{u}) M.presheaf x)
    (ha : a ∉ Stacks.ModuleStalk.maximalSmul M x)
    (w : TopCat.Presheaf.stalk (C := Ab.{u}) M.presheaf x) :
    ∃ r : X.presheaf.stalk x, r • a = w := by
  obtain ⟨V, hxV, ⟨t⟩⟩ := Stacks.SectionProduct.exists_trivialization_at M x
  let e := Stacks.StalkJet.stalkEquiv t hxV
  obtain ⟨b, rfl⟩ := e.surjective a
  obtain ⟨c, rfl⟩ := e.surjective w
  have hb : b ∉ IsLocalRing.maximalIdeal (X.presheaf.stalk x) := by
    intro hb
    apply ha
    have h1 : b ∈ IsLocalRing.maximalIdeal (X.presheaf.stalk x) •
        (⊤ : Submodule (X.presheaf.stalk x) (X.presheaf.stalk x)) := by
      simpa using Submodule.smul_mem_smul hb (Submodule.mem_top (x := (1 : X.presheaf.stalk x)))
    have h2 := Submodule.mem_map_of_mem (f := e.toLinearMap) h1
    rw [Stacks.StalkJet.map_stalkEquiv_smul_top] at h2
    exact h2
  have hu : IsUnit b := by simpa using hb
  obtain ⟨u, rfl⟩ := hu
  refine ⟨c * ↑u⁻¹, ?_⟩
  rw [← map_smul]
  congr 1
  rw [smul_eq_mul, mul_assoc, Units.inv_mul, mul_one]

end Generator

section Eval

variable {X : Scheme.{u}} {k : Type u} [Field k] {f : X ⟶ Spec (.of k)}
  {L : X.Modules} [IsInvertibleModule X L]

/-- The evaluation `Γ(X, L) → L_x / 𝔪ₓ² L_x` as a `k`-linear map. -/
def evalAll (f : X ⟶ Spec (.of k)) (L : X.Modules) (x : X) :
    Stacks.Bertini.globalSections k f L →ₗ[k] evalQuotient f L x where
  toFun v := evalQuotientMk f x ((L.presheaf.Γgerm x).hom (v : Γ(L, ⊤)))
  map_add' a b := by
    have : (L.presheaf.Γgerm x).hom ((a + b : Stacks.Bertini.globalSections k f L) :
        Γ(L, ⊤)) = (L.presheaf.Γgerm x).hom (a : Γ(L, ⊤)) +
          (L.presheaf.Γgerm x).hom (b : Γ(L, ⊤)) := map_add _ _ _
    rw [this]; rfl
  map_smul' c v := by
    have : (L.presheaf.Γgerm x).hom ((c • v : Stacks.Bertini.globalSections k f L) :
        Γ(L, ⊤)) = baseGerm f x c • (L.presheaf.Γgerm x).hom (v : Γ(L, ⊤)) :=
      Stacks.ModuleStalk.Γgerm_smul L x _ _
    rw [this]; rfl

theorem mem_ker_evalAll (x : X) (v : Stacks.Bertini.globalSections k f L) :
    v ∈ LinearMap.ker (evalAll f L x) ↔ v ∈ tanSub f L x :=
  Submodule.Quotient.mk_eq_zero _

/-- If the evaluation restricted to `V` is surjective, the kernel `V ⊓ tanSub` has codimension
`dim (L_x/𝔪ₓ²L_x)`. -/
theorem finrank_inf_tanSub_add_le (V : KLOS.Bertini.LinSys f L) [FiniteDimensional k V] (x : X)
    (hs : Function.Surjective ((evalAll f L x).domRestrict V)) :
    Module.finrank k (V ⊓ tanSub f L x : KLOS.Bertini.LinSys f L) + Module.finrank k (evalQuotient f L x) ≤
      Module.finrank k V := by
  have h := LinearMap.finrank_range_add_finrank_ker ((evalAll f L x).domRestrict V)
  rw [LinearMap.range_eq_top.mpr hs, finrank_top] at h
  have hker : LinearMap.ker ((evalAll f L x).domRestrict V) =
      Submodule.comap V.subtype (V ⊓ tanSub f L x) := by
    ext v
    simp [LinearMap.mem_ker, ← mem_ker_evalAll (f := f) x]
  have e := (Submodule.comapSubtypeEquivOfLe (inf_le_left : V ⊓ tanSub f L x ≤ V)).finrank_eq
  rw [← hker] at e
  omega

open KLOS.LeanEvalDefs in
/-- The target of the evaluation at a regular closed point of an `n`-dimensional integral scheme
has dimension `n + 1`. -/
theorem finrank_evalQuotient_eq_succ [IsAlgClosed k] [IsIntegral X] [LocallyOfFiniteType f]
    {n : ℕ} (hdim : topologicalKrullDim X = (n : WithBot ℕ∞)) {x : X}
    (hx : IsClosed ({x} : Set X)) (hr : KLOS.IsRegPt x) :
    Module.finrank k (evalQuotient f L x) = n + 1 := by
  rw [Stacks.StalkJet.finrank_evalQuotient_eq_finrank_jetQuotient L f x]
  have hcoh : ringKrullDim (X.presheaf.stalk x) = (n : WithBot ℕ∞) := by
    have h1 := topologicalKrullDim_eq_topologicalKrullDimAt_of_irreducible k X f x
    have h2 := topologicalKrullDimAt_eq_krullDimOfRing_stalk k X f x hx
    rw [← h2, ← h1, hdim]
  letI : Module k (Stacks.StalkJet.jetQuotient X x) := Module.compHom _ (baseGerm f x)
  letI : Algebra k (X.presheaf.stalk x) := (baseGerm f x).toAlgebra
  have : IsScalarTower k (X.presheaf.stalk x) (Stacks.StalkJet.jetQuotient X x) :=
    ⟨fun c r m => mul_smul (baseGerm f x c) r m⟩
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  have : IsRegularLocalRing (X.presheaf.stalk x) := hr
  have hbij : Function.Bijective (algebraMap k (IsLocalRing.ResidueField (X.presheaf.stalk x))) :=
    AlgebraicGeometry.bijective_algebraMap_residueField_of_isClosed f x hx
  have e : Stacks.StalkJet.jetQuotient X x ≃ₗ[X.presheaf.stalk x]
      (X.presheaf.stalk x ⧸ IsLocalRing.maximalIdeal (X.presheaf.stalk x) ^ 2) :=
    Submodule.quotEquivOfEq _ _ (by simp)
  rw [(e.restrictScalars k).finrank_eq,
    Tan.finrank_quotient_maximalIdeal_sq_of_regular hbij n hcoh, add_comm]

end Eval


section Surj

attribute [local instance] Stacks.SheafOfModules.monoidalCategoryPresheafOfModules
  Stacks.SheafOfModules.symmetricCategoryPresheafOfModules
  Stacks.SheafInternalHom.isMonoidal_localIso
  Stacks.SheafInternalHom.isLocalization_sheafify Stacks.SheafInternalHom.monoidalCategory
  Stacks.SheafInternalHom.sheafifyMonoidal Stacks.SheafInternalHom.braidedCategory
  Stacks.SheafInternalHom.schemeMonoidalCategory
  Stacks.SectionRingGeometric.schemeBraidedCategory
  Stacks.SectionRingGeometric.schemePreadditive
  Stacks.SectionRingGeometric.schemeTensorRightAdditive

variable {X : Scheme.{u}} {k : Type u} [Field k] {f : X ⟶ Spec (.of k)}
  {L₀ : X.Modules} [IsInvertibleModule X L₀]

/-- **Jet surjectivity.**  If `V ⊇ Veronese`, `k` is algebraically closed and `x` a closed point,
the evaluation `V → L_x / 𝔪ₓ² L_x` (`L = L₀^d`, `d ≥ 2`) is surjective: a monomial `t` of degree
`d - 1` nonvanishing at `x` times sections of `L₀` gives the 1-jets of `L₀`
(`surjective_evalQuotient_of_isClosed`). -/
theorem ContainsVeronese.surjective_evalAll [IsAlgClosed k] [LocallyOfFiniteType f] {d : ℕ}
    {V : KLOS.Bertini.LinSys f (tensorPowModule X L₀ (d : ℤ))}
    (h : ContainsVeronese f L₀ d V) (hd : 2 ≤ d) {x : X} (hx : IsClosed ({x} : Set X)) :
    Function.Surjective ((evalAll f (tensorPowModule X L₀ (d : ℤ)) x).domRestrict V) := by
  obtain ⟨N, s, hs, hci, hV⟩ := h
  obtain ⟨i, hi⟩ := Stacks.ProjectiveFromSections.exists_mem_nvCover_of_generatesStalks s hs x
  obtain ⟨e, rfl⟩ : ∃ e, d = e + 1 := ⟨d - 1, by omega⟩
  obtain ⟨t, ht, hxt⟩ := exists_monomial_nonvanishing s i x hi e (by omega)
  have pf : (e : ℤ) + 1 = ((e + 1 : ℕ) : ℤ) := by push_cast; rfl
  let Q : L₀ ⟶ tensorPowModule X L₀ ((e + 1 : ℕ) : ℤ) :=
    (tensorPowModuleOneIso X L₀).inv ≫
      (Stacks.TensorSectionNonvanishing.mulLeft
        (Stacks.ProductFamilyTwist.unitOfSection (tensorPowModule X L₀ (e : ℤ)) t)
        (tensorPowModule X L₀ 1)) ≫ (Stacks.AmpleEventualGeneration.tensorPowAdd pf).hom
  have hQ : ∀ v : Γ(L₀, ⊤), Q.app ⊤ v =
      mulSec (a := (e : ℤ)) (b := 1) (c := ((e + 1 : ℕ) : ℤ)) pf t
        ((tensorPowModuleOneIso X L₀).inv.app ⊤ v) := by
    intro v
    rw [mulSec_eq_app]
    rfl
  let G := Stacks.ModuleStalk.map Q x
  have hG : ∀ v : Γ(L₀, ⊤), G ((L₀.presheaf.Γgerm x).hom v) =
      ((tensorPowModule X L₀ ((e + 1 : ℕ) : ℤ)).presheaf.Γgerm x).hom (Q.app ⊤ v) :=
    fun v => Stacks.ModuleStalk.mapFun_Γgerm Q x v
  have ha₀ : ((tensorPowModule X L₀ ((e + 1 : ℕ) : ℤ)).presheaf.Γgerm x).hom (Q.app ⊤ (s i)) ∉
      Stacks.ModuleStalk.maximalSmul (tensorPowModule X L₀ ((e + 1 : ℕ) : ℤ)) x := by
    rw [hQ, ← Stacks.Ample.mem_nonvanishingLocus_iff, nonvanishingLocus_mulSec_one]
    exact ⟨hxt, hi⟩
  have hmap : ∀ z ∈ maximalSqSmul L₀ x, G z ∈ maximalSqSmul (tensorPowModule X L₀ ((e + 1 : ℕ) : ℤ)) x := by
    intro z hz
    have := Submodule.mem_map_of_mem (f := G) hz
    rw [maximalSqSmul, Submodule.map_smul''] at this
    exact Submodule.smul_mono le_rfl le_top this
  have himm : IsImmersion (toProjectiveSpaceOfModule (Pi.basisFun k (Fin (N + 1))) s hs f) := by
    haveI := hci
    unfold toProjectiveSpaceOfModule
    infer_instance
  have hsurj := Stacks.ImmersionEvaluationSurjective.surjective_evalQuotient_of_isClosed
    s hs f (Pi.basisFun k (Fin (N + 1))) hx
  intro q
  obtain ⟨w, rfl⟩ := Submodule.Quotient.mk_surjective (maximalSqSmul
    (tensorPowModule X L₀ ((e + 1 : ℕ) : ℤ)) x) q
  obtain ⟨r, hr⟩ := exists_smul_eq_of_notMem_maximalSmul _ x _ ha₀ w
  obtain ⟨c, hc⟩ := hsurj (Submodule.Quotient.mk (r • (L₀.presheaf.Γgerm x).hom (s i)))
  let sg : Fin (N + 1) → Stacks.Bertini.globalSections k f (tensorPowModule X L₀ ((e + 1 : ℕ) : ℤ)) :=
    fun j => (Q.app ⊤ (s j) : Γ(tensorPowModule X L₀ ((e + 1 : ℕ) : ℤ), ⊤))
  have hsgV : ∀ j, sg j ∈ V := by
    intro j
    show Q.app ⊤ (s j) ∈ V
    rw [hQ]
    exact hV (Submodule.subset_span ⟨_, IsMonomial.mul ht j, rfl⟩)
  refine ⟨⟨∑ j, c j • sg j, Submodule.sum_mem _ fun j _ => V.smul_mem _ (hsgV j)⟩, ?_⟩
  have hΓ : (evalAll f (tensorPowModule X L₀ ((e + 1 : ℕ) : ℤ)) x) (∑ j, c j • sg j) =
      evalQuotientMk f x (G (∑ j, baseGerm f x (c j) • (L₀.presheaf.Γgerm x).hom (s j))) := by
    have hmk : ∀ z : TopCat.Presheaf.stalk (C := Ab.{u})
        (tensorPowModule X L₀ ((e + 1 : ℕ) : ℤ)).presheaf x,
        evalQuotientMk f x z =
          Submodule.mkQ (maximalSqSmul (tensorPowModule X L₀ ((e + 1 : ℕ) : ℤ)) x) z :=
      fun _ => rfl
    rw [map_sum, map_sum G, hmk, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul]
    have h1 : (evalAll f (tensorPowModule X L₀ ((e + 1 : ℕ) : ℤ)) x) (sg j) =
        evalQuotientMk f x (G ((L₀.presheaf.Γgerm x).hom (s j))) := by
      rw [hG]; rfl
    rw [h1, map_smul G]
    rfl
  have hw : w = G (r • (L₀.presheaf.Γgerm x).hom (s i)) := by
    rw [map_smul, hG, hr]
  have hmem := hmap _ ((Submodule.Quotient.eq _).1 hc)
  show (evalAll f (tensorPowModule X L₀ ((e + 1 : ℕ) : ℤ)) x) (∑ j, c j • sg j) = _
  rw [hΓ]
  refine (Submodule.Quotient.eq _).2 ?_
  have : G (∑ j, baseGerm f x (c j) • (L₀.presheaf.Γgerm x).hom (s j)) - w =
      G (∑ j, baseGerm f x (c j) • (L₀.presheaf.Γgerm x).hom (s j) -
        r • (L₀.presheaf.Γgerm x).hom (s i)) := by
    rw [map_sub, hw]
  rw [this]
  exact hmem

end Surj

end KLOS.Ji

end
