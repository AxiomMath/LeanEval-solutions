module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.Ji.BertiniDecomp.VanSysAux
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.Ji.BertiniDecomp.P2Sections
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.Ji.BertiniDecomp.VeroneseSep
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.Ji.BertiniDecomp.TanJet
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.Ji.BertiniDecomp.TanVeroneseMul
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.Serre.Generic
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.Ji.BertiniDecomp.Tangent
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.ImageDimAmple.Wiring

set_option maxSynthPendingDepth 3

/-!
# Helpers for `tan_ratios_algebraic` (Ji Lemma 2.12, `n = 2`)

* `isAlgebraic_adjoin_of_ratios`: `K(X)` is algebraic over `k[S]` once `S` contains the ratios
  `s_j / s_{i₀}`;
* `isRatio_mulSec_right`: ratios are compatible with multiplication on the *left* by a fixed section.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite Stacks.Ample KLOS.Bertini KLOS.Bertini.Jouanolou
  KLOS.LeanEvalDefs

universe u

namespace KLOS.Ji.Tan

variable {X : Scheme.{u}} {k : Type u} [Field k] {f : X ⟶ Spec (.of k)}

open KLOS.Ji Stacks.ProjectiveFromSections Stacks.ProjectiveSpaceChartRatio
open Stacks.ImmersionEvaluationSurjective

attribute [local instance] Stacks.SheafOfModules.monoidalCategoryPresheafOfModules
  Stacks.SheafOfModules.symmetricCategoryPresheafOfModules
  Stacks.SheafInternalHom.isMonoidal_localIso
  Stacks.SheafInternalHom.isLocalization_sheafify Stacks.SheafInternalHom.monoidalCategory
  Stacks.SheafInternalHom.sheafifyMonoidal Stacks.SheafInternalHom.braidedCategory
  Stacks.SheafInternalHom.schemeMonoidalCategory
  Stacks.SectionRingGeometric.schemeBraidedCategory
  Stacks.SectionRingGeometric.schemePreadditive
  Stacks.SectionRingGeometric.schemeTensorRightAdditive

section Alg

variable {N : ℕ} {L₀ : X.Modules} [IsInvertibleModule X L₀]

/-- If `S ⊆ K(X)` contains all ratios `s_j / s_{i₀}` (for the closed embedding given by `s`) then
`K(X)` is algebraic over `k[S]` (in fact `K(X) = Frac k[S]`). -/
theorem isAlgebraic_adjoin_of_ratios [IsIntegral X] [LocallyOfFiniteType f]
    (s : Fin (N + 1) → Γ(L₀, ⊤)) (hs : GeneratesStalks s)
    (hci : IsClosedImmersion (toProjectiveSpaceOver s hs f)) {i₀ : Fin (N + 1)}
    (hi₀ : genericPoint X ∉ KLOS.Bertini.zeroLocus L₀ (s i₀))
    (S : Set X.functionField)
    (hS : ∀ j τ, IsRatio (L := L₀) (s i₀) (s j) τ → τ ∈ S) :
    letI := KLOS.functionFieldAlgebra f
    Algebra.IsAlgebraic (Algebra.adjoin k S) X.functionField := by
  letI := KLOS.functionFieldAlgebra f
  have hφ : SurjectiveOnStalks (toPolynomialModel s hs f) := by
    have _ : IsClosedImmersion (toProjectiveSpaceOver s hs f) := hci
    unfold toPolynomialModel
    infer_instance
  have hi : genericPoint X ∈ nvCover s i₀ := by
    have := hi₀
    rw [Ratio.mem_zeroLocus_iff, not_not] at this
    exact this
  have hA : ∀ j, IsRatio (L := L₀) (s i₀) (s j)
      (X.presheaf.germ (nvCover s i₀) (genericPoint X) hi (ratio s i₀ j)) := fun j =>
    ⟨nvCover s i₀, hi, ratio s i₀ j, ratio_smul s i₀ j, rfl⟩
  have hbg : baseGerm f (genericPoint X) = algebraMap k X.functionField := rfl
  have hev : ∀ p : MvPolynomial {j : Fin (N + 1) // j ≠ i₀} k,
      MvPolynomial.eval₂Hom (baseGerm f (genericPoint X))
        (fun j => X.presheaf.germ (nvCover s i₀) (genericPoint X) hi (ratio s i₀ j.1)) p ∈
        Algebra.adjoin k S := by
    intro p
    induction p using MvPolynomial.induction_on with
    | C c => rw [MvPolynomial.eval₂Hom_C, hbg]; exact Subalgebra.algebraMap_mem _ c
    | add p q hp hq => rw [map_add]; exact Subalgebra.add_mem _ hp hq
    | mul_X p j hp =>
      rw [map_mul, MvPolynomial.eval₂Hom_X']
      exact Subalgebra.mul_mem _ hp (Algebra.subset_adjoin (hS _ _ (hA j.1)))
  refine ⟨fun κ => ?_⟩
  obtain ⟨p, q, hq, hpq⟩ := KLOS.Gen.exists_frac_of_surjectiveOnStalks s hs f hφ hi κ
  have hq0 := hq.ne_zero
  set P : Algebra.adjoin k S := ⟨_, hev p⟩
  set Q : Algebra.adjoin k S := ⟨_, hev q⟩
  have hQ : Q ≠ 0 := fun h => hq0 (congrArg Subtype.val h)
  refine ⟨Polynomial.C Q * Polynomial.X - Polynomial.C P, ?_, ?_⟩
  · intro h
    have := congrArg (fun r => Polynomial.coeff r 1) h
    simp [Polynomial.coeff_C] at this
    exact hQ this
  · simp only [map_sub, map_mul, Polynomial.aeval_C, Polynomial.aeval_X]
    show (Q : X.functionField) * κ - P = 0
    rw [sub_eq_zero, mul_comm]
    exact hpq

/-- Ratios are compatible with multiplication by a fixed section `u` on the left. -/
theorem isRatio_mulSec_right [IsIntegral X] {a b c : ℤ} (h : a + b = c)
    {u : Γ(tensorPowModule X L₀ a, ⊤)} {v v' : Γ(tensorPowModule X L₀ b, ⊤)}
    {τ : X.functionField}
    (hu : genericPoint X ∉ KLOS.Bertini.zeroLocus (tensorPowModule X L₀ a) u)
    (hv : genericPoint X ∉ KLOS.Bertini.zeroLocus (tensorPowModule X L₀ b) v)
    (hτ : IsRatio (L := tensorPowModule X L₀ b) v v' τ) :
    genericPoint X ∉ KLOS.Bertini.zeroLocus (tensorPowModule X L₀ c) (mulSec h u v) ∧
      IsRatio (L := tensorPowModule X L₀ c) (mulSec h u v) (mulSec h u v') τ := by
  constructor
  · rw [Ratio.mem_zeroLocus_iff, not_not] at hu hv ⊢
    have e : nvOpen (tensorPowModule X L₀ c) (mulSec h u v) =
        nvOpen (tensorPowModule X L₀ a) u ⊓ nvOpen (tensorPowModule X L₀ b) v := by
      haveI := Stacks.TensorSectionNonvanishing.isInvertibleModule_tensorObj
        (tensorPowModule X L₀ a) (tensorPowModule X L₀ b)
      rw [← Stacks.ProductFamilyTwist.nvOpen_prodSection]
      exact TopologicalSpace.Opens.ext
        (Stacks.Ample.nonvanishingLocus_congr (Stacks.AmpleEventualGeneration.tensorPowAdd h) _)
    rw [e]; exact ⟨hu, hv⟩
  · obtain ⟨U, hU, g, e, r⟩ := hτ
    refine ⟨U, hU, g, ?_, r⟩
    set φ := (Stacks.TensorSectionNonvanishing.mulLeft
        (Stacks.ProductFamilyTwist.unitOfSection (tensorPowModule X L₀ a) u)
        (tensorPowModule X L₀ b)) ≫ (Stacks.AmpleEventualGeneration.tensorPowAdd h).hom with hφ
    have hn : ∀ (W : X.Opens) (x : Γ(tensorPowModule X L₀ b, ⊤)),
        resT W (φ.app ⊤ x) = φ.app W (resT W x) := fun W x =>
      (PresheafOfModules.naturality_apply φ.val (homOfLE (le_top : W ≤ ⊤)).op x).symm
    show g • resT U (mulSec h u v) = resT U (mulSec h u v')
    rw [mulSec_eq_app, mulSec_eq_app, hn, hn, ← Scheme.Modules.Hom.app_smul]
    exact congrArg _ e

end Alg

section Jet

variable {L : X.Modules} [IsInvertibleModule X L]

/-- The span of the sections `s_j` inside `Γ(L)` (as a `k`-subspace). -/
def spanSec {N : ℕ} (f : X ⟶ Spec (.of k)) (L : X.Modules) (s : Fin (N + 1) → Γ(L, ⊤)) :
    KLOS.Bertini.LinSys f L :=
  Submodule.span k (Set.range fun j => (show Stacks.Bertini.globalSections k f L from s j))

/-- **Span version of WP6.**  If no nonzero element of `span (s)` has germ in `𝔪ₓ² Lₓ`, then
`dim span (s) = 3` (the evaluation `span (s) → Lₓ/𝔪ₓ²Lₓ` is bijective). -/
theorem finrank_spanSec_eq_three [IsAlgClosed k] [IsIntegral X] [LocallyOfFiniteType f]
    (hdim : topologicalKrullDim X = 2) {N : ℕ} (s : Fin (N + 1) → Γ(L, ⊤))
    (hs : Stacks.ProjectiveFromSections.GeneratesStalks s)
    (hci : IsClosedImmersion (Stacks.ProjectiveFromSections.toProjectiveSpaceOver s hs f))
    {x : X} (hx : IsClosed ({x} : Set X)) (hr : KLOS.IsRegPt x)
    (hcon : ∀ r ∈ spanSec f L s, r ∈ jetSub f L x 2 → r = 0) :
    Module.finrank k (spanSec f L s) = 3 := by
  have h3 := finrank_evalQuotient_eq_three (f := f) (L := L) hdim hx hr
  let b : Module.Basis (Fin (N + 1)) k (Fin (N + 1) → k) := Pi.basisFun k _
  have himm : IsImmersion (toProjectiveSpaceOfModule b s hs f) := by
    haveI := hci
    unfold toProjectiveSpaceOfModule
    infer_instance
  have hsurj := Stacks.ImmersionEvaluationSurjective.surjective_evalQuotient_of_isClosed
    s hs f b hx
  let Φ : Stacks.Bertini.globalSections k f L →ₗ[k]
      Stacks.ImmersionEvaluationSurjective.evalQuotient f L x :=
    { toFun := fun v => Stacks.ImmersionEvaluationSurjective.evalQuotientMk f x
        ((L.presheaf.Γgerm x).hom (v : Γ(L, ⊤)))
      map_add' := fun a b => by
        have : (L.presheaf.Γgerm x).hom ((a + b : Stacks.Bertini.globalSections k f L) :
            Γ(L, ⊤)) = (L.presheaf.Γgerm x).hom (a : Γ(L, ⊤)) +
              (L.presheaf.Γgerm x).hom (b : Γ(L, ⊤)) := map_add _ _ _
        rw [this]; rfl
      map_smul' := fun c v => by
        have : (L.presheaf.Γgerm x).hom ((c • v : Stacks.Bertini.globalSections k f L) :
            Γ(L, ⊤)) = Stacks.ImmersionEvaluationSurjective.baseGerm f x c •
              (L.presheaf.Γgerm x).hom (v : Γ(L, ⊤)) :=
          Stacks.ModuleStalk.Γgerm_smul L x _ _
        rw [this]; rfl }
  have hinj : Function.Injective (Φ.domRestrict (spanSec f L s)) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro v hv
    have hv' : Φ (v : Stacks.Bertini.globalSections k f L) = 0 := hv
    have : (v : Stacks.Bertini.globalSections k f L) ∈ jetSub f L x 2 := by
      show (L.presheaf.Γgerm x).hom ((v : Stacks.Bertini.globalSections k f L) : Γ(L, ⊤)) ∈
        maxPowSmul L x 2
      exact (Submodule.Quotient.mk_eq_zero _).1 hv'
    exact Subtype.ext (hcon v v.2 this)
  have hsj : Function.Surjective (Φ.domRestrict (spanSec f L s)) := by
    intro q
    obtain ⟨c, hc⟩ := hsurj q
    let sg : Fin (N + 1) → Stacks.Bertini.globalSections k f L := fun j => s j
    have hmem : (∑ j, c j • sg j) ∈ spanSec f L s :=
      Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
    refine ⟨⟨∑ j, c j • sg j, hmem⟩, ?_⟩
    show Φ (∑ j, c j • sg j) = q
    rw [← hc]
    have hj : ∀ j, Φ (c j • sg j) = Submodule.Quotient.mk
        (p := Stacks.ImmersionEvaluationSurjective.maximalSqSmul L x)
        (Stacks.ImmersionEvaluationSurjective.baseGerm f x (c j) •
          (L.presheaf.Γgerm x).hom (s j)) := fun j => by
      rw [map_smul]; rfl
    rw [map_sum, Finset.sum_congr rfl (fun j _ => hj j)]
    exact (map_sum (Submodule.mkQ (Stacks.ImmersionEvaluationSurjective.maximalSqSmul L x)) _
      _).symm
  have := (LinearEquiv.ofBijective _ ⟨hinj, hsj⟩).finrank_eq
  rw [h3] at this
  exact this

end Jet

section Seed

variable {L : X.Modules} [IsInvertibleModule X L] {N : ℕ}

open Stacks.ModuleStalk in
/-- Membership in `𝔪ₓⁱ · Nₓ` is transported along an isomorphism of modules. -/
theorem mem_maxPowSmul_mapFun_iff {M N : X.Modules} (e : M ≅ N) (x : X) (i : ℕ)
    (m : TopCat.Presheaf.stalk (C := Ab.{u}) M.presheaf x) :
    mapFun e.hom x m ∈ maxPowSmul N x i ↔ m ∈ maxPowSmul M x i := by
  have h : Submodule.map (equivOfIso e x : TopCat.Presheaf.stalk (C := Ab.{u}) M.presheaf x →ₗ[_] _)
      (maxPowSmul M x i) = maxPowSmul N x i := by
    rw [maxPowSmul, maxPowSmul, Submodule.map_smul'', Submodule.map_top,
      LinearMap.range_eq_top.mpr (equivOfIso e x).surjective]
  rw [← h, Submodule.mem_map_equiv]
  exact Iff.of_eq (congrArg (· ∈ maxPowSmul M x i) ((equivOfIso e x).symm_apply_apply m))

/-- The image in `L^1` of an element of `span (s)` lies in the degree-one Veronese system. -/
theorem oneIso_mem_veronese (s : Fin (N + 1) → Γ(L, ⊤)) {r : Stacks.Bertini.globalSections k f L}
    (hr : r ∈ spanSec f L s) :
    (show Stacks.Bertini.globalSections k f (tensorPowModule X L ((1 : ℕ) : ℤ)) from
      (tensorPowModuleOneIso X L).inv.app ⊤ (r : Γ(L, ⊤))) ∈ KLOS.Ji.Veronese f s 1 := by
  induction hr using Submodule.span_induction with
  | mem r hr =>
    obtain ⟨j, rfl⟩ := hr
    exact Submodule.subset_span ⟨_, KLOS.Ji.IsMonomial.base j, rfl⟩
  | zero =>
    have : (tensorPowModuleOneIso X L).inv.app ⊤ (0 : Γ(L, ⊤)) = 0 := map_zero _
    exact this ▸ Submodule.zero_mem _
  | add x y hx hy ihx ihy =>
    have : (tensorPowModuleOneIso X L).inv.app ⊤ ((x + y : Stacks.Bertini.globalSections k f L) :
        Γ(L, ⊤)) = (tensorPowModuleOneIso X L).inv.app ⊤ (x : Γ(L, ⊤)) +
          (tensorPowModuleOneIso X L).inv.app ⊤ (y : Γ(L, ⊤)) := map_add _ _ _
    exact this ▸ Submodule.add_mem _ ihx ihy
  | smul c x hx ihx =>
    obtain ⟨ρ, hρ⟩ : ∃ ρ : Γ(X, ⊤), ρ = Stacks.Bertini.baseRingHom k f c := ⟨_, rfl⟩
    have : (tensorPowModuleOneIso X L).inv.app ⊤ ((c • x : Stacks.Bertini.globalSections k f L) :
        Γ(L, ⊤)) = ρ • (tensorPowModuleOneIso X L).inv.app ⊤ (x : Γ(L, ⊤)) := by
      subst hρ
      exact Scheme.Modules.Hom.app_smul _ _ _
    subst hρ
    exact this ▸ Submodule.smul_mem _ c ihx

/-- **The P² case.**  If a very ample `L` is given by sections spanning only a 3-dimensional space
on a surface, then `X = ℙ²`, `L = 𝒪(1)` and `h⁰(L) = 3`.
Proof: the closed immersion `X → ℙᴺ` factors through the linear `ℙ² ⊆ ℙᴺ` (the span is
3-dimensional; see `exists_basis_closedImmersion`), `X → ℙ²` is a closed immersion
(`IsClosedImmersion.of_comp`) of an integral surface into `ℙ²`, hence an isomorphism, and
`h⁰(ℙ², 𝒪(1)) = 3`.  (Sorried; subtask of.) -/
theorem finrank_top_eq_three_of_finrank_spanSec [IsAlgClosed k] [IsIntegral X] [IsProper f]
    [LocallyOfFiniteType f] (hdim : topologicalKrullDim X = 2)
    (s : Fin (N + 1) → Γ(L, ⊤)) (hs : Stacks.ProjectiveFromSections.GeneratesStalks s)
    (hci : IsClosedImmersion (Stacks.ProjectiveFromSections.toProjectiveSpaceOver s hs f))
    (h3 : Module.finrank k (spanSec f L s) = 3) :
    Module.finrank k (⊤ : KLOS.Bertini.LinSys f L) = 3 := by
  haveI : Nonempty X := inferInstance
  obtain ⟨r, hr, b, hb, hbci⟩ := exists_basis_closedImmersion_of_sections (f := f) L s hs hci
  have hr2 : r = 2 := by
    have : r + 1 = 3 := hr.trans h3
    omega
  subst hr2
  haveI := hbci
  haveI : IsIso (Stacks.ProjectiveFromSections.toProjectiveSpaceOver b hb f) :=
    isIso_of_isClosedImmersion_projectiveSpace_two hdim _
  have hle := finrank_top_le_of_isIso_toProjectiveSpaceOver (f := f) b hb
  haveI := finite_linSys_top (f := f) L
  have hge : Module.finrank k (spanSec f L s) ≤ Module.finrank k (⊤ : KLOS.Bertini.LinSys f L) :=
    Submodule.finrank_mono le_top
  omega

open KLOS.Bertini.Jouanolou.PencilProofs in
/-- **Seed section** for `tan_ratios_algebraic`: a section `t₀` of `L^{e+1}` (`e + 2 ≤ d`) in the
Veronese system, with germ in `𝔪ₓ²` and nonzero at the generic point.  Either a section of
`span (s)` with germ in `𝔪ₓ²` (WP6, span version), or in the exceptional case `ℙ²` (then `d ≥ 3`)
the square of a hyperplane section through `x`. -/
theorem exists_seed [IsAlgClosed k] [IsIntegral X] [IsProper f] [LocallyOfFiniteType f]
    (hdim : topologicalKrullDim X = 2)
    (s : Fin (N + 1) → Γ(L, ⊤)) (hs : Stacks.ProjectiveFromSections.GeneratesStalks s)
    (hci : IsClosedImmersion (Stacks.ProjectiveFromSections.toProjectiveSpaceOver s hs f))
    {x : X} (hx : IsClosed ({x} : Set X)) (hr : KLOS.IsRegPt x) {d : ℕ} (hd : 2 ≤ d)
    (hexc : 3 ≤ d ∨ ¬ Module.finrank k (⊤ : KLOS.Bertini.LinSys f L) = 3) :
    ∃ e : ℕ, e + 2 ≤ d ∧ ∃ t₀ : Γ(tensorPowModule X L ((e + 1 : ℕ) : ℤ), ⊤),
      (show Stacks.Bertini.globalSections k f (tensorPowModule X L ((e + 1 : ℕ) : ℤ)) from t₀) ∈
        KLOS.Ji.Veronese f s (e + 1) ∧
      tgerm L (e + 1) x t₀ ∈ maxPowSmul (tensorPowModule X L ((e + 1 : ℕ) : ℤ)) x 2 ∧
      genericPoint X ∉ KLOS.Bertini.zeroLocus (tensorPowModule X L ((e + 1 : ℕ) : ℤ)) t₀ := by
  haveI : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  have hnv : ∀ {M : X.Modules} [IsInvertibleModule X M] {t : Γ(M, ⊤)}, t ≠ 0 →
      genericPoint X ∉ KLOS.Bertini.zeroLocus M t := by
    intro M _ t ht
    rw [zeroLocus_eq_compl, Set.notMem_compl_iff]
    exact KLOS.Serre.genericPoint_mem_nv M ht
  by_cases hc : ∃ r ∈ spanSec f L s, r ∈ jetSub f L x 2 ∧ r ≠ 0
  · obtain ⟨r, hrS, hrj, hr0⟩ := hc
    refine ⟨0, by omega, (tensorPowModuleOneIso X L).inv.app ⊤ (r : Γ(L, ⊤)),
      oneIso_mem_veronese s hrS, ?_, ?_⟩
    · have h := Stacks.ModuleStalk.mapFun_Γgerm (tensorPowModuleOneIso X L).inv x (r : Γ(L, ⊤))
      show _ ∈ maxPowSmul (tensorPowModule X L ((1 : ℕ) : ℤ)) x 2
      have e1 : tgerm L 1 x ((tensorPowModuleOneIso X L).inv.app ⊤ (r : Γ(L, ⊤))) =
          Stacks.ModuleStalk.mapFun (tensorPowModuleOneIso X L).inv x
            ((L.presheaf.Γgerm x).hom (r : Γ(L, ⊤))) := h.symm
      rw [e1]
      exact (mem_maxPowSmul_mapFun_iff (tensorPowModuleOneIso X L).symm x 2 _).2 hrj
    · exact notMem_zeroLocus_iso (tensorPowModuleOneIso X L).symm (hnv (by
        intro h0; exact hr0 h0))
  · push Not at hc
    have h3 := finrank_spanSec_eq_three hdim s hs hci hx hr (fun r hrS hrj => by
      by_contra h0; exact h0 (hc r hrS hrj))
    have h3' := finrank_top_eq_three_of_finrank_spanSec hdim s hs hci h3
    have hd3 : 3 ≤ d := hexc.resolve_right (not_not.2 h3')
    obtain ⟨c, hcx, hcη⟩ := exists_hyperplane_through (f := f) hdim s hs hci hx
    have hℓS : (show Stacks.Bertini.globalSections k f L from lincomb (f := f) s c) ∈
        spanSec f L s :=
      Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
    have ha1V := oneIso_mem_veronese s hℓS
    have ha1g : tgerm L 1 x ((tensorPowModuleOneIso X L).inv.app ⊤ (lincomb (f := f) s c)) ∈
        maxPowSmul (tensorPowModule X L ((1 : ℕ) : ℤ)) x 1 :=
      (zeroLocus_iff_germ_mem x _).1 ((zeroLocus_oneIso _ x).2 hcx)
    have ha1nv : genericPoint X ∈ nonvanishingLocus (tensorPowModule X L ((1 : ℕ) : ℤ))
        ((tensorPowModuleOneIso X L).inv.app ⊤ (lincomb (f := f) s c)) := by
      have := notMem_zeroLocus_iso (tensorPowModuleOneIso X L).symm hcη
      rwa [zeroLocus_eq_compl, Set.notMem_compl_iff] at this
    have hw := mulSec_mem_veronese L s 0 _ ha1V _ ha1V
    refine ⟨1, by omega, _, hw, ?_, ?_⟩
    · show tgerm L (0 + 1 + 1) x _ ∈ maxPowSmul (tensorPowModule X L ((0 + 1 + 1 : ℕ) : ℤ)) x 2
      rw [mulSec_eq_secMul]
      exact tgerm_secMul_mem L x (0 + 1) 1 1 1 _ _ ha1g ha1g
    · rw [zeroLocus_eq_compl]
      exact fun hc => hc (nonvanishing_mulSec L (0 + 1) 1 _ _ ha1nv ha1nv)

end Seed

section Main

variable {L : X.Modules} [IsInvertibleModule X L] {N : ℕ}

/-- The family `q_m(j) = t₀ · s_j · s_{i₀}^m` of sections of `L^{e+m+2}`. -/
def seedFam {e : ℕ} (t₀ : Γ(tensorPowModule X L ((e + 1 : ℕ) : ℤ), ⊤))
    (s : Fin (N + 1) → Γ(L, ⊤)) (i₀ j : Fin (N + 1)) :
    (m : ℕ) → Γ(tensorPowModule X L ((e + 1 + m + 1 : ℕ) : ℤ), ⊤)
  | 0 => KLOS.Ji.mulSec (a := ((e + 1 : ℕ) : ℤ)) (b := ((1 : ℕ) : ℤ))
      (c := ((e + 1 + 0 + 1 : ℕ) : ℤ)) (by push_cast; ring) t₀
      ((tensorPowModuleOneIso X L).inv.app ⊤ (s j))
  | m + 1 => KLOS.Ji.mulSec (a := ((e + 1 + m + 1 : ℕ) : ℤ)) (b := ((1 : ℕ) : ℤ))
      (c := ((e + 1 + (m + 1) + 1 : ℕ) : ℤ)) (by push_cast; ring) (seedFam t₀ s i₀ j m)
      ((tensorPowModuleOneIso X L).inv.app ⊤ (s i₀))

theorem tgerm_mulSec_mem (x : X) (n m i j : ℕ) (u : Γ(tensorPowModule X L (n : ℤ), ⊤))
    (v : Γ(tensorPowModule X L (m : ℤ), ⊤))
    (hu : tgerm L n x u ∈ maxPowSmul (tensorPowModule X L (n : ℤ)) x i)
    (hv : tgerm L m x v ∈ maxPowSmul (tensorPowModule X L (m : ℤ)) x j) :
    tgerm L (n + m) x (KLOS.Ji.mulSec (L₀ := L) (a := (n : ℤ)) (b := (m : ℤ))
      (c := ((n + m : ℕ) : ℤ)) (by push_cast; rfl) u v) ∈
      maxPowSmul (tensorPowModule X L ((n + m : ℕ) : ℤ)) x (i + j) := by
  rw [mulSec_eq_secMul]
  exact tgerm_secMul_mem L x n m i j u v hu hv

theorem seedFam_mem_veronese {e : ℕ} (t₀ : Γ(tensorPowModule X L ((e + 1 : ℕ) : ℤ), ⊤))
    (s : Fin (N + 1) → Γ(L, ⊤)) (i₀ j : Fin (N + 1))
    (h₀ : (show Stacks.Bertini.globalSections k f (tensorPowModule X L ((e + 1 : ℕ) : ℤ)) from t₀) ∈
      KLOS.Ji.Veronese f s (e + 1)) (m : ℕ) :
    (show Stacks.Bertini.globalSections k f (tensorPowModule X L ((e + 1 + m + 1 : ℕ) : ℤ)) from
      seedFam t₀ s i₀ j m) ∈ KLOS.Ji.Veronese f s (e + 1 + m + 1) := by
  induction m with
  | zero =>
    exact mulSec_mem_veronese L s e _ h₀ _ (Submodule.subset_span ⟨_, KLOS.Ji.IsMonomial.base j, rfl⟩)
  | succ m ih =>
    exact mulSec_baseMonomial_mem_veronese L s (e + 1 + m) i₀ _ ih

theorem seedFam_germ {e : ℕ} (t₀ : Γ(tensorPowModule X L ((e + 1 : ℕ) : ℤ), ⊤))
    (s : Fin (N + 1) → Γ(L, ⊤)) (i₀ j : Fin (N + 1)) (x : X)
    (h₀ : tgerm L (e + 1) x t₀ ∈ maxPowSmul (tensorPowModule X L ((e + 1 : ℕ) : ℤ)) x 2) (m : ℕ) :
    tgerm L (e + 1 + m + 1) x (seedFam t₀ s i₀ j m) ∈
      maxPowSmul (tensorPowModule X L ((e + 1 + m + 1 : ℕ) : ℤ)) x 2 := by
  induction m with
  | zero =>
    exact tgerm_mulSec_mem x (e + 1) 1 2 0 t₀ _ h₀ (by rw [maxPowSmul_zero]; trivial)
  | succ m ih =>
    exact tgerm_mulSec_mem x (e + 1 + m + 1) 1 2 0 _ _ ih (by rw [maxPowSmul_zero]; trivial)

theorem seedFam_ratio [IsIntegral X] {e : ℕ} (t₀ : Γ(tensorPowModule X L ((e + 1 : ℕ) : ℤ), ⊤))
    (s : Fin (N + 1) → Γ(L, ⊤)) (i₀ j : Fin (N + 1))
    (hη : genericPoint X ∉ KLOS.Bertini.zeroLocus (tensorPowModule X L ((e + 1 : ℕ) : ℤ)) t₀)
    (hi₀ : genericPoint X ∉ KLOS.Bertini.zeroLocus L (s i₀)) {τ : X.functionField}
    (hτ : IsRatio (L := L) (s i₀) (s j) τ) (m : ℕ) :
    genericPoint X ∉ KLOS.Bertini.zeroLocus (tensorPowModule X L ((e + 1 + m + 1 : ℕ) : ℤ))
        (seedFam t₀ s i₀ i₀ m) ∧
      IsRatio (L := tensorPowModule X L ((e + 1 + m + 1 : ℕ) : ℤ)) (seedFam t₀ s i₀ i₀ m)
        (seedFam t₀ s i₀ j m) τ := by
  have hv := notMem_zeroLocus_iso (tensorPowModuleOneIso X L).symm hi₀
  induction m with
  | zero =>
    exact isRatio_mulSec_right _ hη hv (isRatio_iso (tensorPowModuleOneIso X L).symm hτ)
  | succ m ih =>
    exact isRatio_mulSec _ ih.1 hv ih.2

open KLOS.Bertini.ImageDimAmple in
/-- **`tan_ratios_algebraic`, bare form** (Ji Lemma 2.12, `n = 2`). -/
theorem tan_ratios_algebraic_aux [IsAlgClosed k] [IsIntegral X] [IsProper f]
    [LocallyOfFiniteType f] (hdim : topologicalKrullDim X = 2)
    (s : Fin (N + 1) → Γ(L, ⊤)) (hs : Stacks.ProjectiveFromSections.GeneratesStalks s)
    (hci : IsClosedImmersion (Stacks.ProjectiveFromSections.toProjectiveSpaceOver s hs f))
    {x : X} (hx : IsClosed ({x} : Set X)) (hr : KLOS.IsRegPt x) {d : ℕ} (hd : 2 ≤ d)
    (hexc : 3 ≤ d ∨ ¬ Module.finrank k (⊤ : KLOS.Bertini.LinSys f L) = 3)
    (V : KLOS.Bertini.LinSys f (tensorPowModule X L (d : ℤ))) (hV : KLOS.Ji.Veronese f s d ≤ V) :
    letI := KLOS.functionFieldAlgebra f
    ∃ t : Stacks.Bertini.globalSections k f (tensorPowModule X L (d : ℤ)),
      t ∈ V ⊓ KLOS.Ji.tanSub f (tensorPowModule X L (d : ℤ)) x ∧
      genericPoint X ∉ KLOS.Bertini.zeroLocus (tensorPowModule X L (d : ℤ))
        (t : Γ(tensorPowModule X L (d : ℤ), ⊤)) ∧
      Algebra.IsAlgebraic (Algebra.adjoin k (ratios (V ⊓ KLOS.Ji.tanSub f (tensorPowModule X L (d : ℤ)) x)
        (t : Γ(tensorPowModule X L (d : ℤ), ⊤)))) X.functionField := by
  letI := KLOS.functionFieldAlgebra f
  obtain ⟨i₀, hi₀⟩ := exists_nonvanishing_gen s hs
  obtain ⟨e, he, t₀, ht₀V, ht₀g, ht₀η⟩ := exists_seed hdim s hs hci hx hr hd hexc
  obtain ⟨m, rfl⟩ : ∃ m, d = e + 1 + m + 1 := ⟨d - (e + 2), by omega⟩
  have hmem : ∀ j, (show Stacks.Bertini.globalSections k f
      (tensorPowModule X L ((e + 1 + m + 1 : ℕ) : ℤ)) from seedFam t₀ s i₀ j m) ∈
        V ⊓ KLOS.Ji.tanSub f (tensorPowModule X L ((e + 1 + m + 1 : ℕ) : ℤ)) x :=
    fun j => ⟨hV (seedFam_mem_veronese t₀ s i₀ j ht₀V m), seedFam_germ t₀ s i₀ j x ht₀g m⟩
  refine ⟨_, hmem i₀, (seedFam_ratio t₀ s i₀ i₀ ht₀η hi₀ (IsRatio.self hi₀) m).1, ?_⟩
  refine isAlgebraic_adjoin_of_ratios s hs hci hi₀ _ fun j τ hτ => ?_
  exact ⟨_, hmem j, (seedFam_ratio t₀ s i₀ j ht₀η hi₀ hτ m).2⟩

end Main

end KLOS.Ji.Tan

end
