module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.DetectProofs.Dense.PencilSurfaceSmoothReg
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.DetectProofs.Dense.PencilSurfaceSmoothOffGen
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.DetectProofs.Dense.PencilSurfaceSmoothOffPoly
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.DetectProofs.Dense.PencilRankIdeal
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.DetectProofs.Curves.Generic
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.DetectProofs.Dense.PencilSurfaceSmoothDefs
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Degree.HP647.Leaf.SmoothRegular
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Gen.ZeroComponents

set_option maxSynthPendingDepth 3
set_option linter.overlappingInstances false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# Leaf B2(2): off the base locus all but finitely many members are smooth

Let `S` be a normal projective variety over a field `K` of characteristic `0`, `L` an invertible
sheaf and `σ, τ ∈ Γ(S, L)`.  On `U = S ∖ Z(σ) ∩ Z(τ)` the pencil defines a morphism
`φ : U ⟶ ℙ¹_K`, whose fibre over the `K`-point `[1 : u]` is `Z(σ + uτ) ∩ U`.  By generic
smoothness in characteristic `0` (Hartshorne III.10.7, applied to the smooth locus of `U`; the
singular locus of `S` is closed and `U` is irreducible) there is a dense open `W ⊆ ℙ¹_K` such that
`φ` is smooth over `W` at all regular points of `U`; hence for the finitely many closed points of
`ℙ¹ ∖ W` (if `φ` is not dominant, the single point which is its image) only exceptions occur, and
for all other `u ∈ K` the fibre `Z(σ + uτ) ∖ Bs` is smooth over `K`.  The finitely many singular
points of `S` lie on only finitely many members (those are exceptions as well).  No genericity of
`τ` is needed.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite

universe u

namespace KLOS.Lsim.Dense

variable {S : Scheme.{u}} [IsIntegral S] [IsLocallyNoetherian S] {K : Type u} [Field K]
  {gS : S ⟶ Spec (.of K)}

/-- **Leaf B2(2).**  Generic smoothness for the pencil `S ∖ Bs ⟶ ℙ¹` (characteristic `0`).
(Added hypothesis `hd : dim S = 2`: for a normal variety of dimension `≥ 3` the singular locus need
not be finite, and every ample member can then meet it.) -/
theorem pencil_smooth_off_base (hS : NPVar S K gS) (hd : topologicalKrullDim S = 2)
    (L : S.Modules)
    [SheafOfModules.IsInvertible S.presheaf S.ringCatSheaf.2 L] (σ τ : Γ(L, ⊤)) :
    ∃ F : Set K, F.Finite ∧ ∀ u ∉ F, ∀ z : pencilMember L σ τ u gS,
      ¬ IsBasePt gS L σ τ u z → SmAt gS L σ τ u z := by
  classical
  haveI := hS.isProper
  haveI := hS.charZero
  haveI : Infinite K := CharZero.infinite K
  haveI : PerfectField K := PerfectField.ofCharZero
  haveI : LocallyOfFiniteType gS := inferInstance
  haveI : Stacks.Ample.IsInvertibleModule S L := inferInstance
  -- the linear system spanned by the pencil
  let σ' : Stacks.Bertini.globalSections K gS L := σ
  let τ' : Stacks.Bertini.globalSections K gS L := τ
  let V : KLOS.Bertini.LinSys gS L := Submodule.span K {σ', τ'}
  haveI : FiniteDimensional K V := FiniteDimensional.span_of_finite K (Set.toFinite _)
  let W : S.IdealSheafData :=
    Stacks.Chow.zeroSchemeOfSection S L σ ⊔ Stacks.Chow.zeroSchemeOfSection S L τ
  have hWsupp : ∀ x : S, x ∈ (W.support : Set S) ↔ x ∈ zeroSetOf L σ ∩ zeroSetOf L τ := by
    intro x
    have h1 := KLOS.Lsim.Avoid.zeroLocus_eq_zeroSetOf' L σ
    have h2 := KLOS.Lsim.Avoid.zeroLocus_eq_zeroSetOf' L τ
    simp only [KLOS.Bertini.zeroLocus] at h1 h2
    rw [← h1, ← h2]
    simp [W, Scheme.IdealSheafData.support_sup]
  have hbf : ∀ x : S, x ∉ (W.support : Set S) → ∃ s ∈ V, x ∉ KLOS.Bertini.zeroLocus L s := by
    intro x hx
    rw [hWsupp] at hx
    by_cases h1 : x ∈ zeroSetOf L σ
    · have h2 : x ∉ zeroSetOf L τ := fun h2 => hx ⟨h1, h2⟩
      refine ⟨τ', Submodule.subset_span (by simp), ?_⟩
      rw [KLOS.Lsim.Avoid.zeroLocus_eq_zeroSetOf']
      exact h2
    · refine ⟨σ', Submodule.subset_span (by simp), ?_⟩
      rw [KLOS.Lsim.Avoid.zeroLocus_eq_zeroSetOf']
      exact h1
  obtain ⟨F0, hF0, hF⟩ := KLOS.Bertini.S16.smooth_general_off gS W ⊥ V hbf
  let v : V := ⟨σ', Submodule.subset_span (by simp)⟩
  let w : V := ⟨τ', Submodule.subset_span (by simp)⟩
  have hspan : Submodule.span K {v, w} = ⊤ := by
    rw [eq_top_iff]
    rintro ⟨x, hx⟩ -
    obtain ⟨a, b, hab⟩ := Submodule.mem_span_pair.1 hx
    have : (⟨x, hx⟩ : V) = a • v + b • w := Subtype.ext hab.symm
    rw [this]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
  obtain ⟨R, hRfin, hR⟩ := exists_cofinite_scaled v w hspan F0 hF0
  -- members through a singular non-base point
  set T : Set K := {u : K | ∃ x : S, ¬ IsRegularLocalRing (S.presheaf.stalk x) ∧
      x ∉ zeroSetOf L σ ∩ zeroSetOf L τ ∧ x ∈ zeroSetOf L (pencilSec L σ τ u gS)} with hTdef
  have hT : T.Finite := by
    have hfin := finite_nonReg_surface hS hd
    let g : K → S := fun u => if h : u ∈ T then h.choose else Classical.arbitrary _
    refine Set.Finite.of_injOn (f := g) (t := {x : S | ¬ IsRegularLocalRing (S.presheaf.stalk x)})
      (fun u hu => ?_) (fun u hu u' hu' hg => ?_) hfin
    · have := hu.choose_spec
      simp only [g, dif_pos hu]
      exact this.1
    · by_contra hne
      have h1 := hu.choose_spec
      have h2 := hu'.choose_spec
      simp only [g, dif_pos hu, dif_pos hu'] at hg
      have hmem : hu.choose ∈ zeroSetOf L (pencilSec L σ τ u gS) ∩
          zeroSetOf L (pencilSec L σ τ u' gS) := ⟨h1.2.2, hg ▸ h2.2.2⟩
      rw [Rk.zeroSetOf_pencil_inter gS L σ τ u u' hne] at hmem
      exact h1.2.1 hmem
  refine ⟨R ∪ T, hRfin.union hT, fun u hu z hz => ?_⟩
  have huR : u ∉ R := fun h => hu (Or.inl h)
  have huT : u ∉ T := fun h => hu (Or.inr h)
  obtain ⟨a, ha0, hFa⟩ := hR u huR
  have hP := hF (a • (v + u • w)) hFa
  have hsec : KLOS.Bertini.sec (a • (v + u • w)) = algebraMapΓ gS a • pencilSec L σ τ u gS := by
    rfl
  have hunit : IsUnit (algebraMapΓ gS a) := (IsUnit.mk0 a ha0).map _
  have e : (⊥ ⊔ Stacks.Chow.zeroSchemeOfSection S L (KLOS.Bertini.sec (a • (v + u • w)))) =
      Stacks.Chow.zeroSchemeOfSection S L (pencilSec L σ τ u gS) := by
    rw [bot_sup_eq, hsec, Stacks.Chow.zeroSchemeOfSection_eq_zeroScheme,
      Stacks.Chow.zeroSchemeOfSection_eq_zeroScheme, Stacks.Divisors.zeroScheme_smul_of_isUnit L _ hunit]
  beta_reduce at hP
  rw [e] at hP
  have hxrange : smMemι gS L σ τ u z ∈ zeroSetOf L (pencilSec L σ τ u gS) := by
    have key : ∀ I : S.IdealSheafData, I = Stacks.Divisors.zeroScheme S L (pencilSec L σ τ u gS) →
        ∀ y : I.subscheme, I.subschemeι y ∈ zeroSetOf L (pencilSec L σ τ u gS) := by
      intro I hI
      subst hI
      intro y
      have h : Set.range (Stacks.Divisors.zeroScheme S L (pencilSec L σ τ u gS)).subschemeι =
          zeroSetOf L (pencilSec L σ τ u gS) := KLOS.Gen.range_zeroScheme L _
      rw [← h]
      exact ⟨y, rfl⟩
    exact key _ (Stacks.Chow.zeroSchemeOfSection_eq_zeroScheme S L _) z
  have hxreg : IsRegularLocalRing (S.presheaf.stalk (smMemι gS L σ τ u z)) := by
    by_contra hnr
    exact huT ⟨_, hnr, hz, hxrange⟩
  have hxW : (smMemι gS L σ τ u z) ∉ (W.support : Set S) := by
    rw [hWsupp]; exact hz
  haveI : LocallyOfFiniteType ((⊥ : S.IdealSheafData).subschemeι ≫ gS) := inferInstance
  haveI : LocallyOfFiniteType (smMemι gS L σ τ u ≫ gS) := inferInstance
  let q : (⊥ : S.IdealSheafData).subscheme :=
    (inv (⊥ : S.IdealSheafData).subschemeι) (smMemι gS L σ τ u z)
  have hq : (⊥ : S.IdealSheafData).subschemeι q = smMemι gS L σ τ u z := by
    have := IsIso.inv_hom_id (⊥ : S.IdealSheafData).subschemeι
    exact congrArg (fun f : S ⟶ S => f (smMemι gS L σ τ u z)) this
  have hxsm : smMemι gS L σ τ u z ∈ gS.smoothLocus :=
    (KLOS.HP647.Leaf.mem_smoothLocus_iff_regular gS _).2 hxreg
  have hqsm : KLOS.Bertini.SmoothAt ((⊥ : S.IdealSheafData).subschemeι ≫ gS) q := by
    rw [KLOS.Bertini.S16.smoothAt_iff_mem_smoothLocus,
      ← Scheme.Hom.preimage_smoothLocus_eq (⊥ : S.IdealSheafData).subschemeι gS]
    show (⊥ : S.IdealSheafData).subschemeι q ∈ gS.smoothLocus
    rw [hq]; exact hxsm
  have h := hP z hxW q hq hqsm
  have h' := (KLOS.Bertini.S16.smoothAt_iff_mem_smoothLocus _ z).1 h
  exact InfinitesimalLifting.formallySmooth_stalkMap_smoothAt _ z (Scheme.Hom.mem_smoothLocus.1 h')

end KLOS.Lsim.Dense

end
