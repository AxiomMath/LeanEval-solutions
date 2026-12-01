module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Degree.HP647.Leaf.PrimeDefs
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Degree.HP647.Leaf.ZariskiBridge
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Reconstruction.Package.Sum
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Reconstruction.Package.BertiniApply
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Degree.LeafProofs.ConstField
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.LinearSystems.SheafODLocPrinc
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Degree.HP647.Leaf.PrimeMultLocal
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Degree.HP647.Leaf.BertiniSmoothOn
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Degree.HP647.Leaf.SmoothRegular
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Degree.HP647.Leaf.PrimeCore

set_option maxSynthPendingDepth 3

/-!
# General members have multiplicity `≤ 1`

* `bertini_mult_le_one`: Bertini's theorem (generic smoothness) for a mobile linear system on a
  normal variety in characteristic `0`; proved from `smooth_general_on` (`BertiniSmoothOn.lean`),
  applied on the open set where the system is base point free and `X` is smooth.
* `isGeneral_mult_top`: for `V = L(E)` this is proved from `VeryAmpleModel.exists_open_reduced'`
  (Bertini for geometric reducedness, the immersion `X ⊂ ℙᴺ`).
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Classical KLOS.LeanEvalDefs

universe u

namespace KLOS.HP647.Leaf

variable {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X] {k : Type u} [Field k]
  {f : X ⟶ Spec (.of k)}

/-- **Bertini, generic smoothness.**  `X` a normal projective variety over `k` of
characteristic `0`, `E` very ample (`Mo`), `V ⊆ L(E)` a *mobile* subspace (no fixed prime divisor;
its base locus has codimension `≥ 2`).  Then a general `t ∈ V` has `ord_y(t) + E_y ≤ 1` for every
prime divisor `y`: the member `Z(t)` is generically reduced.

Literature: Hartshorne III.10.9 and Remark 10.9.2 (general member of a base point free linear system
on a nonsingular variety in char 0 is nonsingular), Jouanolou, *Théorèmes de Bertini et
applications*, Thm 6.3(2)–(3); Flenner–O'Carroll–Vogel 3.4.  Intended proof: `X` is regular in
codimension one and the base locus `B` has codimension `≥ 2`, so the codimension-one points of
`X ∖ B` lie in the smooth locus `X^{sm} ∖ B` (char 0); the incidence correspondence
`{(x, t) : x ∈ Z(t)} ⊂ (X^{sm} ∖ B) × |V|` is a projective bundle over `X^{sm} ∖ B`, so generic
smoothness (char 0) of its projection to `|V|` shows that a general `Z(t) ∩ (X^{sm} ∖ B)` is smooth,
hence reduced, hence has multiplicity one along each of its components; descent from `k̄` to `k`
as in `Bertini/Reduced*.lean`.  (Not derivable from `bertini_16_geomReduced`, which only covers
`n ≫ 0` multiples of an ample class, i.e. systems defining an immersion off the base locus.) -/
theorem bertini_mult_le_one (hX : NPVar X k f) (E : Div X) :
    letI := functionFieldAlgebra f
    ∀ (S : KStr X k) (Mo : VeryAmpleModel S E) (V : Submodule k (L k E)), IsMobileSub V →
    haveI := Mo.toSheafModel.finiteDimensional
    Bertini.IsGeneral (k := k) (V := V)
      (fun t => ∀ y : CodimOne X, divisorOf ((t : L k E) : X.functionField) y + E y ≤ 1) := by
  letI := functionFieldAlgebra f
  intro S Mo V hV
  haveI := Mo.toSheafModel.finiteDimensional
  haveI := hX.charZero
  haveI : Infinite k := CharZero.infinite k
  haveI := isNormal_of_isNormalScheme hX.normal
  have hc := KLOS.Pdeg.isConstantField_of_npVar' hX
  by_cases hne : Nonempty (CodimOne X)
  swap
  · exact Bertini.isGeneral_true _ fun s y => absurd ⟨y⟩ hne
  obtain ⟨y0⟩ := hne
  let Mo' : SheafModel S E := Mo.toSheafModel
  haveI := locallyOfFiniteType_of_isProjectiveHom S.isProjective
  haveI := quasiCompact_of_isProjectiveHom S.isProjective
  haveI : PerfectField k := PerfectField.ofCharZero
  let V' : Bertini.LinSys S.g Mo'.M := Vmap Mo' V
  haveI : FiniteDimensional k V' := Module.Finite.map V Mo'.eLin.toLinearMap
  have hmob := isMobile_map hX E S Mo' V hV
  have hcl : ∀ s : Γ(Mo'.M, ⊤), IsClosed (Bertini.zeroLocus Mo'.M s) := fun s =>
    (Stacks.Chow.zeroSchemeOfSection X Mo'.M s).support.isClosed
  let U₀ : Set X := {x | ∃ s ∈ V', x ∉ Bertini.zeroLocus Mo'.M s}
  have hU₀ : IsOpen U₀ := by
    have : U₀ = ⋃ s ∈ V', (Bertini.zeroLocus Mo'.M s)ᶜ := by
      ext x; simp [U₀]
    rw [this]
    exact isOpen_biUnion fun s _ => (hcl s).isOpen_compl
  let O : X.Opens := ⟨U₀ ∩ (S.g.smoothLocus : Set X), hU₀.inter S.g.smoothLocus.isOpen⟩
  have hbf : ∀ x ∈ O, ∃ s ∈ V', x ∉ Bertini.zeroLocus Mo'.M s := fun x hx => hx.1
  have hsm : ∀ x ∈ O, x ∈ S.g.smoothLocus := fun x hx => hx.2
  have hgen := smooth_general_on S.g V' O hbf hsm
  obtain ⟨s0, hs0V, hs0, -⟩ := hV y0
  have hV0 : ∃ v : V', v ≠ 0 := by
    refine ⟨⟨Mo'.eLin s0, Submodule.mem_map_of_mem hs0V⟩, fun h => hs0 ?_⟩
    have h1 : Mo'.eLin s0 = 0 := congrArg Subtype.val h
    have h2 : s0 = 0 := (map_eq_zero_iff _ Mo'.eLin.injective).1 h1
    rw [h2]; exact ZeroMemClass.coe_zero _
  let φ : V →ₗ[k] V' := Mo'.eLin.toLinearMap.submoduleMap V
  have hφ : Function.Surjective φ := LinearMap.submoduleMap_surjective _ V
  refine (Bertini.S16.isGeneral_comap_surjective φ hφ
    (hgen.and (isGeneral_ne_zero (k := k) hV0))).mono fun s hs => ?_
  obtain ⟨hsmooth, hnz⟩ := hs
  have hs0' : (s : L k E) ≠ 0 := fun h => hnz (by
    apply Subtype.ext
    show Mo'.eLin (s : L k E) = 0
    rw [h, map_zero])
  intro y
  have hyO : y.1 ∈ O := by
    refine ⟨hmob y, ?_⟩
    exact (mem_smoothLocus_iff_regular S.g y.1).2 (isRegularLocalRing_of_coheight_one y.2)
  refine mult_le_one_of_stalks_reduced hc Mo' (s : L k E) hs0' y O hyO fun z hz => ?_
  have h1 := hsmooth z hz
  haveI : LocallyOfFiniteType ((Stacks.Chow.zeroSchemeOfSection X Mo'.M (Bertini.sec (φ s))).subschemeι ≫ S.g) :=
    MorphismProperty.comp_mem _ _ _ inferInstance inferInstance
  have h2 := (Bertini.S16.smoothAt_iff_mem_smoothLocus ((Stacks.Chow.zeroSchemeOfSection X Mo'.M (Bertini.sec (φ s))).subschemeι ≫ S.g) z).1 h1
  have h3 := (mem_smoothLocus_iff_regular ((Stacks.Chow.zeroSchemeOfSection X Mo'.M (Bertini.sec (φ s))).subschemeι ≫ S.g) z).1 h2
  haveI : IsDomain ((zeroScheme X Mo'.M (Mo'.e (s : L k E))).subscheme.presheaf.stalk z) :=
    h3.isDomain
  infer_instance

/-- (→) of `SheafModel.isReducedMember_iff`, with charts from `isLocPrincipal`. -/
theorem mult_le_one_of_reduced {κ : Type u} [Field κ] [Algebra κ X.functionField] [CharZero κ]
    [IsNormal X] (hc : IsConstantField X κ) {S : KStr X κ} {E : Div X} (Mo : SheafModel S E)
    (f : L κ E) (hf : Mo.IsReducedMember f) :
    ∀ y : CodimOne X, divisorOf (f : X.functionField) y + E y ≤ 1 := by
  haveI : PerfectField κ := PerfectField.ofCharZero
  have hr := hf
  unfold SheafModel.IsReducedMember at hr
  rw [geometricallyReduced_iff_isReduced] at hr
  have hf0 : f ≠ 0 := hr.1
  have H : ∀ (U : X.Opens) (hU : IsAffineOpen U) [Nonempty U]
      (g : X.functionField), E.IsChart U g → ∀ a : Γ(X, U),
      X.germToFunctionField U a = (f : X.functionField) / g →
      _root_.IsReduced (Γ(X, U) ⧸ Ideal.span {a}) := by
    have h2 : IsReduced (zeroScheme X Mo.M (Mo.e f)).subscheme := hr.2
    intro U hU _ g hg a ha
    have hcov : ∀ x : X, ∃ V ∈ (Set.univ : Set X.affineOpens), x ∈ (V : X.Opens) := fun x => by
      have : x ∈ (⊤ : X.Opens) := trivial
      rw [← iSup_affineOpens_eq_top X, TopologicalSpace.Opens.mem_iSup] at this
      obtain ⟨V, hV⟩ := this
      exact ⟨V, trivial, hV⟩
    have h1 := (isReduced_subscheme_iff_of_cover _ _ hcov).1 h2 ⟨U, hU⟩ trivial
    rw [SheafModel.zeroScheme_ideal_eq hc Mo hU hg f a ha] at h1
    exact h1
  have hf' : (f : X.functionField) ≠ 0 := fun h => hf0 (Subtype.ext h)
  intro y
  obtain ⟨U₀, hyU₀, g, hg0, hg⟩ := SheafModel.isLocPrincipal Mo y.1
  obtain ⟨U, hU, hyU, hUsub⟩ := exists_isAffineOpen_mem_and_subset (U := U₀) (x := y.1) hyU₀
  have hgc : E.IsChart U g := ⟨hg0, fun Z hZ => hg Z (hUsub hZ)⟩
  haveI : Nonempty U := ⟨⟨y.1, hyU⟩⟩
  obtain ⟨a, ha⟩ := hgc.exists_section hc f
  have ha0 : a ≠ 0 := fun h => by
    rw [h, map_zero] at ha
    exact div_ne_zero hf' hg0 ha.symm
  have h1 := (reduced_quotient_iff hU ha0).1 (H U hU g hgc a ha) y hyU
  rw [ha, ord_div' hf' hg0] at h1
  have h2 := hgc.2 y hyU
  simp only [divisorOf]
  omega

/-- For the complete system `V = L(E)`: a general member has multiplicities `≤ 1`
(`exists_open_reduced'` + the chart criterion `isReducedMember_iff`, with charts from
`SheafModel.isLocPrincipal` instead of `IsBasisAmple`). -/
theorem isGeneral_mult_top (hX : NPVar X k f) (E : Div X) :
    letI := functionFieldAlgebra f
    ∀ (S : KStr X k) (Mo : VeryAmpleModel S E),
    haveI := Mo.toSheafModel.finiteDimensional
    Bertini.IsGeneral (k := k) (V := L k E)
      (fun t => ∀ y : CodimOne X, divisorOf (t : X.functionField) y + E y ≤ 1) := by
  letI := functionFieldAlgebra f
  intro S Mo
  haveI := Mo.toSheafModel.finiteDimensional
  haveI := hX.charZero
  haveI : Infinite k := CharZero.infinite k
  haveI := isNormal_of_isNormalScheme hX.normal
  have hc := KLOS.Pdeg.isConstantField_of_npVar' hX
  obtain ⟨U, hU, hne, hred⟩ := Mo.exists_open_reduced'
  exact (isGeneral_of_isZariskiOpen hU hne).mono fun s hs =>
    mult_le_one_of_reduced hc Mo.toSheafModel s (hred s hs)

end KLOS.HP647.Leaf

end
