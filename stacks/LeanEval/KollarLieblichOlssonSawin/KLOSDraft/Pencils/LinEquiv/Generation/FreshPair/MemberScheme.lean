module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.LinEquiv.Defs
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.LinEquiv.Generation.FreshPair.Setup
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.LinEquiv.Generation.FreshPair.SectionsEquiv
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.LinEquiv.Generation.FreshPair.GeneralOpen
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Degree.LeafProofs.ConstField
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.LinearSystems.SheafODModel
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.LinearSystems.VeryAmpleAux
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.Tuple
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.Section16
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Reconstruction.Package.ZariskiTuple

set_option maxSynthPendingDepth 3

/-!
# Scheme-level Bertini for `|nA|` from the Bertini cluster API

For `n ≫ 0` the zero scheme of a general section of `𝒪(nA)` is geometrically integral:
geometrically irreducible by `Tuple.exists_isGeneral_good` (`c = 1`, `P = ∅`) and geometrically
reduced by `bertini_16_geomReduced`; the generality statement is transported to `L k (n • A)`.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Classical Stacks.Chow Stacks.Ample
  Stacks.SectionsVanishingOnSubscheme

universe u

namespace KLOS.FreshPair

variable {X : Scheme.{u}} {k : Type u} [Field k] {f : X ⟶ Spec (.of k)} [IsIntegral X]
  [IsLocallyNoetherian X]

theorem isEmpty_subscheme_of_support_eq_empty (W : X.IdealSheafData) (h : (W.support : Set X) = ∅) :
    IsEmpty W.subscheme := by
  refine ⟨fun p => ?_⟩
  have : W.subschemeι p ∈ (W.support : Set X) := by
    rw [← Scheme.IdealSheafData.range_subschemeι]; exact ⟨p, rfl⟩
  rw [h] at this
  exact this

theorem geomReduced_of_offBase_empty (D W : X.IdealSheafData) (hW : (W.support : Set X) = ∅)
    (h : GeometricallyReduced (Bertini.offBaseHom f D W)) :
    GeometricallyReduced (D.subschemeι ≫ f) := by
  set U : D.subscheme.Opens := D.subschemeι ⁻¹ᵁ (W.support.compl : X.Opens) with hU
  have hUtop : U = ⊤ := by
    ext x
    simp only [hU, Scheme.Hom.coe_preimage, Set.mem_preimage, TopologicalSpace.Opens.coe_top,
      Set.mem_univ, iff_true]
    show D.subschemeι x ∉ (W.support : Set X)
    rw [hW]; exact fun h => h
  haveI : IsIso U.ι := isIso_of_isOpenImmersion_of_opensRange_eq_top _
    (by rw [Scheme.Opens.opensRange_ι, hUtop])
  have heq : D.subschemeι ≫ f = inv U.ι ≫ Bertini.offBaseHom f D W := by
    simp [Bertini.offBaseHom]
  rw [heq]
  exact ⟨MorphismProperty.RespectsIso.precomp (geometrically AlgebraicGeometry.IsReduced)
    (inv U.ι) _ h.geometrically_isReduced⟩

/-- **Bertini for `|nA|`, scheme level** (from the Bertini cluster API). -/
theorem bertini_member_scheme' [IsProper f] (hX : NPVar X k f) (d : ℕ) (hd1 : 1 ≤ d)
    (hdX : topologicalKrullDim X = (d + 1 : ℕ)) {A : Div X} (hA : IsBasisAmple X A) :
    letI := functionFieldAlgebra f
    ∃ n₀ : ℕ, 1 ≤ n₀ ∧ ∀ n : ℕ, n₀ ≤ n → ∃ Mo : SheafModel (kStr hX) (n • A),
      ∃ U : Set (L k (n • A)), IsZariskiOpen (k := k) U ∧ U.Nonempty ∧ ∀ g ∈ U,
        (g : X.functionField) ≠ 0 ∧
        GeometricallyIntegral ((Stacks.Divisors.zeroScheme X Mo.M (Mo.e g)).subschemeι ≫ f) := by
  letI := functionFieldAlgebra f
  have hc : IsConstantField X k := Pdeg.isConstantField_of_npVar' hX
  haveI : IsNormal X := isNormal_of_isNormalScheme hX.normal
  haveI := hX.charZero
  haveI : Infinite k := Infinite.of_injective (Nat.cast : ℕ → k) Nat.cast_injective
  haveI : PerfectField k := PerfectField.ofCharZero
  obtain ⟨Mo₁⟩ := exists_sheafModel (kStr hX) hX.normal hc hA
  haveI := Mo₁.inv'
  have hL : Scheme.Modules.IsAmple X Mo₁.M := Mo₁.isAmple
  have hdim' : topologicalKrullDim X = ((d + 1 : ℕ) : WithBot ℕ∞) := hdX
  obtain ⟨m₁, hm₁⟩ := Bertini.Tuple.exists_isGeneral_good hX hdim' hL (∅ : Set X)
    Set.finite_empty (by simp)
  set W : X.IdealSheafData :=
    Scheme.IdealSheafData.vanishingIdeal ⟨closure (∅ : Set X), isClosed_closure⟩ with hW
  have hGR : ∀ i : Fin 1, GeometricallyReduced
      (((fun _ : Fin 1 => (⊥ : X.IdealSheafData)) i).subschemeι ≫ f) := by
    intro i
    haveI : IsIso (⊥ : X.IdealSheafData).subschemeι := inferInstance
    exact ⟨MorphismProperty.RespectsIso.precomp (geometrically AlgebraicGeometry.IsReduced)
      (asIso (⊥ : X.IdealSheafData).subschemeι).hom f
      (geometricallyReduced_of_isReduced f).geometrically_isReduced⟩
  obtain ⟨m₂, hm₂⟩ := Bertini.bertini_16_geomReduced f hL W (r := 1) (fun _ => ⊥) hGR
  refine ⟨max (max m₁.toNat m₂.toNat) 1, le_max_right _ _, fun n hn => ?_⟩
  have hn1 : 1 ≤ n := le_trans (le_max_right _ _) hn
  have hnm₁ : m₁ ≤ (n : ℤ) := by
    have h1 := Int.self_le_toNat m₁
    have h2 : m₁.toNat ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn
    omega
  have hnm₂ : m₂ ≤ (n : ℤ) := by
    have h1 := Int.self_le_toNat m₂
    have h2 : m₂.toNat ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn
    omega
  obtain ⟨Mm, ⟨β⟩⟩ := VeryAmpleAux.exists_sheafModel_tensorPow (kStr hX) hX.normal hc hA Mo₁ n hn1
  refine ⟨Mm, ?_⟩
  haveI : (tensorPowModule X Mo₁.M (n : ℤ)).IsCoherent :=
    Stacks.AlgebraicGeometry.CoherenceCriteria.isCoherent_of_isInvertible X _
  haveI hfd : FiniteDimensional k (Stacks.Bertini.globalSections k f
      (tensorPowModule X Mo₁.M (n : ℤ))) := by
    have := AlgebraicGeometry.finiteDimensional_globalSectionsOverField (k := k) (f := f)
      (tensorPowModule X Mo₁.M (n : ℤ))
    exact LinearEquiv.finiteDimensional
      (Stacks.Chow.BertiniChain.globalSectionsLinearEquiv k f _).symm
  have hWe : (W.support : Set X) = ∅ := by
    rw [hW, Scheme.IdealSheafData.coe_support_vanishingIdeal]; simp
  haveI := isEmpty_subscheme_of_support_eq_empty W hWe
  have hVtop : ∀ s : Stacks.Bertini.globalSections k f (tensorPowModule X Mo₁.M (n : ℤ)),
      s ∈ vanishingSections k f W Mo₁.M (n : ℤ) := by
    intro s
    rw [mem_vanishingSections_iff]
    haveI : Subsingleton Γ(W.subscheme, ⊤) := inferInstance
    haveI := Module.subsingleton Γ(W.subscheme, ⊤)
      Γ((Scheme.Modules.pullback W.subschemeι).obj (tensorPowModule X Mo₁.M (n : ℤ)), ⊤)
    exact Subsingleton.elim _ _
  let V := vanishingSections k f W Mo₁.M (n : ℤ)
  have hVeq : V = ⊤ := eq_top_iff.2 fun s _ => hVtop s
  let E1 : V ≃ₗ[k] Stacks.Bertini.globalSections k f (tensorPowModule X Mo₁.M (n : ℤ)) :=
    (LinearEquiv.ofEq V ⊤ hVeq).trans Submodule.topEquiv
  have h1 := hm₁ (n : ℤ) hnm₁ 1 (by omega)
  have h2 := hm₂ (n : ℤ) hnm₂
  have h1' := Bertini.IsGeneral.of_linearEquiv (LinearEquiv.funUnique (Fin 1) k V).symm h1
  have hgen := Bertini.IsGeneral.of_linearEquiv E1.symm (h1'.and h2)
  obtain ⟨U₀, hU₀, hne₀, hP₀⟩ := IsGeneral.exists_open hgen
  let ψ := sectionsEquiv (kStr hX) Mm β
  refine ⟨ψ '' U₀, KLOS.IsZariskiOpen.image_linearEquiv ψ hU₀, hne₀.image _, ?_⟩
  rintro _ ⟨s, hs, rfl⟩
  obtain ⟨⟨hGI, hdim⟩, hGRs⟩ := hP₀ s hs
  set v : V := E1.symm s with hv
  have hsv : (Bertini.sec v : Γ(tensorPowModule X Mo₁.M (n : ℤ), ⊤)) =
      (show Γ(tensorPowModule X Mo₁.M (n : ℤ), ⊤) from
        (s : Stacks.Bertini.globalSections k f (tensorPowModule X Mo₁.M (n : ℤ)))) := by
    have : E1 v = s := E1.apply_symm_apply s
    exact congrArg (fun x : Stacks.Bertini.globalSections k f (tensorPowModule X Mo₁.M (n : ℤ)) =>
      (show Γ(tensorPowModule X Mo₁.M (n : ℤ), ⊤) from x)) this
  have htup : Bertini.Tuple.tupleIdeal (tensorPowModule X Mo₁.M (n : ℤ))
      (fun i : Fin 1 => Bertini.sec ((LinearEquiv.funUnique (Fin 1) k V).symm v i)) =
      zeroSchemeOfSection X (tensorPowModule X Mo₁.M (n : ℤ)) (Bertini.sec v) := by
    simp [Bertini.Tuple.tupleIdeal]
  have hZeq : Stacks.Divisors.zeroScheme X Mm.M (Mm.e (ψ s)) =
      zeroSchemeOfSection X (tensorPowModule X Mo₁.M (n : ℤ)) (Bertini.sec v) := by
    rw [hsv, e_sectionsEquiv]
    exact zeroSchemeOfSection_iso β _
  refine ⟨?_, ?_⟩
  · intro h0
    have h00 : ψ s = 0 := Subtype.ext h0
    have hs0 : s = 0 := (LinearEquiv.map_eq_zero_iff ψ).1 h00
    have hsec0 : (Bertini.sec v : Γ(tensorPowModule X Mo₁.M (n : ℤ), ⊤)) = 0 := by
      rw [hsv, hs0]; rfl
    have hbot : zeroSchemeOfSection X (tensorPowModule X Mo₁.M (n : ℤ)) (Bertini.sec v) = ⊥ := by
      rw [hsec0, zeroSchemeOfSection_eq_zeroScheme]
      exact Stacks.Divisors.zeroScheme_zero_eq_bot _
    rw [Bertini.Tuple.iInter_zeroLocus_eq_support, htup, hbot] at hdim
    have hsup : (((⊥ : X.IdealSheafData).support : TopologicalSpace.Closeds X) : Set X) =
        Set.univ := by simp
    rw [hsup] at hdim
    have hd2 : topologicalKrullDim X = ((d + 1 - 1 : ℕ) : WithBot ℕ∞) :=
      (KLOS.topologicalKrullDim_eq_of_homeomorph (Homeomorph.Set.univ X)).symm.trans hdim
    rw [hdX] at hd2
    have : d + 1 = d + 1 - 1 := by exact_mod_cast hd2
    omega
  · rw [hZeq]
    rw [htup] at hGI
    haveI : GeometricallyIrreducible
        ((zeroSchemeOfSection X (tensorPowModule X Mo₁.M (n : ℤ)) (Bertini.sec v)).subschemeι ≫ f) :=
      hGI
    have hGR : GeometricallyReduced (Bertini.offBaseHom f ((⊥ : X.IdealSheafData) ⊔
        zeroSchemeOfSection X (tensorPowModule X Mo₁.M (n : ℤ)) (Bertini.sec v)) W) := hGRs 0
    rw [bot_sup_eq] at hGR
    haveI : GeometricallyReduced
        ((zeroSchemeOfSection X (tensorPowModule X Mo₁.M (n : ℤ)) (Bertini.sec v)).subschemeι ≫ f) :=
      geomReduced_of_offBase_empty _ W hWe hGR
    exact GeometricallyIntegral.of_geometricallyReduced_of_geometricallyIrreducible _

end KLOS.FreshPair

end
