module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Degree.HP647.Leaves
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.LinEquiv.Defs
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.LinEquiv.PencilDefs
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.ProjectiveGeometry.ZariskiBasic
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.LinearSystems.Vanishing
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Degree.LeafProofs.ConstField
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.LinEquiv.NicePencil.GeomInt.Residual
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.LinEquiv.NicePencil.GeomInt.Scheme
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.LinEquiv.Generation.FreshPair.General
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.LinEquiv.Generation.FreshPair.Transport
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.LinEquiv.Generation.FreshPair.Vanishing
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.LinEquiv.Generation.FreshPair.MemberScheme
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.Tuple
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.Section16

set_option maxSynthPendingDepth 3

/-!
# Bertini for a single section vanishing at a closed point

For `m ≫ 0` and `V = V_m(x₀) ⊂ L k (mA)` (sections of `𝒪(mA)` vanishing at the closed point `x₀`,
in the expanded form of `NicePencil.IsVanSub`), a general `g ∈ V` has `div g + mA = {Y}` with `Y` a
geometrically integral prime divisor.  (Book 10.1.15/10.1.16 with `W = {x₀}`.)
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Classical Stacks.Chow Stacks.Ample
  Stacks.SectionsVanishingOnSubscheme KLOS.FreshPair

universe u

namespace KLOS.NicePencil.GeomInt

variable {X : Scheme.{u}} {k : Type u} [Field k] {f : X ⟶ Spec (.of k)} [IsIntegral X]
  [IsLocallyNoetherian X]

theorem exists_open_member_vanSub [IsProper f] (hX : NPVar X k f) (d : ℕ) (hd1 : 1 ≤ d)
    (hdX : topologicalKrullDim X = (d + 1 : ℕ)) (A : Div X) (hA : IsBasisAmple X A) (x₀ : X)
    (hcl : IsClosed ({x₀} : Set X)) (hreg : IsRegularLocalRing (X.presheaf.stalk x₀)) :
    letI := functionFieldAlgebra f
    ∃ m₀ : ℕ, 1 ≤ m₀ ∧ ∀ m : ℕ, m₀ ≤ m → ∀ V : Submodule k X.functionField,
      (∀ g : X.functionField, g ∈ V ↔ g ∈ L k (m • A) ∧ (g = 0 ∨ x₀ ∈ (divisorOf g + m • A).supp)) →
      ∃ U : Set V, IsZariskiOpen (k := k) U ∧ U.Nonempty ∧ ∀ g ∈ U, (g : X.functionField) ≠ 0 ∧
        ∃ Y : CodimOne X, IsGeomIntegralDiv f Y ∧
          divisorOf (g : X.functionField) + m • A = Div.ofSet {Y} := by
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
  obtain ⟨m₁, hm₁⟩ := Bertini.Tuple.exists_isGeneral_good hX hdim' hL ({x₀} : Set X)
    (Set.finite_singleton _) (fun x hx => by rw [Set.mem_singleton_iff.1 hx]; exact hcl)
  set W : X.IdealSheafData :=
    Scheme.IdealSheafData.vanishingIdeal ⟨closure ({x₀} : Set X), isClosed_closure⟩ with hWdef
  have hGR : ∀ i : Fin 1, GeometricallyReduced
      (((fun _ : Fin 1 => (⊥ : X.IdealSheafData)) i).subschemeι ≫ f) := by
    intro i
    haveI : IsIso (⊥ : X.IdealSheafData).subschemeι := inferInstance
    exact ⟨MorphismProperty.RespectsIso.precomp (geometrically AlgebraicGeometry.IsReduced)
      (asIso (⊥ : X.IdealSheafData).subschemeι).hom f
      (geometricallyReduced_of_isReduced f).geometrically_isReduced⟩
  obtain ⟨m₂, hm₂⟩ := Bertini.bertini_16_geomReduced f hL W (r := 1) (fun _ => ⊥) hGR
  have hWs : (W.support : Set X) = {x₀} := by
    rw [hWdef, Scheme.IdealSheafData.coe_support_vanishingIdeal]
    exact hcl.closure_eq
  have hWc : ∀ y : CodimOne X, y.1 ∉ (W.support : Set X) := fun y hy => by
    rw [hWs] at hy
    exact closed_point_ne_codimOne hX d hd1 hdX x₀ hcl y hy
  refine ⟨max (max m₁.toNat m₂.toNat) 1, le_max_right _ _, fun m hm V hV => ?_⟩
  have hm1 : 1 ≤ m := le_trans (le_max_right _ _) hm
  have hnm₁ : m₁ ≤ (m : ℤ) := by
    have h1 := Int.self_le_toNat m₁
    have h2 : m₁.toNat ≤ m := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hm
    omega
  have hnm₂ : m₂ ≤ (m : ℤ) := by
    have h1 := Int.self_le_toNat m₂
    have h2 : m₂.toNat ≤ m := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hm
    omega
  have hAn : IsBasisAmple X (m • A) := hA.smul hm1
  obtain ⟨Mm, ψ, hZ⟩ := exists_transport hX hA Mo₁ m hm1
  haveI hfd := finiteDimensional_sections (f := f) (tensorPowModule X Mo₁.M (m : ℤ))
  have hgenI := hm₁ (m : ℤ) hnm₁ 1 (by omega)
  have hgenR := hm₂ (m : ℤ) hnm₂
  -- membership in `V`
  have hmemV : ∀ s : Stacks.Bertini.globalSections k f (tensorPowModule X Mo₁.M (m : ℤ)),
      (ψ s : X.functionField) ≠ 0 →
      (s ∈ vanishingSections k f W Mo₁.M (m : ℤ) ↔
        x₀ ∈ (divisorOf (ψ s : X.functionField) + m • A).supp) := by
    intro s hs0
    have hgs : ψ s ≠ 0 := fun h => hs0 (congrArg Subtype.val h)
    have hsupp := Mm.support_eq (ψ s) hgs
    show s ∈ LinearMap.ker (restrictionMap k f W (tensorPowModule X Mo₁.M (m : ℤ))) ↔ _
    rw [mem_ker_restriction_iff, ← hZ s, hWdef,
      ← Scheme.IdealSheafData.le_support_iff_le_vanishingIdeal]
    constructor
    · intro h
      have hx : x₀ ∈ (Stacks.Divisors.zeroScheme X Mm.M (Mm.e (ψ s))).support :=
        h (subset_closure rfl)
      have hx' : x₀ ∈ ((Stacks.Divisors.zeroScheme X Mm.M (Mm.e (ψ s))).support : Set X) := hx
      rw [hsupp] at hx'; exact hx'
    · intro h
      have hx : x₀ ∈ ((Stacks.Divisors.zeroScheme X Mm.M (Mm.e (ψ s))).support : Set X) := by
        rw [hsupp]; exact h
      intro x hx2
      exact (Stacks.Divisors.zeroScheme X Mm.M (Mm.e (ψ s))).support.isClosed.closure_subset_iff.2
        (Set.singleton_subset_iff.2 hx) hx2
  have hmem' : ∀ s ∈ vanishingSections k f W Mo₁.M (m : ℤ), (ψ s : X.functionField) ∈ V := by
    intro s hs
    refine (hV _).2 ⟨(ψ s).2, ?_⟩
    by_cases h0 : (ψ s : X.functionField) = 0
    · exact Or.inl h0
    · exact Or.inr ((hmemV s h0).1 hs)
  let Θ : vanishingSections k f W Mo₁.M (m : ℤ) →ₗ[k] V :=
    (((L k (m • A)).subtype.comp ψ.toLinearMap).comp
      (vanishingSections k f W Mo₁.M (m : ℤ)).subtype).codRestrict V (fun v => hmem' v.1 v.2)
  have hΘinj : Function.Injective Θ := by
    intro v w h
    have h1 := Subtype.ext_iff.1 h
    have h2 : ψ v.1 = ψ w.1 := Subtype.ext h1
    exact Subtype.ext (ψ.injective h2)
  have hΘsurj : Function.Surjective Θ := by
    intro g
    have hgL : g.1 ∈ L k (m • A) := ((hV g.1).1 g.2).1
    let s := ψ.symm ⟨g.1, hgL⟩
    have hψs : ψ s = ⟨g.1, hgL⟩ := ψ.apply_symm_apply _
    have hsV : s ∈ vanishingSections k f W Mo₁.M (m : ℤ) := by
      by_cases h0 : (g.1 : X.functionField) = 0
      · have : s = 0 := by
          apply ψ.injective
          rw [hψs, map_zero]; exact Subtype.ext h0
        rw [this]; exact Submodule.zero_mem _
      · have hne : (ψ s : X.functionField) ≠ 0 := by rw [hψs]; exact h0
        rw [hmemV s hne, hψs]
        exact ((hV g.1).1 g.2).2.resolve_left h0
    refine ⟨⟨s, hsV⟩, ?_⟩
    apply Subtype.ext
    show ((ψ s : L k (m • A)) : X.functionField) = g.1
    rw [hψs]
  let ΘE := LinearEquiv.ofBijective Θ ⟨hΘinj, hΘsurj⟩
  have hgenI' := Bertini.IsGeneral.of_linearEquiv
    (LinearEquiv.funUnique (Fin 1) k (vanishingSections k f W Mo₁.M (m : ℤ))).symm hgenI
  have hgen := hgenI'.and hgenR
  obtain ⟨U₀, hU₀, hne₀, hP₀⟩ := KLOS.FreshPair.IsGeneral.exists_open hgen
  refine ⟨ΘE '' U₀, KLOS.IsZariskiOpen.image_linearEquiv ΘE hU₀, hne₀.image _, ?_⟩
  rintro _ ⟨v, hv, rfl⟩
  obtain ⟨⟨hGI, hdimv⟩, hGRv⟩ := hP₀ v hv
  obtain ⟨I, hI⟩ : ∃ I : X.IdealSheafData, I =
      zeroSchemeOfSection X (tensorPowModule X Mo₁.M (m : ℤ)) (Bertini.sec v) := ⟨_, rfl⟩
  have htup : Bertini.Tuple.tupleIdeal (tensorPowModule X Mo₁.M (m : ℤ))
      (fun i : Fin 1 => Bertini.sec
        ((LinearEquiv.funUnique (Fin 1) k (vanishingSections k f W Mo₁.M (m : ℤ))).symm v i)) = I := by
    rw [hI]; simp [Bertini.Tuple.tupleIdeal]
  have hdimI : topologicalKrullDim (I.support : Set X) = ((d : ℕ) : WithBot ℕ∞) := by
    have h := hdimv
    rw [Bertini.Tuple.iInter_zeroLocus_eq_support, htup] at h
    simpa using h
  have hIGI : GeometricallyIrreducible (I.subschemeι ≫ f) := by
    rw [htup] at hGI; exact hGI
  have hGR0 : GeometricallyReduced (Bertini.offBaseHom f I W) := by
    have h := hGRv 0
    rw [bot_sup_eq, ← hI] at h
    exact h
  have hg0 : (ψ v.1 : X.functionField) ≠ 0 := by
    intro h0
    have h00 : ψ v.1 = 0 := Subtype.ext h0
    have hv0 : v.1 = 0 := (LinearEquiv.map_eq_zero_iff ψ).1 h00
    have hsec0 : (Bertini.sec v : Γ(tensorPowModule X Mo₁.M (m : ℤ), ⊤)) = 0 := by
      show (show Γ(tensorPowModule X Mo₁.M (m : ℤ), ⊤) from v.1) = 0
      rw [hv0]; rfl
    have hbot : I = ⊥ := by
      rw [hI, hsec0, zeroSchemeOfSection_eq_zeroScheme]
      exact Stacks.Divisors.zeroScheme_zero_eq_bot _
    rw [hbot] at hdimI
    have hsup : (((⊥ : X.IdealSheafData).support : TopologicalSpace.Closeds X) : Set X) =
        Set.univ := by simp
    rw [hsup] at hdimI
    have hd2 : topologicalKrullDim X = ((d : ℕ) : WithBot ℕ∞) :=
      (KLOS.topologicalKrullDim_eq_of_homeomorph (Homeomorph.Set.univ X)).symm.trans hdimI
    rw [hdX] at hd2
    have : d + 1 = d := by exact_mod_cast hd2
    omega
  have hB := geomIntegral_offBase d hd1 I W x₀ hWs hIGI hdimI hGR0
  obtain ⟨Y, hY, hdiv⟩ := member_of_geomIntegral_offBase hc hAn Mm (ψ v.1) hg0 I W
    (hI.trans (hZ v.1).symm) hWc hB
  exact ⟨hg0, Y, hY, hdiv⟩

end KLOS.NicePencil.GeomInt

end
