module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.LinEquiv.NicePencil.IsPair.Defs
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.LinEquiv.NicePencil.IsPair.GeomIntegral.Coheight
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.LinEquiv.NicePencil.IsPair.GeomIntegral.Residual
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.LinEquiv.NicePencil.IsPair.GeomIntegral.OffBase
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.LinEquiv.Generation.FreshPair.ResidualOff

set_option maxSynthPendingDepth 3

/-!
# Bertini for sections vanishing at a closed point: geometric integrality of the divisor
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Classical Stacks.Chow Stacks.Ample
  Stacks.SectionsVanishingOnSubscheme

universe u

namespace KLOS.NicePencil.IsPairProof

open KLOS KLOS.FreshPair

variable {X : Scheme.{u}} {k : Type u} [Field k] {f : X ⟶ Spec (.of k)} [IsIntegral X]
  [IsLocallyNoetherian X]

theorem exists_open_geomIntegral_aux [IsProper f] (hX : NPVar X k f) (d : ℕ) (hd1 : 1 ≤ d)
    (hdX : topologicalKrullDim X = (d + 1 : ℕ)) (A : Div X) (hA : IsBasisAmple X A) (x₀ : X)
    (hcl : IsClosed ({x₀} : Set X)) :
    letI := functionFieldAlgebra f
    ∃ m₀ : ℕ, 1 ≤ m₀ ∧ ∀ m : ℕ, m₀ ≤ m → ∀ V : Submodule k X.functionField,
      IsVan k (m • A) x₀ V → ∃ O : Set V, IsZariskiOpen (k := k) O ∧ O.Nonempty ∧
        ∀ g ∈ O, (g : X.functionField) ≠ 0 ∧ ∃ Y : CodimOne X, IsGeomIntegralDiv f Y ∧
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
  have hx1 : Order.coheight x₀ ≠ 1 := by
    rw [coheight_closedPoint hX hdX x₀ hcl]
    intro h
    have : d + 1 = 1 := by exact_mod_cast h
    omega
  obtain ⟨m₁, hm₁⟩ := Bertini.Tuple.exists_isGeneral_good hX hdim' hL ({x₀} : Set X)
    (Set.finite_singleton _) (fun x hx => by rw [Set.mem_singleton_iff] at hx; subst hx; exact hcl)
  set W : X.IdealSheafData :=
    Scheme.IdealSheafData.vanishingIdeal ⟨closure ({x₀} : Set X), isClosed_closure⟩ with hW
  have hGR : ∀ i : Fin 1, GeometricallyReduced
      (((fun _ : Fin 1 => (⊥ : X.IdealSheafData)) i).subschemeι ≫ f) := by
    intro i
    haveI : IsIso (⊥ : X.IdealSheafData).subschemeι := inferInstance
    exact ⟨MorphismProperty.RespectsIso.precomp (geometrically AlgebraicGeometry.IsReduced)
      (asIso (⊥ : X.IdealSheafData).subschemeι).hom f
      (geometricallyReduced_of_isReduced f).geometrically_isReduced⟩
  obtain ⟨m₂, hm₂⟩ := Bertini.bertini_16_geomReduced f hL W (r := 1) (fun _ => ⊥) hGR
  refine ⟨max (max m₁.toNat m₂.toNat) 1, le_max_right _ _, fun n hn V hV => ?_⟩
  have hn1 : 1 ≤ n := le_trans (le_max_right _ _) hn
  have hnm₁ : m₁ ≤ (n : ℤ) := by
    have h1 := Int.self_le_toNat m₁
    have h2 : m₁.toNat ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn
    omega
  have hnm₂ : m₂ ≤ (n : ℤ) := by
    have h1 := Int.self_le_toNat m₂
    have h2 : m₂.toNat ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn
    omega
  obtain ⟨Mm, ψ, hZ⟩ := exists_transport hX hA Mo₁ n hn1
  haveI hfd := finiteDimensional_sections (f := f) (tensorPowModule X Mo₁.M (n : ℤ))
  have h1 := hm₁ (n : ℤ) hnm₁ 1 (by omega)
  have h2 := hm₂ (n : ℤ) hnm₂
  -- membership in `V'`
  have hmemV : ∀ s : Stacks.Bertini.globalSections k f (tensorPowModule X Mo₁.M (n : ℤ)),
      (ψ s : X.functionField) ≠ 0 →
      (s ∈ vanishingSections k f W Mo₁.M (n : ℤ) ↔
        x₀ ∈ (divisorOf (ψ s : X.functionField) + n • A).supp) := by
    intro s hs0
    show s ∈ LinearMap.ker (restrictionMap k f W (tensorPowModule X Mo₁.M (n : ℤ))) ↔ _
    rw [mem_ker_restriction_iff, ← hZ s]
    have hgs : ψ s ≠ 0 := fun h => hs0 (congrArg Subtype.val h)
    have hsupp := Mm.support_eq (ψ s) hgs
    rw [← Scheme.IdealSheafData.le_support_iff_le_vanishingIdeal]
    constructor
    · intro h
      have hP : x₀ ∈ (Stacks.Divisors.zeroScheme X Mm.M (Mm.e (ψ s))).support :=
        h (subset_closure rfl)
      have : x₀ ∈ ((Stacks.Divisors.zeroScheme X Mm.M (Mm.e (ψ s))).support : Set X) := hP
      rw [hsupp] at this
      exact this
    · intro h
      have hP : x₀ ∈ ((Stacks.Divisors.zeroScheme X Mm.M (Mm.e (ψ s))).support : Set X) := by
        rw [hsupp]; exact h
      intro x hx
      exact (Stacks.Divisors.zeroScheme X Mm.M (Mm.e (ψ s))).support.isClosed.closure_subset_iff.2
        (Set.singleton_subset_iff.2 hP) hx
  have hmem' : ∀ s ∈ vanishingSections k f W Mo₁.M (n : ℤ), (ψ s : X.functionField) ∈ V := by
    intro s hs
    rw [hV]
    refine ⟨(ψ s).2, ?_⟩
    by_cases h0 : (ψ s : X.functionField) = 0
    · exact Or.inl h0
    · exact Or.inr ((hmemV s h0).1 hs)
  let Θ : vanishingSections k f W Mo₁.M (n : ℤ) →ₗ[k] V :=
    (((L k (n • A)).subtype.comp ψ.toLinearMap).comp
      (vanishingSections k f W Mo₁.M (n : ℤ)).subtype).codRestrict _ (fun v => hmem' v.1 v.2)
  have hΘinj : Function.Injective Θ := by
    intro v w h
    have h1 := Subtype.ext_iff.1 h
    have h2 : ψ v.1 = ψ w.1 := Subtype.ext h1
    exact Subtype.ext (ψ.injective h2)
  have hΘsurj : Function.Surjective Θ := by
    intro g
    have hg := (hV g.1).1 g.2
    let s := ψ.symm ⟨g.1, hg.1⟩
    have hψs : ψ s = ⟨g.1, hg.1⟩ := ψ.apply_symm_apply _
    have hsV : s ∈ vanishingSections k f W Mo₁.M (n : ℤ) := by
      by_cases h0 : (g.1 : X.functionField) = 0
      · have : s = 0 := by
          apply ψ.injective
          rw [hψs, map_zero]; exact Subtype.ext h0
        rw [this]; exact Submodule.zero_mem _
      · have hne : (ψ s : X.functionField) ≠ 0 := by rw [hψs]; exact h0
        rw [hmemV s hne, hψs]
        exact hg.2.resolve_left h0
    refine ⟨⟨s, hsV⟩, ?_⟩
    apply Subtype.ext
    exact congrArg (fun x : ↥(L k (n • A)) => (x : X.functionField)) hψs
  let ΘE := LinearEquiv.ofBijective Θ ⟨hΘinj, hΘsurj⟩
  have h1' := Bertini.IsGeneral.of_linearEquiv
    (LinearEquiv.funUnique (Fin 1) k (vanishingSections k f W Mo₁.M (n : ℤ))).symm h1
  have hgen := h1'.and h2
  obtain ⟨U₀, hU₀, hne₀, hP₀⟩ := IsGeneral.exists_open hgen
  refine ⟨ΘE '' U₀, KLOS.IsZariskiOpen.image_linearEquiv ΘE hU₀, hne₀.image _, ?_⟩
  rintro _ ⟨v, hv, rfl⟩
  obtain ⟨⟨hGI, hdim⟩, hGRv⟩ := hP₀ v hv
  have htup : Bertini.Tuple.tupleIdeal (tensorPowModule X Mo₁.M (n : ℤ))
      (fun i : Fin 1 => Bertini.sec ((LinearEquiv.funUnique (Fin 1) k
        (vanishingSections k f W Mo₁.M (n : ℤ))).symm v i)) =
      zeroSchemeOfSection X (tensorPowModule X Mo₁.M (n : ℤ)) (Bertini.sec v) := by
    simp [Bertini.Tuple.tupleIdeal]
  rw [Bertini.Tuple.iInter_zeroLocus_eq_support] at hdim
  rw [htup] at hGI hdim
  have hsne : v.1 ≠ 0 := by
    intro h0
    have hsec0 : (Bertini.sec v : Γ(tensorPowModule X Mo₁.M (n : ℤ), ⊤)) = 0 := by
      show ((v : Stacks.Bertini.globalSections k f (tensorPowModule X Mo₁.M (n : ℤ))) :
        Γ(tensorPowModule X Mo₁.M (n : ℤ), ⊤)) = 0
      rw [h0]
    have hbot : zeroSchemeOfSection X (tensorPowModule X Mo₁.M (n : ℤ)) (Bertini.sec v) = ⊥ := by
      rw [hsec0, zeroSchemeOfSection_eq_zeroScheme]
      exact Stacks.Divisors.zeroScheme_zero_eq_bot _
    rw [hbot] at hdim
    have hsup : (((⊥ : X.IdealSheafData).support : TopologicalSpace.Closeds X) : Set X) =
        Set.univ := by simp
    rw [hsup] at hdim
    have hd2 : topologicalKrullDim X = ((d + 1 - 1 : ℕ) : WithBot ℕ∞) :=
      (KLOS.topologicalKrullDim_eq_of_homeomorph (Homeomorph.Set.univ X)).symm.trans hdim
    rw [hdX] at hd2
    have : d + 1 = d + 1 - 1 := by exact_mod_cast hd2
    omega
  have hg0 : (ψ v.1 : X.functionField) ≠ 0 := fun h =>
    hsne ((LinearEquiv.map_eq_zero_iff ψ).1 (Subtype.ext h))
  refine ⟨hg0, ?_⟩
  have hGR0 : GeometricallyReduced (Bertini.offBaseHom f ((⊥ : X.IdealSheafData) ⊔
      zeroSchemeOfSection X (tensorPowModule X Mo₁.M (n : ℤ)) (Bertini.sec v)) W) := hGRv 0
  rw [bot_sup_eq] at hGR0
  have hdnz : topologicalKrullDim ((zeroSchemeOfSection X (tensorPowModule X Mo₁.M (n : ℤ))
      (Bertini.sec v)).support : Set X) ≠ 0 := by
    have : topologicalKrullDim ((zeroSchemeOfSection X (tensorPowModule X Mo₁.M (n : ℤ))
      (Bertini.sec v)).support : Set X) = ((d + 1 - 1 : ℕ) : WithBot ℕ∞) := hdim
    rw [this]
    simp only [Nat.add_sub_cancel]
    exact_mod_cast (by omega : d ≠ 0)
  have hB := geomIntegral_offBase_pt (f := f) x₀ hcl _ hGI hdnz hGR0
  have hAn : IsBasisAmple X (n • A) := hA.smul hn1
  obtain ⟨G, hG, hGe⟩ := residual_off_pt hc hAn Mm (ψ v.1) hg0 x₀ hcl hx1 _ (hZ v.1).symm hB
  exact ⟨G, hG, funext hGe⟩

end KLOS.NicePencil.IsPairProof

end
