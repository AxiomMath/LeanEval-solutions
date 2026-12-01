module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.LinEquiv.Generation.FreshPair.Scheme
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.LinEquiv.Generation.FreshPair.OffBase
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.LinEquiv.Generation.FreshPair.Transport
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.LinEquiv.Generation.FreshPair.Vanishing
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.LinEquiv.Generation.FreshPair.BaseFree
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.LinEquiv.Generation.FreshPair.Avoid
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.LinEquiv.Generation.FreshPair.MemberScheme
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Reconstruction.ClosedPts.Zariski

set_option maxSynthPendingDepth 3

/-!
# General sections of `𝒪(nA - P)` off `P`: from the Bertini API

For `n ≫ 0` a general section of `𝒪(nA)` vanishing on `P` has `Z(s) ∖ P` geometrically integral:
geometrically irreducible by `bertini_geomIrred_offBase` and geometrically reduced by
`bertini_16_geomReduced`; by `residual_off_of_geomIntegral` its divisor off `P` is a single
geometrically integral prime divisor of multiplicity one.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Classical Stacks.Chow Stacks.Ample
  Stacks.SectionsVanishingOnSubscheme

universe u

namespace KLOS.FreshPair

variable {X : Scheme.{u}} {k : Type u} [Field k] {f : X ⟶ Spec (.of k)} [IsIntegral X]
  [IsLocallyNoetherian X]


/-- **Bertini for `|nA - P|`, off `P`.** -/
theorem bertini_residual_off [IsProper f] (hX : NPVar X k f) (d : ℕ) (hd1 : 1 ≤ d)
    (hdX : topologicalKrullDim X = (d + 1 : ℕ)) {A : Div X} (hA : IsBasisAmple X A)
    (P : CodimOne X) :
    letI := functionFieldAlgebra f
    ∃ n₀ : ℕ, 1 ≤ n₀ ∧ ∀ n : ℕ, n₀ ≤ n → ∃ U : Set (L k (n • A - Div.ofSet {P})),
      IsZariskiOpen (k := k) U ∧ U.Nonempty ∧ ∀ g ∈ U, (g : X.functionField) ≠ 0 ∧
        ∃ G : CodimOne X, G ≠ P ∧ IsGeomIntegralDiv f G ∧
          ∀ y : CodimOne X, y ≠ P →
            (divisorOf (g : X.functionField) + n • A) y = Div.ofSet {G} y := by
  letI := functionFieldAlgebra f
  have hc : IsConstantField X k := Pdeg.isConstantField_of_npVar' hX
  haveI : IsNormal X := isNormal_of_isNormalScheme hX.normal
  haveI := hX.charZero
  haveI : Infinite k := Infinite.of_injective (Nat.cast : ℕ → k) Nat.cast_injective
  haveI : PerfectField k := PerfectField.ofCharZero
  haveI : TopologicalSpace.NoetherianSpace X := by
    have := isNoetherian_of_isProjectiveHom hX.proj
    infer_instance
  obtain ⟨Mo₁⟩ := exists_sheafModel (kStr hX) hX.normal hc hA
  haveI := Mo₁.inv'
  have hL : Scheme.Modules.IsAmple X Mo₁.M := Mo₁.isAmple
  set W : X.IdealSheafData := integralComponentAt P.1 with hWdef
  have hGR : ∀ i : Fin 1, GeometricallyReduced
      (((fun _ : Fin 1 => (⊥ : X.IdealSheafData)) i).subschemeι ≫ f) := by
    intro i
    haveI : IsIso (⊥ : X.IdealSheafData).subschemeι := inferInstance
    exact ⟨MorphismProperty.RespectsIso.precomp (geometrically AlgebraicGeometry.IsReduced)
      (asIso (⊥ : X.IdealSheafData).subschemeι).hom f
      (geometricallyReduced_of_isReduced f).geometrically_isReduced⟩
  obtain ⟨m₁, hm₁⟩ := bertini_geomIrred_offBase hX d hd1 hdX hL P
  obtain ⟨m₂, hm₂⟩ := Bertini.bertini_16_geomReduced f hL W (r := 1) (fun _ => ⊥) hGR
  obtain ⟨n₃, hn₃, h₃⟩ := exists_residual_nonzero hA P
  refine ⟨max (max (max m₁.toNat m₂.toNat) n₃) 1, le_max_right _ _, fun n hn => ?_⟩
  have hn1 : 1 ≤ n := le_trans (le_max_right _ _) hn
  have hnm₁ : m₁ ≤ (n : ℤ) := by
    have h1 := Int.self_le_toNat m₁
    have h2 : m₁.toNat ≤ n := le_trans (le_trans (le_trans (le_max_left _ _) (le_max_left _ _))
      (le_max_left _ _)) hn
    omega
  have hnm₂ : m₂ ≤ (n : ℤ) := by
    have h1 := Int.self_le_toNat m₂
    have h2 : m₂.toNat ≤ n := le_trans (le_trans (le_trans (le_max_right _ _) (le_max_left _ _))
      (le_max_left _ _)) hn
    omega
  have hnn₃ : n₃ ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn
  have hAn : IsBasisAmple X (n • A) := hA.smul hn1
  obtain ⟨Mm, ψ, hZ⟩ := exists_transport hX hA Mo₁ n hn1
  haveI hfd := finiteDimensional_sections (f := f) (tensorPowModule X Mo₁.M (n : ℤ))
  have hgenI := hm₁ (n : ℤ) hnm₁
  have hgenR := hm₂ (n : ℤ) hnm₂
  -- membership in `V`
  have hmemV : ∀ s : Stacks.Bertini.globalSections k f (tensorPowModule X Mo₁.M (n : ℤ)),
      (ψ s : X.functionField) ≠ 0 →
      (s ∈ vanishingSections k f W Mo₁.M (n : ℤ) ↔
        1 ≤ (divisorOf (ψ s : X.functionField) + n • A) P) := by
    intro s hs0
    show s ∈ LinearMap.ker (restrictionMap k f W (tensorPowModule X Mo₁.M (n : ℤ))) ↔ _
    rw [mem_ker_restriction_iff, ← hZ s]
    exact zeroScheme_le_vanishing_iff hc Mm (ψ s) hs0 P
  have hP0 : ∀ z, 0 ≤ Div.ofSet ({P} : Set (CodimOne X)) z := ofSet_nonneg _
  have hmem' : ∀ s ∈ vanishingSections k f W Mo₁.M (n : ℤ),
      (ψ s : X.functionField) ∈ L k (n • A - Div.ofSet {P}) := by
    intro s hs
    by_cases h0 : (ψ s : X.functionField) = 0
    · rw [h0]; exact Submodule.zero_mem _
    · have h1 := (hmemV s h0).1 hs
      have hD0 : ∀ z, 0 ≤ (divisorOf (ψ s : X.functionField) + n • A) z :=
        ((mem_L k hc).1 (ψ s).2).resolve_left h0
      rw [mem_L k hc]
      refine Or.inr fun z => ?_
      have h2 := hD0 z
      by_cases hzP : z = P
      · subst hzP
        have h3 : Div.ofSet ({z} : Set (CodimOne X)) z = 1 := by simp [Div.ofSet]
        simp only [Pi.add_apply, Pi.sub_apply] at h1 h2 ⊢
        omega
      · have h3 : Div.ofSet ({P} : Set (CodimOne X)) z = 0 := by simp [Div.ofSet, hzP]
        simp only [Pi.add_apply, Pi.sub_apply] at h2 ⊢
        omega
  -- the identification `V ≃ L(nA - P)`
  let Θ : vanishingSections k f W Mo₁.M (n : ℤ) →ₗ[k] ↥(L k (n • A - Div.ofSet {P})) :=
    (((L k (n • A)).subtype.comp ψ.toLinearMap).comp
      (vanishingSections k f W Mo₁.M (n : ℤ)).subtype).codRestrict _ (fun v => hmem' v.1 v.2)
  have hΘinj : Function.Injective Θ := by
    intro v w h
    have h1 := Subtype.ext_iff.1 h
    have h2 : ψ v.1 = ψ w.1 := Subtype.ext h1
    exact Subtype.ext (ψ.injective h2)
  have hLsub : L k (n • A - Div.ofSet {P}) ≤ L k (n • A) := L_mono (κ := k) (fun y => by
    have := ofSet_nonneg ({P} : Set (CodimOne X)) y
    show (n • A - Div.ofSet {P}) y ≤ (n • A) y
    simp only [Pi.sub_apply]; omega)
  have hΘsurj : Function.Surjective Θ := by
    intro g
    let s := ψ.symm ⟨g.1, hLsub g.2⟩
    have hψs : ψ s = ⟨g.1, hLsub g.2⟩ := ψ.apply_symm_apply _
    have hsV : s ∈ vanishingSections k f W Mo₁.M (n : ℤ) := by
      by_cases h0 : (g.1 : X.functionField) = 0
      · have : s = 0 := by
          apply ψ.injective
          rw [hψs, map_zero]; exact Subtype.ext h0
        rw [this]; exact Submodule.zero_mem _
      · have hne : (ψ s : X.functionField) ≠ 0 := by rw [hψs]; exact h0
        rw [hmemV s hne, hψs]
        have h1 := (((mem_L k hc).1 g.2).resolve_left h0) P
        have h2 : Div.ofSet ({P} : Set (CodimOne X)) P = 1 := by simp [Div.ofSet]
        have h3 : (divisorOf g.1 + (n • A - Div.ofSet ({P} : Set (CodimOne X)))) P =
            divisorOf g.1 P + ((n • A) P - Div.ofSet ({P} : Set (CodimOne X)) P) := rfl
        show 1 ≤ (divisorOf g.1 + n • A) P
        have h4 : (divisorOf g.1 + n • A) P = divisorOf g.1 P + (n • A) P := rfl
        omega
    refine ⟨⟨s, hsV⟩, Subtype.ext ?_⟩
    have h5 := Subtype.ext_iff.1 hψs
    exact h5
  let ΘE := LinearEquiv.ofBijective Θ ⟨hΘinj, hΘsurj⟩
  -- a nonzero element of `V`
  obtain ⟨g₀, hg₀0, hg₀eff⟩ := h₃ n hnn₃
  have hg₀L : g₀ ∈ L k (n • A) := by
    rw [mem_L k hc]
    refine Or.inr fun z => ?_
    have h1 : 0 ≤ divisorOf g₀ z + ((n • A) z - Div.ofSet ({P} : Set (CodimOne X)) z) := hg₀eff z
    have h2 := hP0 z
    simp only [Pi.add_apply]
    omega
  have hg₀P : 1 ≤ (divisorOf g₀ + n • A) P := by
    have h1 : 0 ≤ divisorOf g₀ P + ((n • A) P - Div.ofSet ({P} : Set (CodimOne X)) P) := hg₀eff P
    have h2 : Div.ofSet ({P} : Set (CodimOne X)) P = 1 := by simp [Div.ofSet]
    simp only [Pi.add_apply]
    omega
  set s₀ := ψ.symm ⟨g₀, hg₀L⟩ with hs₀
  have hψs₀ : ψ s₀ = ⟨g₀, hg₀L⟩ := ψ.apply_symm_apply _
  have hs₀V : s₀ ∈ vanishingSections k f W Mo₁.M (n : ℤ) := by
    have hne : (ψ s₀ : X.functionField) ≠ 0 := by rw [hψs₀]; exact hg₀0
    rw [hmemV s₀ hne, hψs₀]
    exact hg₀P
  have hs₀ne : (⟨s₀, hs₀V⟩ : vanishingSections k f W Mo₁.M (n : ℤ)) ≠ 0 := by
    intro h
    have : s₀ = 0 := congrArg Subtype.val h
    rw [this, map_zero] at hψs₀
    exact hg₀0 (congrArg Subtype.val hψs₀.symm)
  haveI : Nontrivial (vanishingSections k f W Mo₁.M (n : ℤ)) := ⟨⟨_, 0, hs₀ne⟩⟩
  have hgen := (hgenI.and hgenR).and (isGeneral_ne_zero (k := k)
    (V := vanishingSections k f W Mo₁.M (n : ℤ)))
  obtain ⟨U₀, hU₀, hne₀, hP₀⟩ := IsGeneral.exists_open hgen
  refine ⟨ΘE '' U₀, KLOS.IsZariskiOpen.image_linearEquiv ΘE hU₀, hne₀.image _, ?_⟩
  rintro _ ⟨v, hv, rfl⟩
  obtain ⟨⟨hGI, hGRv⟩, hv0⟩ := hP₀ v hv
  have hsne : v.1 ≠ 0 := fun h => hv0 (Subtype.ext h)
  have hg0 : (ψ v.1 : X.functionField) ≠ 0 := fun h =>
    hsne ((LinearEquiv.map_eq_zero_iff ψ).1 (Subtype.ext h))
  refine ⟨hg0, ?_⟩
  -- geometric integrality of `Z(s) ∖ P`
  haveI : GeometricallyIrreducible (Bertini.offBaseHom f
      (zeroSchemeOfSection X (tensorPowModule X Mo₁.M (n : ℤ)) (Bertini.sec v)) W) := hGI
  have hGR0 : GeometricallyReduced (Bertini.offBaseHom f ((⊥ : X.IdealSheafData) ⊔
      zeroSchemeOfSection X (tensorPowModule X Mo₁.M (n : ℤ)) (Bertini.sec v)) W) := hGRv 0
  rw [bot_sup_eq] at hGR0
  haveI := hGR0
  have hB : GeometricallyIntegral (Bertini.offBaseHom f
      (zeroSchemeOfSection X (tensorPowModule X Mo₁.M (n : ℤ)) (Bertini.sec v))
      (primeDivisorOf P).idealSheaf) := by
    have : (primeDivisorOf P).idealSheaf = W := rfl
    rw [this]
    exact GeometricallyIntegral.of_geometricallyReduced_of_geometricallyIrreducible _
  exact residual_off_of_geomIntegral hc hAn Mm (ψ v.1) hg0 P _ (hZ v.1).symm hB

end KLOS.FreshPair

end
