module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.LinEquiv.Generation.FreshPair.Transport
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.LinEquiv.Generation.FreshPair.Vanishing
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.LinEquiv.Generation.FreshPair.Local
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.LinEquiv.Generation.FreshPair.BaseFree
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.LinEquiv.Generation.FreshPair.Avoid
public import StacksFrontier.AlgebraicGeometry.Chow.GysinConstruction.IntegralComponent

set_option maxSynthPendingDepth 3

/-!
# Sections of `𝒪(nA)` vanishing to order exactly one along `P`

From `bertini_16_regular` (book 10.1.16(4)) with `W = I(P)`: for `n ≫ 0` a general section of
`𝒪(nA)` vanishing along `P` has regular zero scheme at the generic point of `P`, hence
`(div g + nA)(P) = 1` by `mult_le_one_of_regular_stalk`.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Classical Stacks.Chow Stacks.Ample
  Stacks.SectionsVanishingOnSubscheme

universe u

namespace KLOS.FreshPair

variable {X : Scheme.{u}} {k : Type u} [Field k] {f : X ⟶ Spec (.of k)} [IsIntegral X]
  [IsLocallyNoetherian X]

theorem exists_exact_vanishing' [IsProper f] (hX : NPVar X k f) {A : Div X} (hA : IsBasisAmple X A)
    (P : CodimOne X) :
    letI := functionFieldAlgebra f
    ∃ n₀ : ℕ, 1 ≤ n₀ ∧ ∀ n : ℕ, n₀ ≤ n → ∃ g ∈ L k (n • A - Div.ofSet {P}),
      g ≠ 0 ∧ (divisorOf g + n • A) P = 1 := by
  letI := functionFieldAlgebra f
  have hc : IsConstantField X k := Pdeg.isConstantField_of_npVar' hX
  haveI : IsNormal X := isNormal_of_isNormalScheme hX.normal
  haveI := hX.charZero
  haveI : Infinite k := Infinite.of_injective (Nat.cast : ℕ → k) Nat.cast_injective
  haveI : TopologicalSpace.NoetherianSpace X := by
    have := isNoetherian_of_isProjectiveHom hX.proj
    infer_instance
  obtain ⟨Mo₁⟩ := exists_sheafModel (kStr hX) hX.normal hc hA
  haveI := Mo₁.inv'
  have hL : Scheme.Modules.IsAmple X Mo₁.M := Mo₁.isAmple
  set W : X.IdealSheafData :=
    Scheme.IdealSheafData.vanishingIdeal ⟨closure {P.1}, isClosed_closure⟩ with hW
  obtain ⟨m₁, hm₁⟩ := Bertini.bertini_16_regular f hL W
  obtain ⟨n₂, hn₂, h₂⟩ := exists_residual_nonzero hA P
  refine ⟨max (max m₁.toNat n₂) 1, le_max_right _ _, fun n hn => ?_⟩
  have hn1 : 1 ≤ n := le_trans (le_max_right _ _) hn
  have hnm₁ : m₁ ≤ (n : ℤ) := by
    have h1 := Int.self_le_toNat m₁
    have h2 : m₁.toNat ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn
    omega
  have hnn₂ : n₂ ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn
  have hAn : IsBasisAmple X (n • A) := hA.smul hn1
  obtain ⟨Mm, ψ, hZ⟩ := exists_transport hX hA Mo₁ n hn1
  haveI hfd := finiteDimensional_sections (f := f) (tensorPowModule X Mo₁.M (n : ℤ))
  have hgen := hm₁ (n : ℤ) hnm₁
  -- a nonzero element of `V`
  obtain ⟨g₀, hg₀0, hg₀eff⟩ := h₂ n hnn₂
  have hP0 : ∀ z, 0 ≤ Div.ofSet ({P} : Set (CodimOne X)) z := ofSet_nonneg _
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
  have hmemV : ∀ s : Stacks.Bertini.globalSections k f (tensorPowModule X Mo₁.M (n : ℤ)),
      (ψ s : X.functionField) ≠ 0 →
      (s ∈ vanishingSections k f W Mo₁.M (n : ℤ) ↔ 1 ≤ (divisorOf (ψ s : X.functionField) + n • A) P) := by
    intro s hs0
    show s ∈ LinearMap.ker (restrictionMap k f W (tensorPowModule X Mo₁.M (n : ℤ))) ↔ _
    rw [mem_ker_restriction_iff, ← hZ s]
    exact zeroScheme_le_vanishing_iff hc Mm (ψ s) hs0 P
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
  obtain ⟨v, hv⟩ := (hgen.and isGeneral_ne_zero).exists
  obtain ⟨hreg, hv0⟩ := hv
  set s : Stacks.Bertini.globalSections k f (tensorPowModule X Mo₁.M (n : ℤ)) := v.1 with hs
  have hsne : s ≠ 0 := fun h => hv0 (Subtype.ext h)
  have hg0 : (ψ s : X.functionField) ≠ 0 := fun h =>
    hsne ((LinearEquiv.map_eq_zero_iff ψ).1 (Subtype.ext h))
  have hD1 : 1 ≤ (divisorOf (ψ s : X.functionField) + n • A) P := (hmemV s hg0).1 v.2
  have hD0 : ∀ z, 0 ≤ (divisorOf (ψ s : X.functionField) + n • A) z :=
    ((mem_L k hc).1 (ψ s).2).resolve_left hg0
  have hle : zeroSchemeOfSection X (tensorPowModule X Mo₁.M (n : ℤ))
      (show Γ(tensorPowModule X Mo₁.M (n : ℤ), ⊤) from s) ≤ W :=
    (mem_ker_restriction_iff W _ s).1 v.2
  have hPI : P.1 ∈ (zeroSchemeOfSection X (tensorPowModule X Mo₁.M (n : ℤ))
      (show Γ(tensorPowModule X Mo₁.M (n : ℤ), ⊤) from s)).support :=
    (Scheme.IdealSheafData.le_support_iff_le_vanishingIdeal.2 hle) (subset_closure rfl)
  obtain ⟨p, hp⟩ : ∃ p, (zeroSchemeOfSection X (tensorPowModule X Mo₁.M (n : ℤ))
      (show Γ(tensorPowModule X Mo₁.M (n : ℤ), ⊤) from s)).subschemeι p = P.1 := by
    have : P.1 ∈ Set.range (zeroSchemeOfSection X (tensorPowModule X Mo₁.M (n : ℤ))
      (show Γ(tensorPowModule X Mo₁.M (n : ℤ), ⊤) from s)).subschemeι := by
      rw [Scheme.IdealSheafData.range_subschemeι]; exact hPI
    obtain ⟨p, hp⟩ := this
    exact ⟨p, hp⟩
  have hPW : P.1 ∈ W.support := by
    show P.1 ∈ ((W.support : TopologicalSpace.Closeds X) : Set X)
    rw [hW, Scheme.IdealSheafData.coe_support_vanishingIdeal]
    exact subset_closure rfl
  have hmin : ∀ w' ∈ (W.support : Set X), P.1 ∈ closure {w'} → w' = P.1 := by
    intro w' hw' hP
    rw [hW, Scheme.IdealSheafData.coe_support_vanishingIdeal] at hw'
    exact ((specializes_iff_mem_closure.2 hP).antisymm
      (specializes_iff_mem_closure.2 hw')).eq
  haveI hdvr : IsDiscreteValuationRing (X.presheaf.stalk P.1) :=
    AlgebraicGeometry.isDiscreteValuationRing_stalk_of_coheight_eq_one P.2
  have hXreg : IsRegularLocalRing (X.presheaf.stalk P.1) := inferInstance
  have hWreg : ∀ q : W.subscheme, W.subschemeι q = P.1 →
      IsRegularLocalRing (W.subscheme.presheaf.stalk q) := by
    intro q hq
    haveI hint : IsIntegral W.subscheme := Stacks.Chow.isIntegral_integralComponentAt P.1
    have hgp : W.subschemeι (genericPoint W.subscheme) = P.1 :=
      Stacks.Chow.genericPointOf_integralComponentAt P.1
    have hqg : q = genericPoint W.subscheme :=
      W.subschemeι.isClosedEmbedding.injective (hq.trans hgp.symm)
    subst hqg
    infer_instance
  have hpreg := hreg P.1 hPW hmin hXreg hWreg p hp
  have hle1 := mult_le_one_of_regular_stalk hc hAn Mm (ψ s) hg0 P _ (hZ s).symm p hp hpreg hD1
  refine ⟨ψ s, (mem_L k hc).2 (Or.inr fun z => ?_), hg0, le_antisymm hle1 hD1⟩
  have h1 := hD0 z
  by_cases hzP : z = P
  · subst hzP
    have h2 : Div.ofSet ({z} : Set (CodimOne X)) z = 1 := by simp [Div.ofSet]
    simp only [Pi.add_apply, Pi.sub_apply] at h1 hD1 ⊢
    omega
  · have h2 : Div.ofSet ({P} : Set (CodimOne X)) z = 0 := by simp [Div.ofSet, hzP]
    simp only [Pi.add_apply, Pi.sub_apply] at h1 ⊢
    omega

end KLOS.FreshPair

end
