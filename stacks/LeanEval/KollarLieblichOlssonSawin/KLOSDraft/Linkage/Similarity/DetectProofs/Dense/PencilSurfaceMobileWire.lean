module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.DetectProofs.Dense.PencilSurfaceDefs
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.DetectProofs.Dense.PencilSurfaceMobileKrull

set_option maxSynthPendingDepth 3
set_option linter.overlappingInstances false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# Wiring for the special section `σ` (leaf A)

Two per-surface properties of a good surface `ι : Zs ⟶ X` are enough to build the section `σ'`
of `ι^*A^{m₁}` with `Z(σ') = D₀ ∪ ⋃_x D_x`:

* `BertQ ι A xs m₁` : there is a section vanishing on `D_S = ι⁻¹(⋃_{x ∈ xs} D_x)` (a proper closed
  subset), not identically zero, whose zero set minus `D_S` is irreducible (the nonempty residual
  curve `D₀`).  This is Serre vanishing + Bertini irreducible II (`bertini_16_irreducible`) on `S`
  for the ideal sheaf of `D_S`; the content of leaf `surface_mobile_bertini` is that the threshold
  is uniform over the general surfaces.
* `SepQ ι xs` : distinct `x ≠ x'` in `xs` have distinct traces `ι⁻¹ D_x ≠ ι⁻¹ D_{x'}` (so the curves
  `D_x ∩ S` are pairwise distinct); leaf `surface_mobile_sep`.

`mobileQ_of_parts` derives the shape statement (`MobileQ`, spelled out) from them; no other
information about the surface is used.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite TopologicalSpace

universe u

namespace KLOS.Lsim.Dense

variable {X : Scheme.{u}} {k : Type u} [Field k] {f : X ⟶ Spec (.of k)}
  [IsIntegral X] [IsLocallyNoetherian X]
  {Zs : Scheme.{u}} [IsIntegral Zs] [IsLocallyNoetherian Zs] (ι : Zs ⟶ X) [IsClosedImmersion ι]
  (A : X.Modules) [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 A]

/-- The trace `D_S = ⋃_{x ∈ xs} ι⁻¹(closure {x})` on `Zs` of the divisors `D_x`. -/
def DSet (xs : Finset (CodimOne X)) : Set Zs := ⋃ x ∈ xs, ι ⁻¹' closure ({x.1} : Set X)

/-- **Bertini residual.**  A nonzero section of `ι^*A^{m₁}` vanishing on `D_S` whose residual zero
set `Z(σ') ∖ D_S` is (nonempty and) irreducible. -/
def BertQ (xs : Finset (CodimOne X)) (m₁ : ℕ) : Prop :=
  ∃ σ' : Γ(resMod ι A m₁, ⊤), DSet ι xs ⊆ zeroSetOf (resMod ι A m₁) σ' ∧
    zeroSetOf (resMod ι A m₁) σ' ≠ Set.univ ∧
    IsIrreducible (zeroSetOf (resMod ι A m₁) σ' \ DSet ι xs)

/-- Distinct divisors `D_x`, `D_{x'}` (`x ≠ x' ∈ xs`) have distinct traces on `Zs`. -/
def SepQ (xs : Finset (CodimOne X)) : Prop :=
  ∀ x ∈ xs, ∀ x' ∈ xs, x ≠ x' →
    ι ⁻¹' closure ({x.1} : Set X) ≠ ι ⁻¹' closure ({x'.1} : Set X)

theorem closure_eq_preimage_of_image {w : Zs} {x : X}
    (h : ι '' closure ({w} : Set Zs) = closure ({x} : Set X) ∩ Set.range ι) :
    closure ({w} : Set Zs) = ι ⁻¹' closure ({x} : Set X) := by
  have hinj : Function.Injective ι := ι.isClosedEmbedding.injective
  ext z
  constructor
  · intro hz
    have : ι z ∈ ι '' closure ({w} : Set Zs) := ⟨z, hz, rfl⟩
    rw [h] at this
    exact this.1
  · intro hz
    have : ι z ∈ closure ({x} : Set X) ∩ Set.range ι := ⟨hz, z, rfl⟩
    rw [← h] at this
    obtain ⟨z', hz', hzz⟩ := this
    rwa [← hinj hzz]

theorem irr_subset_union {Y : Type*} [TopologicalSpace Y] {F D E : Set Y} (hF : IsIrreducible F)
    (hD : IsClosed D) (hE : IsClosed E) (h : F ⊆ D ∪ E) : F ⊆ D ∨ F ⊆ E := by
  classical
  obtain ⟨z, hz, hsub⟩ := isIrreducible_iff_sUnion_isClosed.1 hF {D, E}
    (by
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl <;> assumption)
    (by simpa using h)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hz
  rcases hz with rfl | rfl
  · exact Or.inl hsub
  · exact Or.inr hsub

theorem mobileQ_of_parts (xs : Finset (CodimOne X)) (m₁ : ℕ)
    (hB : BertQ ι A xs m₁) (hS : SepQ ι xs) :
    ∃ σ' : Γ(resMod ι A m₁, ⊤), ∀ wx : xs → CodimOne Zs,
      (∀ x, ι '' closure ({(wx x).1} : Set Zs) = closure ({x.1.1} : Set X) ∩ Set.range ι) →
      ∃ d₀ : CodimOne Zs, PencilShape (resMod ι A m₁) σ' (fun i : Option xs => i.elim d₀ wx) := by
  obtain ⟨σ', hD, hne, hirr⟩ := hB
  refine ⟨σ', fun wx hwx => ?_⟩
  have hcl : ∀ x : xs, closure ({(wx x).1} : Set Zs) = ι ⁻¹' closure ({x.1.1} : Set X) :=
    fun x => closure_eq_preimage_of_image ι (hwx x)
  have hDS : DSet ι xs = ⋃ x : xs, closure ({(wx x).1} : Set Zs) := by
    ext z
    simp only [DSet, Set.mem_iUnion, hcl]
    constructor
    · rintro ⟨x, hx, hz⟩; exact ⟨⟨x, hx⟩, hz⟩
    · rintro ⟨⟨x, hx⟩, hz⟩; exact ⟨x, hx, hz⟩
  have hDc : IsClosed (DSet ι xs) := by
    rw [hDS]
    exact isClosed_iUnion_of_finite fun x => isClosed_closure
  have hZc : IsClosed (zeroSetOf (resMod ι A m₁) σ') := Avoid.isClosed_zeroSetOf _ σ'
  have hEZ : closure (zeroSetOf (resMod ι A m₁) σ' \ DSet ι xs) ⊆ zeroSetOf (resMod ι A m₁) σ' :=
    closure_minimal Set.diff_subset hZc
  have hZeq : zeroSetOf (resMod ι A m₁) σ' =
      DSet ι xs ∪ closure (zeroSetOf (resMod ι A m₁) σ' \ DSet ι xs) := by
    apply Set.Subset.antisymm
    · intro z hz
      by_cases hzD : z ∈ DSet ι xs
      · exact Or.inl hzD
      · exact Or.inr (subset_closure ⟨hz, hzD⟩)
    · exact Set.union_subset hD hEZ
  have hnot : ¬ closure (zeroSetOf (resMod ι A m₁) σ' \ DSet ι xs) ⊆ DSet ι xs := by
    intro h
    obtain ⟨z, hz⟩ := hirr.nonempty
    exact hz.2 (h (subset_closure hz))
  obtain ⟨d₀, hd₀⟩ := exists_codimOne_of_component (resMod ι A m₁) hne hirr.closure
    isClosed_closure hEZ (by
      intro F hF hFc hEF hFZ
      rw [hZeq] at hFZ
      rcases irr_subset_union hF hDc isClosed_closure hFZ with h | h
      · exact absurd (hEF.trans h) hnot
      · exact h)
  refine ⟨d₀, ?_, ?_⟩
  · intro i j hij
    cases i with
    | none =>
      cases j with
      | none => rfl
      | some y =>
        exfalso
        have h1 : d₀ = wx y := hij
        apply hnot
        rw [← hd₀, h1, hDS]
        exact Set.subset_iUnion (fun x : xs => closure ({(wx x).1} : Set Zs)) y
    | some x =>
      cases j with
      | none =>
        exfalso
        have h1 : wx x = d₀ := hij
        apply hnot
        rw [← hd₀, ← h1, hDS]
        exact Set.subset_iUnion (fun x : xs => closure ({(wx x).1} : Set Zs)) x
      | some y =>
        have h1 : wx x = wx y := hij
        by_contra hxy
        have hxy' : x.1 ≠ y.1 := fun h => hxy (congrArg some (Subtype.ext h))
        apply hS x.1 x.2 y.1 y.2 hxy'
        rw [← hcl x, ← hcl y, h1]
  · have hmem : ∀ z, z ∈ DSet ι xs ↔ ∃ x : xs, z ∈ closure ({(wx x).1} : Set Zs) := by
      intro z
      rw [hDS]; simp only [Set.mem_iUnion]
    rw [hZeq, ← hd₀]
    ext z
    simp only [Set.mem_union, Set.mem_iUnion, Option.exists, hmem]
    constructor
    · rintro (⟨x, hx⟩ | hz)
      · exact Or.inr ⟨x, hx⟩
      · exact Or.inl hz
    · rintro (hz | ⟨x, hx⟩)
      · exact Or.inr hz
      · exact Or.inl ⟨x, hx⟩

end KLOS.Lsim.Dense

end
