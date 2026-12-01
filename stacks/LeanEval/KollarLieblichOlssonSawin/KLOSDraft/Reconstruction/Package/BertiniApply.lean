module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Reconstruction.Package.GoodPairs
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Reconstruction.Package.ZariskiTuple
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.ProjectiveGeometry.ZariskiBasic
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.Reduced
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Reconstruction.Package.BertiniApplyBase
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Reconstruction.Package.BertiniApplyDim
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Reconstruction.Package.RankCore
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Reconstruction.ClosedPts.Zariski

set_option maxSynthPendingDepth 3

/-!
# Applying Bertini (EF-13) to a `VeryAmpleModel`

Transport of the Zariski-open set of `κ^{N+1}` produced by `bertini_geometricallyReduced` to a
Zariski-open set of `L κ E` through the basis `b`.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry KLOS.LeanEvalDefs

universe u

namespace KLOS

variable {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X]
variable {κ : Type u} [Field κ] [Algebra κ X.functionField] {S : KStr X κ} {E : Div X}

theorem VeryAmpleModel.hyperplaneSection_eq (Mo : VeryAmpleModel S E) (ℓ : Fin (Mo.N + 1) → κ) :
    hyperplaneSection S.g (fun i => Mo.e (Mo.b i)) ℓ = Mo.e (∑ i, ℓ i • Mo.b i) := by
  unfold hyperplaneSection
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Mo.e_smul]
  rfl

/-- Bertini for `Z = X`: a general section is a geometrically reduced member. -/
theorem VeryAmpleModel.exists_open_reduced' [Infinite κ] (Mo : VeryAmpleModel S E) :
    ∃ U : Set (L κ E), IsZariskiOpen (k := κ) U ∧ U.Nonempty ∧
      ∀ f ∈ U, Mo.toSheafModel.IsReducedMember f := by
  haveI := Mo.inv
  haveI := Mo.inv'
  haveI := Mo.immersion
  haveI := locallyOfFiniteType_of_isProjectiveHom S.isProjective
  haveI := quasiCompact_of_isProjectiveHom S.isProjective
  haveI := S.geometricallyReduced
  obtain ⟨U, hU, hU0, hUp⟩ := bertini_geometricallyReduced S.g (fun i => Mo.e (Mo.b i))
    Mo.generates
  haveI : FiniteDimensional κ (L κ E) := Module.Finite.of_basis Mo.b
  refine ⟨(Mo.b.equivFun : L κ E →ₗ[κ] (Fin (Mo.N + 1) → κ)) ⁻¹' U,
    IsZariskiOpen.preimage_linear _ hU, ?_, fun f hf => ?_⟩
  · obtain ⟨ℓ, hℓ⟩ := hU0
    exact ⟨Mo.b.equivFun.symm ℓ, by
      show Mo.b.equivFun (Mo.b.equivFun.symm ℓ) ∈ U
      rw [LinearEquiv.apply_symm_apply]; exact hℓ⟩
  · have hf' : Mo.b.equivFun f ∈ U := hf
    obtain ⟨hne, hred, -⟩ := hUp _ hf'
    have hsum : ∑ i, Mo.b.equivFun f i • Mo.b i = f := Mo.b.sum_equivFun f
    refine ⟨fun h0 => hne ?_, ?_⟩
    · ext i; simp [h0]
    · rw [Mo.hyperplaneSection_eq, hsum] at hred
      exact hred

/-- 3.3.13 (2), scheme-theoretic core: for a geometrically reduced member `f` there is a good
partner `g`.  Proof: Bertini (`bertini_geometricallyReduced`) for `Z = Z(f)` with the restricted
invertible module, the restricted sections `b i |_Z` (an immersion, as `Z(f) → X → ℙᴺ`), and
`Z(g) ∩ Z(f) = Z(g|_{Z(f)})`; the second Bertini conclusion (no generic point of a component of `Z(f)`
in `Z(g)`) with Krull's Hauptidealsatz gives the dimension count `dim X - 2`. -/
theorem VeryAmpleModel.exists_good_of_reduced [CharZero κ] (hnorm : IsNormalScheme X)
    (hdim : 2 ≤ topologicalKrullDim X) (Mo : VeryAmpleModel S E) {f : L κ E}
    (hf : Mo.toSheafModel.IsReducedMember f) : ∃ g, Mo.toSheafModel.IsGoodPair f g := by
  haveI : Infinite κ := Infinite.of_injective (Nat.cast : ℕ → κ) Nat.cast_injective
  haveI : FiniteDimensional κ (L κ E) := Module.Finite.of_basis Mo.b
  haveI : CompactSpace X := compactSpace_of_isProjectiveHom S.isProjective
  obtain ⟨U, hU, hU0, hUp⟩ := Mo.bertini_restrict hf
  have h3 := Mo.three_le_finrank hdim
  let O : Set (L κ E) := (Mo.b.equivFun : L κ E →ₗ[κ] (Fin (Mo.N + 1) → κ)) ⁻¹' U
  have hO : IsZariskiOpen (k := κ) O := IsZariskiOpen.preimage_linear _ hU
  have hOne : O.Nonempty := by
    obtain ⟨ℓ, hℓ⟩ := hU0
    exact ⟨Mo.b.equivFun.symm ℓ, by
      show Mo.b.equivFun (Mo.b.equivFun.symm ℓ) ∈ U
      rw [LinearEquiv.apply_symm_apply]; exact hℓ⟩
  have hT : Submodule.span κ {f} ≠ ⊤ := by
    intro htop
    have h1 : Module.finrank κ (Submodule.span κ {f}) ≤ 1 := by
      simpa using finrank_span_le_card (R := κ) ({f} : Set (L κ E))
    rw [htop, finrank_top] at h1
    omega
  obtain ⟨g, hgO, hgT⟩ := exists_mem_not_mem_of_isZariskiOpen hO hOne hT
  set ℓ := Mo.b.equivFun g with hℓdef
  have hg : Mo.comb ℓ = g := Mo.b.sum_equivFun g
  obtain ⟨hℓ0, hred, hcomp⟩ := hUp ℓ hgO
  refine ⟨Mo.comb ℓ, ?_, ?_, ?_⟩
  · -- linear independence
    rw [hg]
    rw [LinearIndependent.pair_iff]
    intro s t hst
    by_cases ht : t = 0
    · subst ht
      simp only [zero_smul, add_zero, smul_eq_zero] at hst
      exact ⟨hst.resolve_right hf.1, rfl⟩
    · exfalso
      apply hgT
      have : g = (-(t⁻¹ * s)) • f := by
        have h2 : t • g = -(s • f) := eq_neg_of_add_eq_zero_right hst
        calc g = t⁻¹ • (t • g) := by rw [smul_smul, inv_mul_cancel₀ ht, one_smul]
          _ = _ := by rw [h2, smul_neg, smul_smul, neg_smul]
      rw [this]
      exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
  · obtain ⟨φ, hφ⟩ := Mo.base_iso f ℓ
    have : Mo.toSheafModel.baseToSpec f (Mo.comb ℓ) =
        φ.hom ≫ ((Mo.Zhyp f ℓ).subschemeι ≫ (Mo.Zf f).subschemeι ≫ S.g) := by
      rw [← Category.assoc, hφ]; rfl
    rw [this]
    have hpb : IsPullback φ.hom (φ.hom ≫ ((Mo.Zhyp f ℓ).subschemeι ≫ (Mo.Zf f).subschemeι ≫ S.g))
        ((Mo.Zhyp f ℓ).subschemeι ≫ (Mo.Zf f).subschemeι ≫ S.g) (𝟙 _) :=
      IsPullback.of_horiz_isIso ⟨by simp⟩
    exact MorphismProperty.of_isPullback (P := @GeometricallyReduced) hpb hred
  · intro Z hZ
    have hg0 : Mo.comb ℓ ≠ 0 := by
      rw [hg]; intro h0; exact hgT (h0 ▸ Submodule.zero_mem _)
    refine le_antisymm ?_ ?_
    · exact Mo.toSheafModel.dim_add_two_le_of_base hf.1 (fun η hη hmem =>
        hcomp η hη ((Mo.mem_support_Zhyp_iff f ℓ η).2 hmem)) hZ
    · exact Mo.toSheafModel.dim_ge_of_mem_irreducibleComponents_base hf.1 hg0 hZ

/-- 3.3.13 (2): for geometrically reduced `f`, the `g` with `(f, g)` good contain a nonempty open
set (slice of the open set of good pairs, nonempty by `exists_good_of_reduced`). -/
theorem VeryAmpleModel.exists_open_good' [CharZero κ] (hnorm : IsNormalScheme X)
    (hdim : 2 ≤ topologicalKrullDim X) (Mo : VeryAmpleModel S E) {f : L κ E}
    (hf : Mo.toSheafModel.IsReducedMember f) :
    ∃ U : Set (L κ E), IsZariskiOpen (k := κ) U ∧ U.Nonempty ∧
      ∀ g ∈ U, Mo.toSheafModel.IsGoodPair f g := by
  have hG := Mo.toSheafModel.isZariskiOpen_goodPairs hnorm hdim
  haveI : FiniteDimensional κ (L κ E × L κ E) := finiteDimensional_of_isZariskiOpen hG
  haveI : FiniteDimensional κ (L κ E) :=
    Module.Finite.of_surjective (LinearMap.fst κ (L κ E) (L κ E)) LinearMap.fst_surjective
  obtain ⟨g, hg⟩ := Mo.exists_good_of_reduced hnorm hdim hf
  refine ⟨{x | (LinearMap.inr κ (L κ E) (L κ E)) x + (f, 0) ∈
      {p : L κ E × L κ E | Mo.toSheafModel.IsGoodPair p.1 p.2}},
    IsZariskiOpen.preimage_affine hG _ _, ⟨g, ?_⟩, fun x hx => ?_⟩
  · simpa using hg
  · simpa using hx

end KLOS

end
