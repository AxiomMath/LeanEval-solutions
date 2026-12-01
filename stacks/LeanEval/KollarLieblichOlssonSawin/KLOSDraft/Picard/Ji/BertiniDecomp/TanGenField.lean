module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.Ji.BertiniDecomp.TanSections
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.Ji.Main
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Gen.Frac
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.Jouanolou.GeometryProofs.Ratio

set_option maxSynthPendingDepth 3

/-!
# The function field of a variety with a very ample `L₀` (WP3)

* `adjoin_ratios_eq_top` (WP3): `K(X)` is generated over `k` by the ratios `σ/z` of sections of a
  very ample `L₀`.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite Stacks.Ample KLOS.Bertini KLOS.Bertini.Jouanolou
  KLOS.LeanEvalDefs
open Stacks.ProjectiveFromSections Stacks.ProjectiveSpaceChartRatio
open Stacks.ImmersionEvaluationSurjective

universe u

namespace KLOS.Ji.Tan

variable {X : Scheme.{u}} {k : Type u} [Field k] {f : X ⟶ Spec (.of k)}
  {L : X.Modules} [IsInvertibleModule X L]

/-- **WP3.**  If `L` is very ample over `k` (a closed immersion `X → ℙᴺ_k` by global sections of
`L`) and `z ∈ Γ(L)` does not vanish at the generic point, then the function field `K(X)` is
generated over `k` by the ratios `σ/z`, `σ ∈ Γ(L)`.
Proof idea: for the very ample family `s_i` (nonvanishing at η for some `i₀`), the closed
immersion is surjective on stalks (`Stacks.ImmersionEvaluationSurjective.surjectiveOnStalks_toPolynomialModel`),
the stalk of `ℙᴺ` at the image of `η` is a localization of `k[Y_j]` (`Y_j ↦ s_j/s_{i₀}`), so every
element of `K(X) = 𝒪_{X,η}` is a quotient of polynomials in the ratios `s_j/s_{i₀}`; and
`s_j/z = (s_j/s_{i₀})/(z/s_{i₀})`. -/
theorem adjoin_ratios_eq_top [IsIntegral X] [LocallyOfFiniteType f] (h : IsVeryAmpleModule f L)
    (z : Γ(L, ⊤)) (hz : genericPoint X ∉ KLOS.Bertini.zeroLocus L z) :
    letI := KLOS.functionFieldAlgebra f
    IntermediateField.adjoin k {τ : X.functionField | ∃ σ : Γ(L, ⊤), IsRatio (L := L) z σ τ} = ⊤ := by
  letI := KLOS.functionFieldAlgebra f
  obtain ⟨N, s, hs, hcl⟩ := h
  set E := IntermediateField.adjoin k
    {τ : X.functionField | ∃ σ : Γ(L, ⊤), IsRatio (L := L) z σ τ} with hE
  have hφ : SurjectiveOnStalks (toPolynomialModel s hs f) := by
    unfold toPolynomialModel
    infer_instance
  rw [Ratio.mem_zeroLocus_iff, not_not] at hz
  obtain ⟨i, hi⟩ := exists_mem_nvCover_of_generatesStalks s hs (genericPoint X)
  -- the ratios `s_j / s_i` as elements of `K(X)`
  set ρ : Fin (N + 1) → X.functionField := fun j =>
    X.presheaf.germ (nvCover s i) (genericPoint X) hi (ratio s i j) with hρ
  have hρ1 : ρ i = 1 := by simp [hρ]
  have hA : ∀ j, IsRatio (L := L) (s i) (s j) (ρ j) := fun j =>
    ⟨nvCover s i, hi, ratio s i j, ratio_smul s i j, rfl⟩
  have hB : IsRatio (L := L) (s i) z
      (X.presheaf.germ (nvOpen L (s i)) (genericPoint X) hi
        (div (s i) le_rfl (resT (nvOpen L (s i)) z))) :=
    ⟨nvOpen L (s i), hi, _, div_smul _ _ _, rfl⟩
  set ρz := X.presheaf.germ (nvOpen L (s i)) (genericPoint X) hi
    (div (s i) le_rfl (resT (nvOpen L (s i)) z)) with hρz
  have hρzu : IsUnit ρz :=
    (Stacks.AmpleAffineAvoidance.mem_nonvanishingLocus_iff_isUnit_of_smul
      (M := L) (a := s i) (t := z) (U := nvOpen L (s i)) le_rfl
      (f := div (s i) le_rfl (resT (nvOpen L (s i)) z)) (div_smul _ _ _).symm hi).mp hz
  have hρz0 : ρz ≠ 0 := hρzu.ne_zero
  have hτ : ∀ j, ρ j / ρz ∈ E := fun j =>
    IntermediateField.subset_adjoin k _ ⟨s j, Ratio.isRatio_div hB (hA j) hρz0⟩
  have hρzE : ρz⁻¹ ∈ E := by simpa [hρ1] using hτ i
  have hρE : ∀ j, ρ j ∈ E := fun j => by
    have : ρ j = (ρ j / ρz) * (ρz⁻¹)⁻¹ := by field_simp
    rw [this]
    exact E.mul_mem (hτ j) (E.inv_mem hρzE)
  have hbg : baseGerm f (genericPoint X) = algebraMap k X.functionField := rfl
  have hev : ∀ p : MvPolynomial {j : Fin (N + 1) // j ≠ i} k,
      MvPolynomial.eval₂Hom (baseGerm f (genericPoint X))
        (fun j => X.presheaf.germ (nvCover s i) (genericPoint X) hi (ratio s i j.1)) p ∈ E := by
    intro p
    induction p using MvPolynomial.induction_on with
    | C c => rw [MvPolynomial.eval₂Hom_C, hbg]; exact E.algebraMap_mem c
    | add p q hp hq => rw [map_add]; exact E.add_mem hp hq
    | mul_X p j hp => rw [map_mul, MvPolynomial.eval₂Hom_X']; exact E.mul_mem hp (hρE j.1)
  refine top_unique fun κ _ => ?_
  obtain ⟨p, q, hq, hpq⟩ := KLOS.Gen.exists_frac_of_surjectiveOnStalks s hs f hφ hi κ
  have hq0 := hq.ne_zero
  have : κ = MvPolynomial.eval₂Hom (baseGerm f (genericPoint X))
        (fun j => X.presheaf.germ (nvCover s i) (genericPoint X) hi (ratio s i j.1)) p *
      (MvPolynomial.eval₂Hom (baseGerm f (genericPoint X))
        (fun j => X.presheaf.germ (nvCover s i) (genericPoint X) hi (ratio s i j.1)) q)⁻¹ := by
    rw [← hpq]; field_simp
  rw [this]
  exact E.mul_mem (hev p) (E.inv_mem (hev q))

end KLOS.Ji.Tan

end
