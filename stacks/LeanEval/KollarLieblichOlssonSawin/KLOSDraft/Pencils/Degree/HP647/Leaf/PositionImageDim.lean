module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.Step.ImageDim

set_option maxSynthPendingDepth 3

/-!
# `imageDim_core_closed` for the whole scheme (`U0 = X`)

Variant of `KLOS.Bertini.Step.imageDim_core_closed` in which the sections `b` generate the stalks of
`M` on all of `X` and the associated morphism `X ⟶ ℙᴺ` is surjective on stalks.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory IsLocalRing
open Stacks.ModuleStalk Stacks.ProjectiveFromSections Stacks.ProjectiveSpaceChartRatio
open Stacks.ImmersionEvaluationSurjective KLOS.Gen

universe u

namespace KLOS.HP647.Leaf

variable {k : Type u} [Field k] {X Y : Scheme.{u}} [IsIntegral Y] (f : X ⟶ Spec (.of k))
  (ι : Y ⟶ X) [IsClosedImmersion ι] [LocallyOfFiniteType (ι ≫ f)]
  {M : X.Modules} [Stacks.Ample.IsInvertibleModule X M] {N : ℕ}
  (b : Fin (N + 1) → Γ(M, ⊤))

theorem imageDim_core_closed_top (hgen : GeneratesStalks b)
    (hφ : SurjectiveOnStalks (toPolynomialModel b hgen f))
    (r : ℕ) (hr : (r : WithBot ℕ∞) ≤ topologicalKrullDim Y) :
    ∃ (i : Fin (N + 1)) (hi : ι.base (genericPoint Y) ∈ nvOpen M (b i))
      (j : Fin r → Fin (N + 1)),
        letI := functionFieldAlgebra (ι ≫ f)
        AlgebraicIndependent k (fun a => Y.presheaf.germ (ι ⁻¹ᵁ nvOpen M (b i)) (genericPoint Y) hi
          (ι.appLE (nvOpen M (b i)) (ι ⁻¹ᵁ nvOpen M (b i)) le_rfl (ratio b i (j a)))) := by
  letI := functionFieldAlgebra (ι ≫ f)
  let η : Y := genericPoint Y
  let x : X := ι.base η
  obtain ⟨i, hi⟩ := exists_mem_nvCover_of_generatesStalks b hgen x
  refine ⟨i, hi, ?_⟩
  let τ := ι.stalkMap η
  have hτsurj : Function.Surjective τ.hom := ι.stalkMap_surjective η
  have hτratio : ∀ j, τ.hom ((X.presheaf.germ (nvCover b i) x hi) (ratio b i j)) =
      (Y.presheaf.germ (ι ⁻¹ᵁ nvCover b i) η hi)
        (ι.appLE (nvCover b i) (ι ⁻¹ᵁ nvCover b i) le_rfl (ratio b i j)) := by
    intro j
    exact (germ_appLE ι (W := nvCover b i) (le_refl _) η (show η ∈ ι ⁻¹ᵁ nvCover b i from hi) hi
      (ratio b i j)).symm
  have hτbase : ∀ c : k, τ.hom (baseGerm f x c) = baseGerm (ι ≫ f) η c := by
    intro c
    have h : (ι ≫ f).appTop = f.appTop ≫ ι.appTop := rfl
    simp only [baseGerm, RingHom.comp_apply, h, CommRingCat.comp_apply]
    exact Scheme.Hom.germ_stalkMap_apply ι ⊤ η trivial _
  let τ' : X.presheaf.stalk x →+* Y.functionField := τ.hom
  have hτ'surj : Function.Surjective τ' := hτsurj
  have hτ'base : ∀ c : k, τ' (baseGerm f x c) = baseGerm (ι ≫ f) η c := hτbase
  let germX := X.presheaf.germ (nvCover b i) x hi
  let gX : {j : Fin (N + 1) // j ≠ i} → X.presheaf.stalk x := fun j => germX (ratio b i j.1)
  let gY : {j : Fin (N + 1) // j ≠ i} → Y.functionField := fun j => τ' (gX j)
  have hevalτ : ∀ r' : MvPolynomial {j : Fin (N + 1) // j ≠ i} k,
      τ' (MvPolynomial.eval₂Hom (baseGerm f x) (fun j => gX j) r') =
      MvPolynomial.eval₂Hom (baseGerm (ι ≫ f) η) (fun j => gY j) r' := by
    intro r'
    have hc : τ'.comp (baseGerm f x) = baseGerm (ι ≫ f) η := RingHom.ext hτ'base
    have h2 := MvPolynomial.comp_eval₂Hom (baseGerm f x)
      (fun j : {j : Fin (N + 1) // j ≠ i} => gX j) τ'
    exact (RingHom.congr_fun h2 r').trans
      (MvPolynomial.eval₂Hom_congr hc (funext fun j => rfl) rfl)
  have hS : ∀ a : Y.functionField, ∃ u ∈ Algebra.adjoin k (Set.range gY),
      ∃ v ∈ Algebra.adjoin k (Set.range gY), v ≠ 0 ∧ a * v = u := by
    intro a
    obtain ⟨aX, rfl⟩ := hτ'surj a
    obtain ⟨p, q, hq, hpq⟩ := exists_frac_of_surjectiveOnStalks b hgen f hφ hi aX
    have hmem : ∀ r' : MvPolynomial {j : Fin (N + 1) // j ≠ i} k,
        MvPolynomial.eval₂Hom (baseGerm (ι ≫ f) η) (fun j => gY j) r' ∈
          Algebra.adjoin k (Set.range gY) := by
      intro r'
      rw [Algebra.adjoin_range_eq_range_aeval]
      exact ⟨r', rfl⟩
    refine ⟨_, hmem p, _, hmem q, ?_, ?_⟩
    · intro h0
      have h3 := hevalτ q
      rw [h0] at h3
      exact (hq.map τ').ne_zero (by rw [h3])
    · rw [← hevalτ, ← hevalτ, ← map_mul, hpq]
  obtain ⟨e, heS, hind⟩ := exists_algebraicIndependent_of_frac (k := k)
    (K := Y.functionField) (Set.range gY) hS r (le_trdeg_functionField (ι ≫ f) r hr)
  choose j hj using fun a => heS a
  refine ⟨fun a => (j a).1, ?_⟩
  have : (fun a => Y.presheaf.germ (ι ⁻¹ᵁ nvOpen M (b i)) η hi
      (ι.appLE (nvOpen M (b i)) (ι ⁻¹ᵁ nvOpen M (b i)) le_rfl (ratio b i (j a).1))) = e := by
    funext a
    rw [← hj a]
    exact (hτratio (j a).1).symm
  rw [this]
  exact hind

end KLOS.HP647.Leaf

end
