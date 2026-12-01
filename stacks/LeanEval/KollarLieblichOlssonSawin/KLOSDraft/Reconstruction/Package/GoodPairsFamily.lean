module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Reconstruction.Package.ZariskiScheme
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Reconstruction.Package.FamilyDivisor
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Reconstruction.Package.FamilyPairMain
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Reconstruction.Package.GoodPairsGlue
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.LinearSystems.SheafBridge
public import StacksFrontier.AlgebraicGeometry.MoreMorphisms.ReducedFibre.OpenLocus
public import StacksFrontier.AlgebraicGeometry.Morphisms.FibreDimension.UpperSemicontinuity

set_option maxSynthPendingDepth 3

/-!
# The universal families behind N3.3.a

Fix a `SheafModel` `Mo` and a `κ`-basis `b` of `L κ E`.  Over `𝔸ⁿ_κ = Spec κ[x₁, …, xₙ]`
(coordinates of the basis) the *universal section* `s = Σ xᵢ bᵢ` of `𝒪(E)` has zero scheme
`𝒵 ⊂ X × 𝔸ⁿ`; its fibre over the `κ`-point `c` is `Z(Σ cᵢ bᵢ)`.  We only record the existence
and the properties of these families that are used (KLOS N3.3.a):

* `exists_universalDivisor`: `𝒵 → 𝔸ⁿ ∖ {0}` is flat (relative effective Cartier divisor:
  `s_c ≠ 0` is a nonzerodivisor on the integral geometric fibre `X_{κ(y)}`), proper, f.p.
* `exists_pairFamily`: over `𝔸²ⁿ` the families `𝒟 = Z(s_f)` and `ℬ = Z(s_f) ∩ Z(s_g)`; `ℬ → 𝔸²ⁿ`
  is flat over every open on which `𝒟` has geometrically reduced fibres and `ℬ` has fibres of
  dimension `≤ dim X - 2` (local flatness criterion: `s_g` is a nonzerodivisor on the reduced,
  hence `S₁`, fibres of `𝒟`).
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry KLOS.LeanEvalDefs

universe u

namespace KLOS

variable {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X]
variable {κ : Type u} [Field κ] [Algebra κ X.functionField] {S : KStr X κ} {E : Div X}

/-- `L κ E` is finite dimensional (global sections of a coherent module on a proper `κ`-scheme). -/
theorem SheafModel.finiteDimensional (Mo : SheafModel S E) : FiniteDimensional κ (L κ E) := by
  classical
  haveI := isProper_of_isProjectiveHom S.isProjective
  haveI : Mo.M.IsCoherent :=
    Stacks.AlgebraicGeometry.CoherenceCriteria.isCoherent_of_isInvertible X Mo.M
  have hfd := forall_finiteDimensional_cohomologyOverField_of_isProper κ S.g Mo.M inferInstance 0
  let W := (restrictScalarsOverBase κ S.g).obj
    ((SheafOfModules.evaluation X.ringCatSheaf (Opposite.op (⊤ : X.Opens))).obj Mo.M)
  haveI : FiniteDimensional κ W :=
    LinearEquiv.finiteDimensional (cohomologyOverFieldZeroLinearIso κ S.g Mo.M).toLinearEquiv
  obtain ⟨T, hT⟩ := Module.finite_def.1 (inferInstance : Module.Finite κ W)
  let e : L κ E ≃+ W := Mo.e
  have hsm : ∀ (c : κ) (w : W), e.symm (c • w) = c • e.symm w := by
    intro c w
    apply e.injective
    have h := Mo.e_smul c (e.symm w)
    have h1 : Mo.e (e.symm w) = w := e.apply_symm_apply w
    rw [h1] at h
    have hc : ((Scheme.ΓSpecIso (.of κ)).inv ≫ S.g.appLE ⊤ ⊤ (by simp)).hom c = S.alg κ c := by
      simp [KStr.alg, Scheme.Hom.appLE]; rfl
    have h2 : c • w = S.alg κ c • (show Γ(Mo.M, ⊤) from w) := by
      rw [← hc]; rfl
    exact (e.apply_symm_apply (c • w)).trans (h2.trans h.symm)
  refine ⟨⟨T.image e.symm, ?_⟩⟩
  rw [eq_top_iff]
  intro ℓ _
  have hℓ : e ℓ ∈ Submodule.span κ (T : Set W) := by rw [hT]; trivial
  have : ∀ w ∈ Submodule.span κ (T : Set W), e.symm w ∈ Submodule.span κ
      ((T.image e.symm : Finset (L κ E)) : Set (L κ E)) := by
    intro w hw
    induction hw using Submodule.span_induction with
    | mem x hx => exact Submodule.subset_span (Finset.mem_coe.2 (Finset.mem_image_of_mem _ hx))
    | zero => simp
    | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
    | smul c x _ hx => rw [hsm]; exact Submodule.smul_mem _ _ hx
  simpa using this _ hℓ

/-- (A) The universal divisor over `𝔸ⁿ ∖ {0}`: flat, proper, of finite presentation, with the zero
scheme of `Σ cᵢ bᵢ` as fibre at the `κ`-point `c`. -/
theorem SheafModel.exists_universalDivisor (Mo : SheafModel S E) {n : ℕ}
    (b : Module.Basis (Fin n) κ (L κ E)) :
    ∃ (Z : Scheme.{u}) (π : Z ⟶ (punctured κ n : Scheme.{u})),
      IsProper π ∧ FinitePresentation π ∧ Flat π ∧
      ∀ (c : Fin n → κ) (hc : pointOfCoords c ∈ punctured κ n),
        GeometricallyReduced (π.fiberToSpecResidueField ⟨pointOfCoords c, hc⟩) ↔
          GeometricallyReduced (Mo.zeroToSpec (sectionOfCoords b c)) := by
  haveI : IsProper S.g := isProper_of_isProjectiveHom S.isProjective
  haveI : LocallyOfFiniteType S.g := locallyOfFiniteType_of_isProjectiveHom S.isProjective
  have hcomb : ∀ c : Fin n → κ, Mo.e (sectionOfCoords b c) =
      ∑ i, Family.algOf S.g (c i) • Mo.e (b i) := fun c => by
    unfold sectionOfCoords
    rw [map_sum]
    exact Finset.sum_congr rfl fun i _ => Mo.e_smul (c i) (b i)
  have hind : Family.IndepSections S.g Mo.M (fun i => Mo.e (b i)) := by
    intro c hc0
    have h1 : Mo.e (sectionOfCoords b c) = Mo.e 0 := by rw [hcomb, map_zero]; exact hc0
    have h2 := Mo.e.injective h1
    have h3 : ∑ i, c i • b i = 0 := h2
    exact funext fun i => (Fintype.linearIndependent_iff.1 b.linearIndependent c h3 i)
  obtain ⟨Z, π, h1, h2, h3, h4⟩ := Family.exists_universalDivisor_generic S.geometricallyReduced
    S.geometricallyIrreducible hind
  refine ⟨Z, π, h1, h2, h3, fun c hc => ?_⟩
  have key : ∀ s s' : Γ(Mo.M, ⊤), s = s' →
      (GeometricallyReduced ((zeroScheme X Mo.M s).subschemeι ≫ S.g) ↔
        GeometricallyReduced ((zeroScheme X Mo.M s').subschemeι ≫ S.g)) := by
    rintro s _ rfl
    exact Iff.rfl
  exact (h4 c hc).trans (key _ _ (hcomb c).symm)

/-- (B) The families `𝒟 = Z(s_f)` and `ℬ = Z(s_f) ∩ Z(s_g)` over `𝔸²ⁿ`, their fibres at `κ`-points,
and the flatness of `ℬ` where `𝒟` is geometrically reduced and `ℬ` has small fibres. -/
theorem SheafModel.exists_pairFamily (Mo : SheafModel S E) {n : ℕ}
    (b : Module.Basis (Fin n) κ (L κ E)) :
    ∃ (D : Scheme.{u}) (πD : D ⟶ Spec (CommRingCat.of (MvPolynomial (Fin (n + n)) κ)))
      (B : Scheme.{u}) (πB : B ⟶ Spec (CommRingCat.of (MvPolynomial (Fin (n + n)) κ))),
      IsProper πD ∧ FinitePresentation πD ∧ IsProper πB ∧ FinitePresentation πB ∧
      Flat (πD ∣_ (puncturedFst κ n)) ∧
      (∀ c : Fin (n + n) → κ,
        (GeometricallyReduced (πD.fiberToSpecResidueField (pointOfCoords c)) ↔
          GeometricallyReduced (Mo.zeroToSpec (pairOfCoords b c).1)) ∧
        (GeometricallyReduced (πB.fiberToSpecResidueField (pointOfCoords c)) ↔
          GeometricallyReduced (Mo.baseToSpec (pairOfCoords b c).1 (pairOfCoords b c).2)) ∧
        πB.fiberDimension (pointOfCoords c) =
          topologicalKrullDim (Mo.base (pairOfCoords b c).1 (pairOfCoords b c).2)) ∧
      ∀ U : (Spec (CommRingCat.of (MvPolynomial (Fin (n + n)) κ))).Opens, U ≤ puncturedFst κ n →
        (∀ y ∈ U, GeometricallyReduced (πD.fiberToSpecResidueField y) ∧
          πB.fiberDimension y + 2 ≤ topologicalKrullDim X) → Flat (πB ∣_ U) := by
  haveI : IsProper S.g := isProper_of_isProjectiveHom S.isProjective
  haveI : LocallyOfFiniteType S.g := locallyOfFiniteType_of_isProjectiveHom S.isProjective
  have hcomb : ∀ c : Fin n → κ, Mo.e (sectionOfCoords b c) =
      ∑ i, Family.algOf S.g (c i) • Mo.e (b i) := fun c => by
    unfold sectionOfCoords
    rw [map_sum]
    exact Finset.sum_congr rfl fun i _ => Mo.e_smul (c i) (b i)
  have hind : Family.IndepSections S.g Mo.M (fun i => Mo.e (b i)) := by
    intro c hc0
    have h1 : Mo.e (sectionOfCoords b c) = Mo.e 0 := by rw [hcomb, map_zero]; exact hc0
    have h2 := Mo.e.injective h1
    have h3 : ∑ i, c i • b i = 0 := h2
    exact funext fun i => (Fintype.linearIndependent_iff.1 b.linearIndependent c h3 i)
  obtain ⟨D, πD, B, πB, h1, h2, h3, h4, h5, h6, h7⟩ := Family.exists_pairFamily_generic
    S.geometricallyReduced S.geometricallyIrreducible hind (puncturedFst κ n) (fun t ht => by
      by_contra hcon
      push Not at hcon
      exact ht ((PrimeSpectrum.mem_zeroLocus _ _).2 (Set.range_subset_iff.2 hcon)))
  refine ⟨D, πD, B, πB, h1, h2, h3, h4, h5, fun c => ?_, h7⟩
  exact h6 c (Mo.e (pairOfCoords b c).1) (Mo.e (pairOfCoords b c).2)
    (hcomb (fun i => c (Fin.castAdd n i))) (hcomb (fun i => c (Fin.natAdd n i)))


end KLOS

end
