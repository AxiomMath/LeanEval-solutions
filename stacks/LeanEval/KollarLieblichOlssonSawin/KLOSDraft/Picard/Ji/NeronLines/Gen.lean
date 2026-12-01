module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.Ji.NeronLines.Chart
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.Ji.NeronLines.BaseChange

set_option maxSynthPendingDepth 3

/-!
# The generic line `𝔸¹_K ⟶ 𝔸¹_R` over `K = Frac R`

Maps of spectra for `R ⟶ R[X]`, `R ⟶ K`, `R[X] ⟶ K[X]`, `K ⟶ K[X]` and the pullback square.
Also the `n`-dimensional chart `chartR : Spec R[X] ⟶ ℙⁿ⁺¹` for `R = k[x₁,…,x_n]`.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Polynomial

universe u

namespace KLOS.Ji

section
variable (R : Type u) [CommRing R]

/-- `Spec R[X] ⟶ Spec R`. -/
def specPr : Spec (CommRingCat.of R[X]) ⟶ Spec (CommRingCat.of R) :=
  Spec.map (CommRingCat.ofHom (algebraMap R R[X]))

variable [IsDomain R]

/-- The generic point `Spec Frac R ⟶ Spec R`. -/
def specGen : Spec (CommRingCat.of (FractionRing R)) ⟶ Spec (CommRingCat.of R) :=
  Spec.map (CommRingCat.ofHom (algebraMap R (FractionRing R)))

/-- `Spec K[X] ⟶ Spec R[X]` (`K = Frac R`). -/
def specFK : Spec (CommRingCat.of (FractionRing R)[X]) ⟶ Spec (CommRingCat.of R[X]) :=
  Spec.map (CommRingCat.ofHom (Polynomial.mapRingHom (algebraMap R (FractionRing R))))

/-- `Spec K[X] ⟶ Spec K`. -/
def specPrK : Spec (CommRingCat.of (FractionRing R)[X]) ⟶ Spec (CommRingCat.of (FractionRing R)) :=
  Spec.map (CommRingCat.ofHom (algebraMap (FractionRing R) (FractionRing R)[X]))

theorem isPullback_specFK : IsPullback (specFK R) (specPrK R) (specPr R) (specGen R) := by
  have h := CommRingCat.isPushout_of_isPushout R (FractionRing R) R[X] (FractionRing R)[X]
  exact (isPullback_SpecMap_of_isPushout _ _ _ _ h).flip

/-- A nonempty open immersion into `Spec R[X]` has nonempty base change to the generic line. -/
theorem nonempty_pullback_specFK {U0 : Scheme.{u}} (j0 : U0 ⟶ Spec (CommRingCat.of R[X]))
    [IsOpenImmersion j0] [Nonempty U0] : Nonempty (pullback j0 (specFK R) : Scheme.{u}) := by
  obtain ⟨u⟩ := ‹Nonempty U0›
  let x₀ : Spec (CommRingCat.of R[X]) := (⊥ : PrimeSpectrum R[X])
  have hx : x₀ ∈ Set.range j0 := by
    have hs : x₀ ⤳ j0 u := by
      exact (PrimeSpectrum.le_iff_specializes (⊥ : PrimeSpectrum R[X])
        (j0 u : PrimeSpectrum R[X])).1 bot_le
    exact hs.mem_open j0.isOpenEmbedding.isOpen_range ⟨u, rfl⟩
  obtain ⟨v, hv⟩ := hx
  have hy : specFK R ((⊥ : PrimeSpectrum (FractionRing R)[X]) : Spec (CommRingCat.of
      (FractionRing R)[X])) = x₀ := by
    show PrimeSpectrum.comap (Polynomial.mapRingHom (algebraMap R (FractionRing R)))
      (⊥ : PrimeSpectrum (FractionRing R)[X]) = (⊥ : PrimeSpectrum R[X])
    apply PrimeSpectrum.ext
    simp only [PrimeSpectrum.comap_asIdeal, PrimeSpectrum.asIdeal_bot]
    rw [← RingHom.ker_eq_comap_bot]
    rw [(RingHom.injective_iff_ker_eq_bot _).mp]
    exact Polynomial.map_injective _ (IsFractionRing.injective R (FractionRing R))
  obtain ⟨z, -, -⟩ := Scheme.Pullback.exists_preimage_pullback (f := j0) (g := specFK R) v _
    (hv.trans hy.symm)
  exact ⟨z⟩

end

variable (k : Type u) [Field k] (n : ℕ)

/-- `k[x₁,…,x_{n+1}] ≅ k[x₁,…,x_n][X]` as `k`-algebras. -/
def eR : MvPolynomial (Fin (n + 1)) k ≃ₐ[k] Polynomial (MvPolynomial (Fin n) k) :=
  MvPolynomial.finSuccEquiv k n

/-- The chart `Spec k[x₁,…,x_n][X] ⟶ ℙⁿ⁺¹`. -/
def chartR : Spec (CommRingCat.of (Polynomial (MvPolynomial (Fin n) k))) ⟶ Pn k (n + 1) :=
  chartOf (eR k n)

instance : IsOpenImmersion (chartR k n) := by
  unfold chartR chartOf
  have : IsIso (Spec.map (CommRingCat.ofHom (eR k n).toRingEquiv.toRingHom)) :=
    inferInstanceAs (IsIso (Spec.map (RingEquiv.toCommRingCatIso (eR k n).toRingEquiv).hom))
  infer_instance

private instance chartR_iso : IsIso (Spec.map (CommRingCat.ofHom (eR k n).toRingEquiv.toRingHom)) :=
  inferInstanceAs (IsIso (Spec.map (RingEquiv.toCommRingCatIso (eR k n).toRingEquiv).hom))

theorem chartR_comp : chartR k n ≫ Pn.toSpec k (n + 1) =
    Spec.map (CommRingCat.ofHom (algebraMap k (Polynomial (MvPolynomial (Fin n) k)))) := by
  unfold chartR chartOf
  rw [Category.assoc, chart_comp, ← Spec.map_comp]
  congr 1
  refine CommRingCat.hom_ext (RingHom.ext fun x => ?_)
  exact (eR k n).commutes x

theorem chartR_denseRange : DenseRange (chartR k n).base := by
  unfold chartR chartOf
  rw [Scheme.Hom.comp_base, TopCat.coe_comp]
  exact (chart_denseRange (k := k) (m := n + 1)).comp
    (Scheme.Hom.surjective (Spec.map (CommRingCat.ofHom (eR k n).toRingEquiv.toRingHom))).denseRange
    (chart k (n + 1)).base.hom.continuous

theorem chartR_not_surjective : ¬ Function.Surjective (chartR k n).base := by
  intro h
  apply chart_not_surjective (k := k) (m := n + 1) (by omega)
  unfold chartR chartOf at h
  rw [Scheme.Hom.comp_base, TopCat.coe_comp] at h
  exact Function.Surjective.of_comp h

/-- `K = Frac k[x₁,…,x_n]` is essentially of finite type over `ℚ`. -/
theorem essFiniteType_fractionRing [CharZero k] (hk : Algebra.EssFiniteType ℚ k) :
    Algebra.EssFiniteType ℚ (FractionRing (MvPolynomial (Fin n) k)) := by
  haveI : Algebra.EssFiniteType ℚ (MvPolynomial (Fin n) k) :=
    Algebra.EssFiniteType.comp ℚ k (MvPolynomial (Fin n) k)
  haveI := IsScalarTower.of_algebraMap_eq' (R := ℚ) (S := MvPolynomial (Fin n) k)
    (A := FractionRing (MvPolynomial (Fin n) k)) (RingHom.ext_rat _ _)
  haveI : Algebra.EssFiniteType (MvPolynomial (Fin n) k)
      (FractionRing (MvPolynomial (Fin n) k)) :=
    Algebra.EssFiniteType.of_isLocalization _ (nonZeroDivisors (MvPolynomial (Fin n) k))
  exact Algebra.EssFiniteType.comp ℚ (MvPolynomial (Fin n) k) _

end KLOS.Ji

end
