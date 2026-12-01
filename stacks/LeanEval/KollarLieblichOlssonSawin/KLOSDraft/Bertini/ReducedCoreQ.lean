module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.ReducedCoreField
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.ReducedCoreQChart
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.ReducedCoreQDichotomy
public import Mathlib.RingTheory.Ideal.MinimalPrime.Noetherian

set_option maxSynthPendingDepth 3

/-!
# Nilpotents of the Frobenius-twisted universal hyperplane section are torsion

`Q_q := R[z_i : i ∈ ι]/(∑ zᵢ^q gᵢ)` is the "`q`-th Frobenius twist" of the universal hyperplane
section of `Spec R`.  If `F` is algebraically closed, `R` a reduced finite type `F`-algebra with
`g j` a unit and `ChartUnramified F g j hj`, then for `q` a power of the exponential characteristic of `F`
every nilpotent element of `Q_q` is killed by a nonzero polynomial of `F[z]` (equivalently:
`Q_q` localized at `F[z] ∖ 0` is reduced).  See `ReducedCore` for the use.

Proof sketch: see the module docstring of `KLOSDraft.Bertini.ReducedCore`.  In the chart
`gⱼ = 1`, `Q_q ≅ R[z_{≠j}][X]/(X^q + c)` with `X = z_j`, `c = ∑_{i≠j} gᵢ zᵢ^q`, is free over
`R[z_{≠j}]` with the monic polynomial `X^q + c`; embed `R ↪ ∏_ζ κ(ζ)`, and use
`KLOS.not_isPthPower_sum_pow`, `KLOS.perfectRing_of_formallyUnramified_of_mem_range_frobenius`
and `KLOS.isAlgebraic_of_perfectRing_of_essFiniteType`; the zero-dimensional components
(`κ(ζ) = F`) are killed by the polynomial `z_j + ∑ ḡᵢ^{1/q} zᵢ`.
-/

@[expose] public noncomputable section

universe u

namespace KLOS

section chart

open Polynomial

variable {R : Type*} [CommRing R] {ι : Type} [Fintype ι] [DecidableEq ι]
  (g : ι → R) (j : ι) (hj : IsUnit (g j)) (q : ℕ)

/-- `MvPolynomial ι R → (L[X] ⧸ (X ^ q + φ c))`, `X j ↦ X`, `Xᵢ ↦ φ Xᵢ` (`i ≠ j`). -/
def chartψ {L : Type*} [CommRing L] (φ : MvPolynomial {i // i ≠ j} R →+* L) :
    MvPolynomial ι R →+* AdjoinRoot ((chartPoly j g hj q).map φ) :=
  (AdjoinRoot.mk _).comp ((Polynomial.mapRingHom φ).comp (chartEquiv R j).toRingHom)

variable {L : Type*} [CommRing L] (φ : MvPolynomial {i // i ≠ j} R →+* L)

lemma chartψ_eq_zero_iff (a : MvPolynomial ι R) :
    chartψ g j hj q φ a = 0 ↔ (chartPoly j g hj q).map φ ∣ (chartEquiv R j a).map φ :=
  AdjoinRoot.mk_eq_zero

lemma chartψ_C (r : R) :
    chartψ g j hj q φ (MvPolynomial.C r) = AdjoinRoot.of _ (φ (MvPolynomial.C r)) := by
  change AdjoinRoot.mk _ (Polynomial.map φ (chartEquiv R j (MvPolynomial.C r))) = _
  rw [chartEquiv_C, Polynomial.map_C, AdjoinRoot.mk_C]

lemma chartψ_Phi :
    chartψ g j hj q φ (∑ i, MvPolynomial.X i ^ q * MvPolynomial.C (g i)) = 0 := by
  rw [chartψ_eq_zero_iff, chartEquiv_Phi j g hj q, Polynomial.map_mul]
  exact dvd_mul_left _ _

lemma chartψ_of_mem {a : MvPolynomial ι R}
    (ha : a ∈ Ideal.span {∑ i, MvPolynomial.X i ^ q * MvPolynomial.C (g i)}) :
    chartψ g j hj q φ a = 0 := by
  obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton.1 ha
  rw [map_mul, chartψ_Phi, zero_mul]

end chart

/-- The map `MvPolynomial {i // i ≠ j} R → Frac((Frac (R ⧸ ζ))[z])`. -/
abbrev chartφ {R : Type*} [CommRing R] {ι : Type} (j : ι) (ζ : Ideal R) :
    MvPolynomial {i // i ≠ j} R →+*
      FractionRing (MvPolynomial {i // i ≠ j} (FractionRing (R ⧸ ζ))) :=
  (algebraMap _ _).comp (MvPolynomial.map (algebraMap R (FractionRing (R ⧸ ζ))))

theorem exists_poly_kill_at_minimalPrime
    {F : Type u} [Field F] [IsAlgClosed F] {R : Type u} [CommRing R] [Algebra F R]
    [Algebra.FiniteType F R] {ι : Type} [Fintype ι] [DecidableEq ι]
    (g : ι → R) (j : ι) (hj : IsUnit (g j)) (hu : ChartUnramified F g j hj)
    (q : ℕ) (hq : ∃ e : ℕ, q = (ringExpChar F) ^ e) (hq0 : q ≠ 0)
    (a : MvPolynomial ι R) (m : ℕ)
    (hm : a ^ m ∈ Ideal.span {∑ i, MvPolynomial.X i ^ q * MvPolynomial.C (g i)})
    (ζ : Ideal R) (hζ : ζ ∈ minimalPrimes R) :
    ∃ t : MvPolynomial ι F, t ≠ 0 ∧
      chartψ g j hj q (chartφ j ζ) (MvPolynomial.map (algebraMap F R) t * a) = 0 := by
  classical
  haveI : ζ.IsPrime := Ideal.minimalPrimes_isPrime hζ
  have hFκ : ∀ x : F, algebraMap R (FractionRing (R ⧸ ζ)) (algebraMap F R x) =
      algebraMap F (FractionRing (R ⧸ ζ)) x := by
    intro x
    rw [IsScalarTower.algebraMap_apply R (R ⧸ ζ) (FractionRing (R ⧸ ζ)),
      IsScalarTower.algebraMap_apply F (R ⧸ ζ) (FractionRing (R ⧸ ζ)),
      Ideal.Quotient.algebraMap_eq, Ideal.Quotient.mk_algebraMap]
  have hu' : (MvPolynomial.aeval (fun i : {i // i ≠ j} =>
      algebraMap R (FractionRing (R ⧸ ζ)) (g i * ↑hj.unit⁻¹)) :
        MvPolynomial {i // i ≠ j} F →ₐ[F] FractionRing (R ⧸ ζ)).toRingHom.FormallyUnramified := by
    have : (MvPolynomial.aeval (fun i : {i // i ≠ j} =>
        algebraMap R (FractionRing (R ⧸ ζ)) (g i * ↑hj.unit⁻¹)) :
          MvPolynomial {i // i ≠ j} F →ₐ[F] FractionRing (R ⧸ ζ)).toRingHom =
        (algebraMap R (FractionRing (R ⧸ ζ))).comp (chartMap F g j hj).toRingHom := by
      apply MvPolynomial.ringHom_ext
      · intro x; simp [hFκ]
      · intro i; simp [chartMap]
    rw [this]
    refine RingHom.FormallyUnramified.comp hu ?_
    rw [IsScalarTower.algebraMap_eq R (R ⧸ ζ) (FractionRing (R ⧸ ζ))]
    exact RingHom.FormallyUnramified.comp
      (RingHom.FormallyUnramified.of_surjective Ideal.Quotient.mk_surjective)
      (RingHom.formallyUnramified_algebraMap.2
        (Algebra.FormallyUnramified.of_isLocalization (nonZeroDivisors (R ⧸ ζ))))
  rcases chart_dichotomy (F := F) (κ := FractionRing (R ⧸ ζ)) _ hu' q hq with hsurj | hirr
  · choose b hb using fun i => hsurj (algebraMap R (FractionRing (R ⧸ ζ)) (g i))
    refine ⟨∑ i, MvPolynomial.X i ^ q * MvPolynomial.C (b i), ?_, ?_⟩
    · intro h0
      have hbj : b j ≠ 0 := by
        intro h
        have := (hj.map (algebraMap R (FractionRing (R ⧸ ζ)))).ne_zero
        rw [← hb j, h, map_zero] at this
        exact this rfl
      apply hbj
      have := congrArg (MvPolynomial.eval (Pi.single j 1)) h0
      simpa [Finset.sum_eq_single j, Pi.single_apply, zero_pow hq0] using this
    · rw [map_mul]
      convert zero_mul (chartψ g j hj q (chartφ j ζ) a)
      rw [← chartψ_Phi g j hj q (chartφ j ζ)]
      simp only [map_sum, map_mul, map_pow, MvPolynomial.map_X, MvPolynomial.map_C]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [chartψ_C, chartψ_C]
      simp [hFκ, hb]
  · refine ⟨1, one_ne_zero, ?_⟩
    rw [map_one, one_mul]
    have hpoly : (chartPoly j g hj q).map (chartφ j ζ) =
        Polynomial.X ^ q + Polynomial.C (algebraMap (MvPolynomial {i // i ≠ j} (FractionRing (R ⧸ ζ)))
          (FractionRing (MvPolynomial {i // i ≠ j} (FractionRing (R ⧸ ζ))))
          (∑ i : {i // i ≠ j}, MvPolynomial.C (algebraMap R (FractionRing (R ⧸ ζ)) (g i * ↑hj.unit⁻¹)) *
            MvPolynomial.X i ^ q)) := by
      rw [chartPoly, Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C]
      congr 2
      simp only [chartConst, chartφ, RingHom.comp_apply, map_sum, map_mul, map_pow,
        MvPolynomial.map_C, MvPolynomial.map_X]
    haveI : Fact (Irreducible ((chartPoly j g hj q).map (chartφ j ζ))) := ⟨hpoly ▸ hirr⟩
    have hnil : IsNilpotent (chartψ g j hj q (chartφ j ζ) a) :=
      ⟨m, by rw [← map_pow]; exact chartψ_of_mem g j hj q _ hm⟩
    exact hnil.eq_zero


theorem nilpotent_quotient_annihilated_by_poly
    {F : Type u} [Field F] [IsAlgClosed F] {R : Type u} [CommRing R] [Algebra F R]
    [Algebra.FiniteType F R] [IsReduced R] {ι : Type} [Fintype ι] [DecidableEq ι]
    (g : ι → R) (j : ι) (hj : IsUnit (g j)) (hu : ChartUnramified F g j hj)
    (q : ℕ) (hq : ∃ e : ℕ, q = (ringExpChar F) ^ e)
    (n : MvPolynomial ι R ⧸ Ideal.span {∑ i, MvPolynomial.X i ^ q * MvPolynomial.C (g i)})
    (hn : IsNilpotent n) :
    ∃ s : MvPolynomial ι F, s ≠ 0 ∧
      Ideal.Quotient.mk _ (MvPolynomial.map (algebraMap F R) s) * n = 0 := by
  classical
  haveI : IsNoetherianRing R := Algebra.FiniteType.isNoetherianRing F R
  have hq0 : q ≠ 0 := by
    obtain ⟨e, rfl⟩ := hq
    exact pow_ne_zero _ (by unfold ringExpChar; omega)
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective n
  obtain ⟨m, hm⟩ := hn
  rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem] at hm
  haveI : Fintype (minimalPrimes R) := (minimalPrimes.finite_of_isNoetherianRing R).fintype
  have key : ∀ ζ : minimalPrimes R, ∃ t : MvPolynomial ι F, t ≠ 0 ∧
      chartψ g j hj q (chartφ j ζ.1) (MvPolynomial.map (algebraMap F R) t * a) = 0 :=
    fun ζ => exists_poly_kill_at_minimalPrime g j hj hu q hq hq0 a m hm ζ.1 ζ.2
  choose t ht0 ht using key
  refine ⟨∏ ζ, t ζ, Finset.prod_ne_zero_iff.2 fun ζ _ => ht0 ζ, ?_⟩
  rw [← map_mul, Ideal.Quotient.eq_zero_iff_mem, mem_span_Phi_iff j g hj q]
  refine dvd_of_forall_map_dvd (chartPoly_monic j g hj q hq0)
    (L := fun ζ : minimalPrimes R => FractionRing (MvPolynomial {i // i ≠ j} (FractionRing (R ⧸ ζ.1))))
    (fun ζ => chartφ j ζ.1) ?_
    fun ζ => ?_
  · intro x hx
    ext d
    rw [MvPolynomial.coeff_zero, Finsupp.coe_zero, Pi.zero_apply]
    have hmem : x.coeff d ∈ sInf (minimalPrimes R) := by
      refine Ideal.mem_sInf.2 fun ζ hζ => ?_
      have h1 := hx ⟨ζ, hζ⟩
      simp only [chartφ, RingHom.comp_apply] at h1
      rw [← map_zero (algebraMap (MvPolynomial {i // i ≠ j} (FractionRing (R ⧸ ζ))) _)] at h1
      have h2 := congrArg ((fun p : MvPolynomial _ _ => p.coeff d))
        (IsFractionRing.injective (MvPolynomial {i // i ≠ j} (FractionRing (R ⧸ ζ))) _ h1)
      rw [MvPolynomial.coeff_map, MvPolynomial.coeff_zero, Finsupp.coe_zero, Pi.zero_apply,
        IsScalarTower.algebraMap_apply R (R ⧸ ζ) (FractionRing (R ⧸ ζ)),
        ← map_zero (algebraMap (R ⧸ ζ) (FractionRing (R ⧸ ζ)))] at h2
      have h3 := IsFractionRing.injective (R ⧸ ζ) (FractionRing (R ⧸ ζ)) h2
      rwa [Ideal.Quotient.algebraMap_eq, Ideal.Quotient.eq_zero_iff_mem] at h3
    rw [minimalPrimes, Ideal.sInf_minimalPrimes] at hmem
    obtain ⟨k, hk⟩ := hmem
    exact IsNilpotent.eq_zero ⟨k, by simpa using hk⟩
  · rw [← chartψ_eq_zero_iff]
    obtain ⟨b, hb⟩ : MvPolynomial.map (algebraMap F R) (t ζ) * a ∣
        MvPolynomial.map (algebraMap F R) (∏ ζ, t ζ) * a :=
      mul_dvd_mul_right (map_dvd _ (Finset.dvd_prod_of_mem _ (Finset.mem_univ ζ))) a
    rw [hb, map_mul, ht ζ, zero_mul]

end KLOS

end
