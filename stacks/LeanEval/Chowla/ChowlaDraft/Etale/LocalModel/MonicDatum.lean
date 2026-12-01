import LeanEval.Chowla.ChowlaDraft.Etale.LocalModel.Basic
import LeanEval.Chowla.ChowlaDraft.Etale.KummerSheaf
import LeanEval.Chowla.ChowlaDraft.Etale.LocalModel.RationalSystemUniverse
import LeanEval.Chowla.ChowlaDraft.Etale.PowerSumMultiset
import LeanEval.Chowla.ChowlaDraft.ShortInterval.ExtensionPointCounts
import LeanEval.Chowla.ChowlaDraft.ShortInterval.NormPolynomial
import LeanEval.Chowla.ChowlaDraft.ShortInterval.RootEvaluation

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 100000

/-!
# Frobenius datum for the monic interval

Decomposition of `exists_frobenius_datum_monic` (LocalModel/Monic.lean) into:

* `map_intervalNormPoly_eq_fibrePoly`: the `𝔽_q`-model `G₀ = intervalNormPoly g (X^t) t`
  of `fibrePoly (rootsNorm αs t) 1`.
* `exists_frobenius_datum_kummer` (general): `ℚ_ℓ`-cohomology of an `𝔽_q`-model,
  mod-`ℓ` dimension comparison by concentration, Lefschetz trace formula.
* `exists_inverseRoots_monic` (L1, from `ExtensionPointCounts`): the point count of the
  monic interval over `𝔽_{q^n}` is `(-1)^t e_t(β^n)`.
* `exists_frobenius_datum_monic_of_concentration`: the assembly (Monic.lean applies it to MON-a).
-/

section

namespace ChowlaDraft
namespace LocalModel

open MvPolynomial

universe u

/-- The `𝔽_q`-model: for `g = ∏ (X - α)` over `Fq`, `intervalNormPoly g (X^t) t` maps to
`fibrePoly (rootsNorm αs t) 1` over `k`, where `αs` is the image of `αs₀` in `k`. -/
theorem map_intervalNormPoly_eq_fibrePoly {Fq k : Type*} [Field Fq] [Field k] [IsAlgClosed k]
    [Algebra Fq k] (αs₀ : Multiset Fq) (hnd : αs₀.Nodup) (t : ℕ) :
    MvPolynomial.map (algebraMap Fq k)
        (ChowlaAndTwinPrimeOverFqT.intervalNormPoly
          ((αs₀.map fun a => (Polynomial.X - Polynomial.C a : Polynomial Fq)).prod)
          (Polynomial.X ^ t) t) =
      fibrePoly (rootsNorm (αs₀.map (algebraMap Fq k)) t) 1 := by
  classical
  set φ := algebraMap Fq k
  set g : Polynomial Fq := (αs₀.map fun a => (Polynomial.X - Polynomial.C a : Polynomial Fq)).prod
  have hgm : g.Monic := Polynomial.monic_multiset_prod_of_monic _ _ fun a _ => Polynomial.monic_X_sub_C a
  set αs := αs₀.map φ
  have hnd' : αs.Nodup := hnd.map φ.injective
  have hgk : g.map φ = (αs.map fun a => (Polynomial.X - Polynomial.C a : Polynomial k)).prod := by
    simp [g, αs, Polynomial.map_multiset_prod, Multiset.map_map, Function.comp_def]
  have hroots : (g.map φ).roots = αs := by
    rw [hgk]; exact Polynomial.roots_multiset_prod_X_sub_C αs
  have hmk : (g.map φ).Monic := hgm.map φ
  have hsplit : (g.map φ).Splits := by
    rw [hgk]
    refine Polynomial.Splits.multisetProd fun f hf => ?_
    obtain ⟨a, -, rfl⟩ := Multiset.mem_map.1 hf
    exact Polynomial.Splits.X_sub_C a
  have hsq : Squarefree (g.map φ) :=
    ((Polynomial.nodup_roots_iff_of_splits hmk.ne_zero hsplit).1 (hroots ▸ hnd')).squarefree
  rw [ChowlaAndTwinPrimeOverFqT.map_intervalNormPoly hgm, Polynomial.map_pow, Polynomial.map_X,
    ChowlaAndTwinPrimeOverFqT.intervalNormPoly_eq_prod hmk hsq hsplit, hroots,
    Finset.prod_eq_multiset_prod, Multiset.toFinset_val, Multiset.dedup_eq_self.2 hnd']
  unfold fibrePoly rootsNorm
  rw [map_multiset_prod, Multiset.map_map, Multiset.map_map]
  simp only [αs, Multiset.map_map]
  refine congrArg _ (Multiset.map_congr rfl fun a _ => ?_)
  simp [linForm]
  rw [add_comm]

/-- **(General; proved from `RationalSystemLemmas`.)** The `ℚ_ℓ`-cohomology groups `H^i = H^i_c(U_{G,k̄}, L_G ⊗ ℚ_ℓ)`
of the `𝔽_q`-model `U_{G₀}` with its `ℓ`-adic Kummer sheaf (`LAdicSheaf.representationSheaf` of
`quadraticCoverCharacter`), with their geometric Frobenius `F_i`, packaged in universe `0` with
`K = ℚ_ℓ` and an embedding `ι : ℚ_ℓ → ℂ` (`PadicComplexEmbedding`).  Under the concentration
hypothesis:
* `H^i = 0` for `i ≠ n` (`LAdicSheaf.isZero_rationalGeometricCompactlySupportedCohomology_of_isZero_level`,
  with the level `0` identified with `Kummer.Hc` as in `finrank_intervalCohomology_le_Hc`);
* `dim_{ℤ/ℓ} H^n_c(U_G, L_G) ≤ dim H^n` (concentration ⇒ the perfect `ℤ_ℓ`-complex has torsion
  free cohomology in degree `n` only, so mod-`ℓ` and rational dimensions agree; Euler characteristic of
  a perfect complex, `Homology/Perfect/FiniteComplexEulerCharacteristic`);
* the Frobenii are invertible;
* Lefschetz: `∑_i (-1)^i tr(F_i^d) = ∑_{v ∈ E^n} χ_E(G₀ v)` for every `E/𝔽_q` of degree `d`
  (`LAdicSheaf.finsum_trace_pow_eq_of_traceFormula`/`trace_rationalGeometricCompactlySupportedFrobenius_fieldExtension`,
  comparison of the `E`-points of `U_{G₀}` with `E^n` as in `Betti.lean`). -/
theorem exists_rationalCohomologySystem_kummer {k : Type u} [Field k] [IsAlgClosed k] {ℓ : ℕ} [Fact ℓ.Prime]
    (hℓ2 : ℓ ≠ 2) (hℓK : IsUnit (ℓ : k)) (hk : ringChar k ≠ 2)
    (Fq : Type*) [Field Fq] [Finite Fq] [Algebra Fq k] [Algebra.IsAlgebraic Fq k]
    {n : ℕ} (G₀ : MvPolynomial (Fin n) Fq)
    (hconc : ∀ i : ℤ, i ≠ n →
      Subsingleton (Kummer.Hc k ℓ (MvPolynomial.map (algebraMap Fq k) G₀) hk i)) :
    ∃ (ι : ℚ_[ℓ] →+* ℂ) (H : ℤ → Type) (_ : ∀ i, AddCommGroup (H i)) (_ : ∀ i, Module ℚ_[ℓ] (H i))
      (_ : ∀ i, FiniteDimensional ℚ_[ℓ] (H i)) (F : ∀ i, Module.End ℚ_[ℓ] (H i)),
      (∀ i : ℤ, i ≠ n → Subsingleton (H i)) ∧
      Module.finrank (ZMod ℓ) (Kummer.Hc k ℓ (MvPolynomial.map (algebraMap Fq k) G₀) hk n) ≤
        Module.finrank ℚ_[ℓ] (H n) ∧ (∀ i, IsUnit (F i)) ∧
      ∀ (E : Type) [Field E] [Fintype E] [DecidableEq E] [Algebra Fq E],
        ∀ d ≥ 1, Module.finrank Fq E = d →
          ι (∑ᶠ i : ℤ, (if Even i then (1 : ℚ_[ℓ]) else -1) * LinearMap.trace ℚ_[ℓ] (H i) (F i ^ d)) =
            ∑ v : Fin n → E,
              ((quadraticChar E (MvPolynomial.eval v (MvPolynomial.map (algebraMap Fq E) G₀)) : ℤ) : ℂ) := by
  exact exists_rationalCohomologySystem_kummer_general hℓK hk Fq G₀ hconc

/-- **Frobenius datum of the `𝔽_q`-model** (general `G₀`), from the `ℚ_ℓ`-cohomology system
`exists_rationalCohomologySystem_kummer`: take `W = H^n`, `F = F_n`; all other `H^i` vanish. -/
theorem exists_frobenius_datum_kummer {k : Type u} [Field k] [IsAlgClosed k] {ℓ : ℕ} [Fact ℓ.Prime]
    (hℓ2 : ℓ ≠ 2) (hℓK : IsUnit (ℓ : k)) (hk : ringChar k ≠ 2)
    (Fq : Type*) [Field Fq] [Finite Fq] [Algebra Fq k] [Algebra.IsAlgebraic Fq k]
    {n : ℕ} (G₀ : MvPolynomial (Fin n) Fq)
    (hconc : ∀ i : ℤ, i ≠ n →
      Subsingleton (Kummer.Hc k ℓ (MvPolynomial.map (algebraMap Fq k) G₀) hk i)) :
    ∃ (K : Type) (_ : Field K) (ι : K →+* ℂ) (W : Type) (_ : AddCommGroup W) (_ : Module K W)
      (_ : FiniteDimensional K W) (F : Module.End K W),
      Module.finrank (ZMod ℓ) (Kummer.Hc k ℓ (MvPolynomial.map (algebraMap Fq k) G₀) hk n) ≤
        Module.finrank K W ∧ IsUnit F ∧
      ∀ (E : Type) [Field E] [Fintype E] [DecidableEq E] [Algebra Fq E],
        ∀ d ≥ 1, Module.finrank Fq E = d →
          ι (LinearMap.trace K W (F ^ d)) =
            (-1) ^ n * ∑ v : Fin n → E,
              ((quadraticChar E (MvPolynomial.eval v (MvPolynomial.map (algebraMap Fq E) G₀)) : ℤ) : ℂ) := by
  obtain ⟨ι, H, _, _, _, F, hvan, hdim, hunit, htr⟩ :=
    exists_rationalCohomologySystem_kummer hℓ2 hℓK hk Fq G₀ hconc
  refine ⟨ℚ_[ℓ], inferInstance, ι, H n, inferInstance, inferInstance, inferInstance, F n, hdim,
    hunit n, fun E _ _ _ _ d hd hdE => ?_⟩
  have h := htr E d hd hdE
  rw [finsum_eq_single _ (n : ℤ)] at h
  · have hev : (if Even (n : ℤ) then (1 : ℚ_[ℓ]) else -1) = (-1) ^ n := by
      by_cases he : Even n
      · rw [if_pos (by exact_mod_cast he), he.neg_one_pow]
      · rw [if_neg (by exact_mod_cast he), (Nat.not_even_iff_odd.1 he).neg_one_pow]
    rw [hev] at h
    rw [map_mul, map_pow, map_neg, map_one] at h
    rw [← h, ← mul_assoc, ← mul_pow]
    simp
  · intro i hi
    haveI := hvan i hi
    simp [Subsingleton.elim (F i ^ d) 0]

open ChowlaAndTwinPrimeOverFqT in
/-- **The `E`-points of the monic interval**: the sum over `v ∈ E^t` of
`χ_E(G(v))`, `G = intervalNormPoly g (X^t) t`, is the monic interval sum of `ExtensionPointCounts`. -/
theorem sum_quadraticChar_eval_intervalNormPoly {F : Type*} [Field F] [Fintype F]
    {K : Type*} [Field K] [Fintype K] [DecidableEq K] [Algebra F K] {g : Polynomial F} (hg : g.Monic) (t : ℕ) :
    (((∑ v : Fin t → K, quadraticChar K
        (MvPolynomial.eval₂ (algebraMap F K) v (intervalNormPoly g (Polynomial.X ^ t) t)) : ℤ)) : ℂ) =
      ∑' h : Polynomial.degreeLT K t, normQuadraticChar K (hg.map (algebraMap F K))
        (AdjoinRoot.mk (g.map (algebraMap F K)) (Polynomial.X ^ t + h.val)) := by
  obtain rfl : ‹DecidableEq K› = fun a b => Classical.propDecidable (a = b) :=
    Subsingleton.elim _ _
  rw [← (Polynomial.degreeLTEquiv K t).symm.toEquiv.tsum_eq, tsum_fintype]
  push_cast
  refine Finset.sum_congr rfl fun v _ => ?_
  have h1 : MvPolynomial.eval₂ (algebraMap F K) v (intervalNormPoly g (Polynomial.X ^ t) t) =
      MvPolynomial.eval v (intervalNormPoly (g.map (algebraMap F K))
        ((Polynomial.X ^ t).map (algebraMap F K)) t) := by
    rw [← map_intervalNormPoly hg, MvPolynomial.eval_map]
  rw [h1, eval_intervalNormPoly (hg.map _)]
  have hv : (((Polynomial.degreeLTEquiv K t).symm v : Polynomial.degreeLT K t) : Polynomial K) =
      ∑ i : Fin t, Polynomial.C (v i) * Polynomial.X ^ (i : ℕ) := by
    ext n
    simp only [Polynomial.finset_sum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    by_cases hn : n < t
    · rw [Finset.sum_eq_single ⟨n, hn⟩]
      · have h := congrFun ((Polynomial.degreeLTEquiv K t).apply_symm_apply v) ⟨n, hn⟩
        rw [if_pos rfl, mul_one]
        exact h
      · intro b _ hb
        have : n ≠ b := fun h => hb (Fin.ext h.symm)
        simp [this]
      · simp
    · rw [Finset.sum_eq_zero]
      · have := ((Polynomial.degreeLTEquiv K t).symm v).2
        rw [Polynomial.mem_degreeLT] at this
        exact Polynomial.coeff_eq_zero_of_degree_lt
          (lt_of_lt_of_le this (by exact_mod_cast not_lt.mp hn))
      · intro b _
        have : n ≠ b := fun h => hn (h ▸ b.2)
        simp [this]
  simp only [LinearEquiv.coe_toEquiv, hv, Polynomial.map_pow, Polynomial.map_X,
    normQuadraticChar_apply]
  rfl

open ChowlaAndTwinPrimeOverFqT in
/-- **(L1; from `ExtensionPointCounts`.)** For `g = ∏_{a ∈ αs₀}(X - a)` over `Fq` of odd
characteristic with `αs₀` nodup and `t ≤ #αs₀`, there is a multiset `β` of at most `#αs₀ - 1` complex
numbers (inverse roots of `L(χ_g, u)`) with `∑_{v ∈ E^t} χ_E(G₀(v)) = (-1)^t e_t(β^{[E:Fq]})`
for every finite extension `E/Fq`, `G₀ = intervalNormPoly g (X^t) t`. -/
theorem exists_inverseRoots_monic (Fq : Type*) [Field Fq] [Finite Fq] (hFq : ringChar Fq ≠ 2)
    {αs₀ : Multiset Fq} (hnd : αs₀.Nodup) {t : ℕ} (htd : t ≤ Multiset.card αs₀) :
    ∃ β : Multiset ℂ, Multiset.card β ≤ Multiset.card αs₀ - 1 ∧
      ∀ (E : Type) [Field E] [Fintype E] [DecidableEq E] [Algebra Fq E],
        ∑ v : Fin t → E, ((quadraticChar E (MvPolynomial.eval v (MvPolynomial.map (algebraMap Fq E)
            (intervalNormPoly
              ((αs₀.map fun a => (Polynomial.X - Polynomial.C a : Polynomial Fq)).prod)
              (Polynomial.X ^ t) t)))) : ℂ) =
          (-1) ^ t * ((esymmMultiset β t).map (· ^ Module.finrank Fq E)).sum := by
  classical
  haveI : Fintype Fq := Fintype.ofFinite Fq
  set g : Polynomial Fq := (αs₀.map fun a => (Polynomial.X - Polynomial.C a : Polynomial Fq)).prod
  have hgm : g.Monic := Polynomial.monic_multiset_prod_of_monic _ _ fun a _ =>
    Polynomial.monic_X_sub_C a
  have hcardg : g.natDegree = Multiset.card αs₀ := by
    simp [g, Polynomial.natDegree_multiset_prod_X_sub_C_eq_card]
  rcases Nat.eq_zero_or_pos (Multiset.card αs₀) with h0 | hpos
  · -- no roots: `t = 0`, `g = 1`
    have ht0 : t = 0 := by omega
    subst ht0
    refine ⟨0, by simp, fun E _ _ _ _ => ?_⟩
    have hg1 : g = 1 := by
      have : αs₀ = 0 := Multiset.card_eq_zero.1 h0
      simp [g, this]
    rw [hg1]
    haveI : IsEmpty (Fin (Polynomial.natDegree (1 : Polynomial Fq))) := by
      rw [Polynomial.natDegree_one]; infer_instance
    have h1 : intervalNormPoly (1 : Polynomial Fq) 1 0 = 1 := by
      rw [intervalNormPoly, Matrix.det_isEmpty]
    simp [h1, esymmMultiset]
  · have hsplit : g.Splits := by
      refine Polynomial.Splits.multisetProd fun f hf => ?_
      obtain ⟨a, -, rfl⟩ := Multiset.mem_map.1 hf
      exact Polynomial.Splits.X_sub_C a
    have hroots : g.roots = αs₀ := Polynomial.roots_multiset_prod_X_sub_C αs₀
    have hsq : Squarefree g :=
      ((Polynomial.nodup_roots_iff_of_splits hgm.ne_zero hsplit).1 (hroots ▸ hnd)).squarefree
    have hd : 0 < g.natDegree := by omega
    obtain ⟨r, hr, α, hαprod, -, -⟩ := exists_polynomialDirichlet_root_power_sums hgm
      (normQuadraticChar_ne_one hFq hgm hsq hd)
    refine ⟨Finset.univ.val.map α, by simpa [hcardg] using hr, fun E _ _ _ _ => ?_⟩
    have h1 := monicIntervalSum_extension (K := E) hFq hgm hsq hd α hαprod t
    have h2 := sum_quadraticChar_eval_intervalNormPoly (K := E) hgm t
    rw [esymmMultiset_powerSum, Multiset.map_map]
    have h3 : (Finset.univ.val.map fun i => α i ^ Module.finrank Fq E) =
        Multiset.map ((fun x => x ^ Module.finrank Fq E) ∘ α) Finset.univ.val := by
      rfl
    rw [← h3, ← h1]
    simp only [MvPolynomial.eval_map]
    convert h2 using 1
    push_cast
    rfl

variable {k : Type u} [Field k] {ℓ : ℕ} [Fact ℓ.Prime]

/-- **MON-b, assuming MON-a (concentration).** See `exists_frobenius_datum_monic`. -/
theorem exists_frobenius_datum_monic_of_concentration [IsAlgClosed k] (F₀ : Type*) [Field F₀]
    [Finite F₀] [Algebra F₀ k] [Algebra.IsAlgebraic F₀ k] (hℓ2 : ℓ ≠ 2) (hℓK : IsUnit (ℓ : k))
    (hk : ringChar k ≠ 2) {αs : Multiset k} (hnd : αs.Nodup) {t : ℕ}
    (htd : t ≤ Multiset.card αs)
    (hconc : ∀ i : ℤ, i ≠ t →
      Subsingleton (Kummer.Hc k ℓ (fibrePoly (rootsNorm αs t) 1) hk i)) :
    ∃ (K : Type) (_ : Field K) (ι : K →+* ℂ) (W : Type) (_ : AddCommGroup W) (_ : Module K W)
      (_ : FiniteDimensional K W) (F : Module.End K W) (β : Multiset ℂ),
      Module.finrank (ZMod ℓ) (Kummer.Hc k ℓ (fibrePoly (rootsNorm αs t) 1) hk t) ≤
        Module.finrank K W ∧ IsUnit F ∧ Multiset.card β ≤ Multiset.card αs - 1 ∧
      ∀ n ≥ 1, ι (LinearMap.trace K W (F ^ n)) = ((esymmMultiset β t).map (· ^ n)).sum := by
  classical
  -- (1) a finite subfield `Fq ⊇ F₀` containing the `α`'s
  let Fq : IntermediateField F₀ k := IntermediateField.adjoin F₀ (αs.toFinset : Set k)
  haveI : FiniteDimensional F₀ Fq :=
    IntermediateField.finiteDimensional_adjoin fun x _ =>
      (Algebra.IsAlgebraic.isAlgebraic x).isIntegral
  haveI : Finite Fq := Module.finite_of_finite F₀
  haveI : Algebra.IsAlgebraic Fq k := Algebra.IsAlgebraic.tower_top (K := F₀) Fq
  have hmem : ∀ a ∈ αs, a ∈ Fq := fun a ha =>
    IntermediateField.subset_adjoin F₀ _ (by simpa using ha)
  let αs₀ : Multiset Fq := αs.attach.map fun a => ⟨a.1, hmem a.1 a.2⟩
  have hαs₀ : αs₀.map (algebraMap Fq k) = αs := by
    simp [αs₀, Multiset.map_map, Function.comp_def]
  have hnd₀ : αs₀.Nodup := by
    have : (αs₀.map (algebraMap Fq k)).Nodup := hαs₀ ▸ hnd
    exact Multiset.Nodup.of_map _ this
  have hcard : Multiset.card αs₀ = Multiset.card αs := by rw [← hαs₀]; simp
  haveI hcp : CharP Fq (ringChar k) :=
    RingHom.charP (algebraMap Fq k) (algebraMap Fq k).injective (ringChar k)
  have hFq : ringChar Fq ≠ 2 := by
    rwa [ringChar.eq Fq (ringChar k)]
  -- (2)-(4) the `𝔽_q`-model and the trace formula
  set G₀ := ChowlaAndTwinPrimeOverFqT.intervalNormPoly
    ((αs₀.map fun a => (Polynomial.X - Polynomial.C a : Polynomial Fq)).prod) (Polynomial.X ^ t) t with hG₀
  have hmap := map_intervalNormPoly_eq_fibrePoly (k := k) αs₀ hnd₀ t
  rw [hαs₀] at hmap
  rw [← hG₀] at hmap
  obtain ⟨K, _, ι, W, _, _, _, F, hle, hF, htr⟩ :=
    exists_frobenius_datum_kummer (ℓ := ℓ) hℓ2 hℓK hk Fq G₀ (by rw [hmap]; exact hconc)
  obtain ⟨β, hβc, hβ⟩ := exists_inverseRoots_monic Fq hFq hnd₀ (t := t) (hcard ▸ htd)
  rw [← hmap]
  refine ⟨K, inferInstance, ι, W, inferInstance, inferInstance, inferInstance, F, β,
    hle, hF, by rw [← hcard]; exact hβc, fun n hn => ?_⟩
  haveI : NeZero n := ⟨by omega⟩
  haveI : Fact (ringChar k).Prime := ⟨CharP.char_is_prime Fq _⟩
  letI : Fintype (FiniteField.Extension Fq (ringChar k) n) := Fintype.ofFinite _
  have h := htr (FiniteField.Extension Fq (ringChar k) n) n hn
    (FiniteField.finrank_extension _ _ _)
  have h2 := hβ (FiniteField.Extension Fq (ringChar k) n)
  rw [h, FiniteField.finrank_extension] at *
  rw [h2, ← mul_assoc, ← pow_add, ← two_mul, pow_mul]
  simp

end LocalModel
end ChowlaDraft
