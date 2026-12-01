/-
Copyright (c) 2025. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/- Ported from https://github.com/Timeroot/InverseGaloisProblem (commit 973f72c1900fb72c460833448b472899fa659366), part of file InverseGalois/Hilbert/Analytic/DorgeBauerPuiseux.lean, Apache-2.0 (as stated in the file headers); adapted to the Lean module system and namespace `KLOS.HilbertQ`. -/

module

public import Mathlib.Algebra.Polynomial.Eval.Irreducible
public import Mathlib.Tactic.LinearCombination
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.HilbertQ.Dorge.DorgeBauerPuiseuxLocus

set_option maxSynthPendingDepth 3

@[expose] public noncomputable section

namespace KLOS.HilbertQ

/-!
# Dörge–Bauer density estimate (assembled after the Puiseux tail bound)

The resolvent construction, `int_factor_locus_sublinear` and Dörge's density estimate `dorge_density_estimate`. -/

open _root_.Polynomial ResolventConstruction

/-- **Resolvent construction.**

For `F ∈ ℤ[T][X]` monic in `X`, irreducible (hence irreducible over `ℚ(T)`) and absolutely
irreducible, of degree `d ≥ 2` in `X`, and `1 ≤ k < d`, there is an integer polynomial
`P ∈ ℤ[T][Y]` (a `k`-subset resolvent) with the following properties:

* `P` is monic in `Y` and has `Y`-degree `≥ 2` (in fact a divisor of `C(d, k)`);
* `P` has no root in `ℚ(T)`;
* whenever `F(t, X)` has a monic degree-`k` factor `g ∈ ℤ[X]`, the polynomial `P(t, Y)`
  has *some* integer root `y`.

Thus the reducible locus of `F` embeds into the integer-root locus of the resolvent `P`,
and `int_root_locus_sublinear` applies. -/

/-
Gauss's lemma for `ℤ[T] → ℚ(T)`: a monic irreducible `F ∈ ℤ[T][X]` stays irreducible as
a polynomial over the rational function field `ℚ(T) = Frac(ℚ[T])`.
-/
lemma FmapToRatFunc_irreducible
    (F : Polynomial (Polynomial ℤ))
    (hF_monic : F.Monic) (hF_irr : Irreducible F) :
    Irreducible (F.map toRatFunc) := by
  -- Let `fQ := F.map (mapRingHom (Int.castRingHom ℚ)) : (Polynomial ℚ)[X]`.
  set fQ : Polynomial (Polynomial ℚ) := F.map (mapRingHom (Int.castRingHom ℚ))
  -- By Gauss's lemma, `fQ` is irreducible over `ℚ[T]`.
  have hfQ_irr : Irreducible fQ := by
    -- By `Polynomial.Monic.irreducible_iff_irreducible_map_fraction_map` (ℤ[T] is integrally closed), F is irreducible iff F.map (algebraMap ℤ[T] (FractionRing ℤ[T])) is irreducible.
    have hF_irr_iff_fQ_irr : Irreducible F ↔
        Irreducible (F.map (algebraMap (Polynomial ℤ) (FractionRing (Polynomial ℤ)))) := by
      apply Polynomial.Monic.irreducible_iff_irreducible_map_fraction_map
      assumption
    have h_iso_equiv : ∃ (φ : FractionRing (Polynomial ℤ) ≃+* FractionRing (Polynomial ℚ)),
        ∀ x : Polynomial ℤ, φ (algebraMap (Polynomial ℤ) (FractionRing (Polynomial ℤ)) x) =
          algebraMap (Polynomial ℚ) (FractionRing (Polynomial ℚ))
            (Polynomial.map (Int.castRingHom ℚ) x) := by
      have h_iso_hom : ∃ (φ : FractionRing (Polynomial ℤ) →+* FractionRing (Polynomial ℚ)),
          ∀ x : Polynomial ℤ, φ (algebraMap (Polynomial ℤ) (FractionRing (Polynomial ℤ)) x) =
            algebraMap (Polynomial ℚ) (FractionRing (Polynomial ℚ))
              (Polynomial.map (Int.castRingHom ℚ) x) := by
        have h_iso_base : ∃ (φ : Polynomial ℤ →+* FractionRing (Polynomial ℚ)),
            ∀ x : Polynomial ℤ, φ x =
              algebraMap (Polynomial ℚ) (FractionRing (Polynomial ℚ))
                (Polynomial.map (Int.castRingHom ℚ) x) := by
          exact ⟨RingHom.comp (algebraMap (Polynomial ℚ) (FractionRing (Polynomial ℚ)))
            (Polynomial.mapRingHom (Int.castRingHom ℚ)), fun x ↦ rfl⟩
        obtain ⟨φ, hφ⟩ := h_iso_base
        have h_iso_lift : ∃ (φ' : FractionRing (Polynomial ℤ) →+* FractionRing (Polynomial ℚ)),
            ∀ x : Polynomial ℤ,
              φ' (algebraMap (Polynomial ℤ) (FractionRing (Polynomial ℤ)) x) = φ x := by
          have h_iso_nz : ∀ x : Polynomial ℤ, x ≠ 0 → φ x ≠ 0 := by
            simp_all [Polynomial.ext_iff]
          have hinj : Function.Injective φ := fun x y hxy ↦
            Classical.not_not.1 fun h ↦
              h_iso_nz (x - y) (sub_ne_zero_of_ne h) <| by simpa [sub_eq_zero] using hxy
          exact ⟨IsFractionRing.lift hinj, fun x ↦ by simp⟩
        simp_all
      obtain ⟨φ, hφ⟩ := h_iso_hom
      have h_iso_bijective : Function.Bijective φ := by
        have h_iso_surj : Function.Surjective φ := by
          intro x
          obtain ⟨p, q, hq, rfl⟩ :=
            IsLocalization.mk'_surjective (nonZeroDivisors (Polynomial ℚ)) x
          -- Let `d` be the least common multiple of the denominators of the coefficients of `p` and `q`.
          obtain ⟨d, hd⟩ : ∃ d : ℕ, d > 0 ∧ ∀ i ∈ p.1.support ∪ p.2.val.support,
              (d * p.1.coeff i : ℚ) ∈ Set.range (Int.cast : ℤ → ℚ) ∧
                (d * p.2.val.coeff i : ℚ) ∈ Set.range (Int.cast : ℤ → ℚ) := by
            -- Let `d` be the least common multiple of the denominators of the coefficients of `p` and `q`. Since `p` and `q` are polynomials with rational coefficients, such a `d` exists.
            have hd_exists : ∀ i ∈ p.1.support ∪ p.2.val.support, ∃ d : ℕ, d > 0 ∧
                (d * p.1.coeff i : ℚ) ∈ Set.range (Int.cast : ℤ → ℚ) ∧
                  (d * p.2.val.coeff i : ℚ) ∈ Set.range (Int.cast : ℤ → ℚ) := by
              intro i hi
              obtain ⟨d1, hd1⟩ : ∃ d1 : ℕ, d1 > 0 ∧ (d1 * p.1.coeff i : ℚ) ∈ Set.range (Int.cast : ℤ → ℚ) :=
                ⟨p.1.coeff i |> Rat.den, Nat.cast_pos.mpr (Rat.pos _),
                  ⟨p.1.coeff i |> Rat.num, by simp [mul_comm]⟩⟩
              obtain ⟨d2, hd2⟩ : ∃ d2 : ℕ, d2 > 0 ∧ (d2 * p.2.val.coeff i : ℚ) ∈ Set.range (Int.cast : ℤ → ℚ) :=
                ⟨p.2.val.coeff i |> Rat.den, Nat.cast_pos.mpr (Rat.pos _),
                  ⟨p.2.val.coeff i |> Rat.num, by simp [mul_comm]⟩⟩
              use d1 * d2
              simp [hd1, hd2]
              refine ⟨?_, ?_⟩
              · obtain ⟨y, hy⟩ := hd1.2
                refine ⟨y * d2, ?_⟩
                push_cast
                linear_combination hy * d2
              · obtain ⟨y, hy⟩ := hd2.2
                refine ⟨y * d1, ?_⟩
                push_cast
                linear_combination hy * d1
            choose! d hd using hd_exists
            use ∏ i ∈ p.1.support ∪ p.2.val.support, d i
            simp_all
            intro i hi
            specialize hd i hi
            simp_all [Finset.prod_eq_prod_diff_singleton_mul
              (show i ∈ p.1.support ∪ (p.2 : Polynomial ℚ).support by simp_all)]
            refine ⟨?_, ?_⟩
            · obtain ⟨y, hy⟩ := hd.2.1
              refine ⟨y * ∏ i ∈ (p.1.support ∪ (p.2 : Polynomial ℚ).support) \ { i }, d i, ?_⟩
              push_cast
              rw [hy]
              ring
            · obtain ⟨y, hy⟩ := hd.2.2
              refine ⟨y * ∏ i ∈ (p.1.support ∪ (p.2 : Polynomial ℚ).support) \ { i }, d i, ?_⟩
              push_cast
              rw [hy]
              ring
          -- Let `p'` and `q'` be the polynomials with integer coefficients obtained by multiplying `p` and `q` by `d`.
          obtain ⟨p', hp'⟩ : ∃ p' : Polynomial ℤ,
              Polynomial.map (Int.castRingHom ℚ) p' = Polynomial.C (d : ℚ) * p.1 := by
            choose! f hf using fun i hi ↦ hd.2 i hi |>.1
            use ∑ i ∈ p.1.support, f i • Polynomial.X ^ i
            ext i
            by_cases hi : i ∈ p.1.support <;> simp_all
          obtain ⟨q', hq'⟩ : ∃ q' : Polynomial ℤ,
              Polynomial.map (Int.castRingHom ℚ) q' = Polynomial.C (d : ℚ) * p.2.val := by
            choose! f hf using fun i hi ↦ hd.2 i hi |>.2
            use ∑ i ∈ p.2.val.support, f i • Polynomial.X ^ i
            ext i
            simp
            simp_all
          use algebraMap (Polynomial ℤ) (FractionRing (Polynomial ℤ)) p' *
            (algebraMap (Polynomial ℤ) (FractionRing (Polynomial ℤ)) q')⁻¹
          simp_all [mul_assoc, mul_comm, mul_left_comm]
          rw [← mul_assoc, mul_inv_cancel₀ (by
            norm_cast
            linarith), one_mul, div_eq_mul_inv]
        exact ⟨RingHom.injective φ, h_iso_surj⟩
      exact ⟨RingEquiv.ofBijective φ h_iso_bijective, hφ⟩
    obtain ⟨φ, hφ⟩ := h_iso_equiv
    have h_iso_map_iff : Irreducible (F.map (algebraMap (Polynomial ℤ) (FractionRing (Polynomial ℤ)))) ↔
        Irreducible (F.map (mapRingHom (Int.castRingHom ℚ)) |>
          Polynomial.map (algebraMap (Polynomial ℚ) (FractionRing (Polynomial ℚ)))) := by
      have h_iso_map_gen : ∀ p : Polynomial (FractionRing (Polynomial ℤ)), Irreducible p ↔
          Irreducible (p.map (φ : FractionRing (Polynomial ℤ) →+* FractionRing (Polynomial ℚ))) := by
        intro p
        constructor
        · intro hp
          constructor
          · intro h
            have := hp.1
            simp_all [Polynomial.isUnit_iff_degree_eq_zero]
          · intro a b hab
            have h_iso_factor : p =
                (a.map (φ.symm : FractionRing (Polynomial ℚ) →+* FractionRing (Polynomial ℤ))) *
                  (b.map (φ.symm : FractionRing (Polynomial ℚ) →+* FractionRing (Polynomial ℤ))) := by
              convert congr_arg (Polynomial.map
                (φ.symm : FractionRing (Polynomial ℚ) →+* FractionRing (Polynomial ℤ))) hab using 1
              · simp [Polynomial.map_map]
              · rw [Polynomial.map_mul]
            have := hp.2 h_iso_factor
            simp_all [Polynomial.isUnit_iff_degree_eq_zero]
        · intro hp
          rw [irreducible_iff] at *
          simp_all [Polynomial.isUnit_iff_degree_eq_zero]
          intro a b hab
          specialize hp
          have := hp.2 (show map (φ : FractionRing ℤ[X] →+* FractionRing ℚ[X]) p =
            map (φ : FractionRing ℤ[X] →+* FractionRing ℚ[X]) a *
              map (φ : FractionRing ℤ[X] →+* FractionRing ℚ[X]) b by
                rw [← Polynomial.map_mul, ← hab])
          simp_all
      convert h_iso_map_gen _ using 2
      ext
      simp [hφ]
    have h_iso_map_desc : Irreducible (F.map (mapRingHom (Int.castRingHom ℚ)) |>
        Polynomial.map (algebraMap (Polynomial ℚ) (FractionRing (Polynomial ℚ)))) →
          Irreducible (F.map (mapRingHom (Int.castRingHom ℚ))) := by
      convert Polynomial.Monic.irreducible_of_irreducible_map
        (algebraMap (Polynomial ℚ) (FractionRing (Polynomial ℚ))) _ _ using 1
      exact hF_monic.map _
    grind
  -- By `irreducible_over_ratFunc`, `fQ.map (algebraMap (Polynomial ℚ) (FractionRing (Polynomial ℚ)))` is irreducible.
  have hfQ_map_irr : Irreducible (fQ.map (algebraMap (Polynomial ℚ) (FractionRing (Polynomial ℚ)))) := by
    apply irreducible_over_ratFunc
    · exact hF_monic.map _
    · exact hfQ_irr
  convert hfQ_map_irr using 1
  rw [Polynomial.map_map]
  trivial

lemma resolvent_exists
    (F : Polynomial (Polynomial ℤ))
    (hF_monic : F.Monic) (hF_irr : Irreducible F)
    (k : ℕ) (hk : 1 ≤ k) (hk' : k < F.natDegree) :
    ∃ P : Polynomial (Polynomial ℤ), P.Monic ∧ 2 ≤ P.natDegree ∧
      (∀ a : FractionRing (Polynomial ℚ), ¬ (P.map toRatFunc).IsRoot a) ∧
      (∀ t : ℤ, (∃ g : Polynomial ℤ, g.natDegree = k ∧ g.Monic ∧
        g ∣ (F.map (Polynomial.evalRingHom t))) →
        ∃ y : ℤ, (P.map (Polynomial.evalRingHom t)).IsRoot y) := by
  classical
  -- Base field `K = ℚ(T)` and the polynomial `f = F` viewed over `K`.
  set K := FractionRing (Polynomial ℚ) with hK
  set f : Polynomial K := F.map toRatFunc with hf
  have hf_monic : f.Monic := hF_monic.map _
  have hFK_irr : Irreducible f := FmapToRatFunc_irreducible F hF_monic hF_irr
  -- `toRatFunc` is injective, so degrees are preserved.
  have htr_inj : Function.Injective (toRatFunc) := by
    unfold toRatFunc
    exact (FaithfulSMul.algebraMap_injective (Polynomial ℚ) K).comp
      (Polynomial.map_injective _ (Int.cast_injective))
  have hf_deg : f.natDegree = F.natDegree := by
    rw [hf]
    exact natDegree_map_eq_of_injective htr_inj F
  -- Splitting field `L` of `f` over `K`.
  set L := f.SplittingField with hL
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap K L).injective
  have hsplitsL : (f.map (algebraMap K L)).Splits := SplittingField.splits f
  have hcardL : (f.map (algebraMap K L)).roots.card = f.natDegree := by
    have hspl : (f.map (algebraMap K L)).Splits := SplittingField.splits f
    exact (hspl.natDegree_eq_card_roots).symm.trans
      (natDegree_map_eq_of_injective (algebraMap K L).injective f)
  -- Genericity: choose the integer linear form `lam`.
  obtain ⟨lam, hlam⟩ :=
    exists_generic_lam f hFK_irr hf_monic hcardL k hk (hf_deg ▸ hk')
  -- The resolvent polynomial `P`.
  obtain ⟨P, hP_monic, hP_deg, hP_id⟩ := exists_resolvent_poly F hF_monic k lam
  refine ⟨P, hP_monic, ?_, ?_, ?_⟩
  · -- `2 ≤ P.natDegree`
    rw [hP_deg]
    exact two_le_natDegree_choose hk hk'
  · -- No root in `ℚ(T)`.
    intro a haroot
    set evL : Polynomial ℤ →+* L := (algebraMap K L).comp toRatFunc with hevL
    have hmapL : F.map evL = f.map (algebraMap K L) := by
      rw [hevL, ← map_map, ← hf]
    have hdegL : (F.map evL).natDegree = F.natDegree := by
      rw [hmapL, natDegree_map_eq_of_injective (algebraMap K L).injective, hf_deg]
    have hcardL' : (F.map evL).roots.card = F.natDegree := by
      rw [hmapL, hcardL, hf_deg]
    have hPevL := hP_id evL hdegL hcardL'
    -- Push the root `a ∈ K` into `L`.
    have hroot_L : (P.map evL).IsRoot (algebraMap K L a) := by
      have hmapP : P.map evL = (P.map toRatFunc).map (algebraMap K L) := by
        rw [hevL, ← map_map]
      unfold Polynomial.IsRoot
      rw [hmapP, eval_map, eval₂_at_apply]
      simp only [← hf] at *
      rw [show (P.map toRatFunc).eval a = 0 from haroot, map_zero]
    rw [hPevL] at hroot_L
    obtain ⟨s, hs_mem, hs_eq⟩ := exists_mem_of_isRoot_resolventProduct k lam _ hroot_L
    rw [hmapL] at hs_mem
    exact hlam s hs_mem ⟨a, hs_eq.symm⟩
  · -- Specialization property: integer factor ⇒ integer root of the resolvent.
    rintro t ⟨g, hg_deg, hg_monic, hg_dvd⟩
    set evC : Polynomial ℤ →+* ℂ := (Int.castRingHom ℂ).comp (Polynomial.evalRingHom t) with hevC
    have hmapC : F.map evC = (F.map (Polynomial.evalRingHom t)).map (Int.castRingHom ℂ) := by
      rw [hevC, ← map_map]
    have hFt_monic : (F.map (Polynomial.evalRingHom t)).Monic := hF_monic.map _
    have hdegC : (F.map evC).natDegree = F.natDegree := by
      rw [hmapC, hFt_monic.natDegree_map, hF_monic.natDegree_map]
    have hsplitC : (F.map evC).Splits := IsAlgClosed.splits _
    have hcardC : (F.map evC).roots.card = F.natDegree := by
      exact (hsplitC.natDegree_eq_card_roots).symm.trans hdegC
    have hPevC := hP_id evC hdegC hcardC
    -- The image of `g` over `ℂ`.
    set gC : Polynomial ℂ := g.map (Int.castRingHom ℂ) with hgC
    have hgC_monic : gC.Monic := hg_monic.map _
    have hgC_dvd : gC ∣ F.map evC := by
      rw [hmapC]
      exact Polynomial.map_dvd _ hg_dvd
    have hFmapC_ne : F.map evC ≠ 0 := by
      rw [hmapC]
      exact (hFt_monic.map (Int.castRingHom ℂ)).ne_zero
    have hgC_card : gC.roots.card = k := by
      have hspl : gC.Splits := by
        have := hgC_dvd
        exact hsplitC.of_dvd hFmapC_ne this
      rw [(hspl.natDegree_eq_card_roots).symm, hgC, hg_monic.natDegree_map, hg_deg]
    have hgC_le : gC.roots ≤ (F.map evC).roots := Polynomial.roots.le_of_dvd hFmapC_ne hgC_dvd
    have hgC_mem : gC.roots ∈ (F.map evC).roots.powersetCard k :=
      Multiset.mem_powersetCard.mpr ⟨hgC_le, hgC_card⟩
    have hroot := isRoot_resolventProduct_of_mem k lam (F.map evC).roots hgC_mem
    rw [← hPevC] at hroot
    -- The resolvent value is an integer.
    have hg_card' : (g.map (Int.castRingHom ℂ)).roots.card = g.natDegree := by
      rw [← hgC, hgC_card, hg_deg]
    obtain ⟨y, hy⟩ :=
      wval_roots_map_mem_range (Int.castRingHom ℂ) g hg_monic hg_card' k lam
    refine ⟨y, ?_⟩
    -- Transfer the root back to `ℤ`.
    have hmapPC : P.map evC = (P.map (Polynomial.evalRingHom t)).map (Int.castRingHom ℂ) := by
      rw [hevC, ← map_map]
    have : ((P.map (Polynomial.evalRingHom t)).map (Int.castRingHom ℂ)).IsRoot (wval k lam gC.roots) := by
      rw [← hmapPC]
      exact hroot
    unfold Polynomial.IsRoot at this ⊢
    rw [hgC, ← hy, eval_map, eval₂_at_apply] at this
    have h2 : ((eval y (map (evalRingHom t) P) : ℤ) : ℂ) = 0 := this
    exact_mod_cast h2

/--

For a monic polynomial `F ∈ ℤ[T][X]` that is irreducible (hence, by Gauss, irreducible
over `ℚ(T)`) of degree `d ≥ 2`, and `1 ≤ k < d`, the set of integers `t` for which the
specialization `F(t, X)` has a monic factor of degree `k` in `ℤ[X]` grows *sublinearly*
in `[-N, N]`: there are constants `C > 0` and `0 ≤ α < 1` with
`#{t ∈ [-N, N] : F(t, X) has a monic degree-k factor} ≤ C · N^α`.

This is the quantitative heart of Hilbert's Irreducibility Theorem. It is proved by the
classical **elementary** argument of Dörge (1927); see also Serre, *Topics in Galois
Theory*, Ch. 3. The argument uses only tools available around 1900 — root and
coefficient bounds together with the sparsity of integer points on an algebraic curve —
and in particular uses **no** reduction modulo `p` and no deep analytic number theory. -/
lemma int_factor_locus_sublinear
    (F : Polynomial (Polynomial ℤ))
    (hF_monic : F.Monic) (hF_irr : Irreducible F)
    (k : ℕ) (hk : 1 ≤ k) (hk' : k < F.natDegree) :
    ∃ (C : ℝ) (α : ℝ), 0 < C ∧ 0 ≤ α ∧ α < 1 ∧ ∀ N : ℕ, 0 < N →
      (Set.ncard ({t : ℤ | ∃ g : Polynomial ℤ, g.natDegree = k ∧ g.Monic ∧
        g ∣ (F.map (Polynomial.evalRingHom t))} ∩
        Set.Icc (-(N : ℤ)) (N : ℤ)) : ℝ) ≤ C * (N : ℝ) ^ α := by
  -- Build the `k`-subset-sum resolvent `P` capturing the traces of degree-`k` factors.
  obtain ⟨P, hP_monic, hP_deg, hP_no_root, hP_trace⟩ :=
    resolvent_exists F hF_monic hF_irr k hk hk'
  -- Its integer-root locus is sublinear by the elementary analytic core.
  obtain ⟨C, α, hC, hα, hα', hbound⟩ :=
    int_root_locus_sublinear P hP_monic hP_deg hP_no_root
  refine ⟨C, α, hC, hα, hα', fun N hN ↦ ?_⟩
  -- The reducible locus of `F` embeds into the integer-root locus of `P`.
  have hsub :
      ({t : ℤ | ∃ g : Polynomial ℤ, g.natDegree = k ∧ g.Monic ∧
          g ∣ (F.map (Polynomial.evalRingHom t))} ∩ Set.Icc (-(N : ℤ)) (N : ℤ))
        ⊆ ({t : ℤ | ∃ y : ℤ, (P.map (Polynomial.evalRingHom t)).IsRoot y} ∩
          Set.Icc (-(N : ℤ)) (N : ℤ)) := by
    rintro t ⟨htmem, htIcc⟩
    exact ⟨hP_trace t htmem, htIcc⟩
  refine le_trans ?_ (hbound N hN)
  exact_mod_cast Set.ncard_le_ncard hsub ((Set.finite_Icc _ _).inter_of_right _)

/-- **Dörge's density estimate** (the quantitative core of HIT).

Given a monic irreducible `f ∈ ℚ[T][X]` of degree `d ≥ 2` in `X`, absolutely irreducible
over `ℚ̄(T)`, and `1 ≤ k < d`, the set of integers `t` for which `f(t, X)` has a monic
factor of degree `k` over `ℚ` grows sublinearly in `[-N, N]`. -/
lemma dorge_density_estimate
    (f : Polynomial (Polynomial ℚ))
    (hf_irr : Irreducible f) (hf_monic : f.Monic)
    (k : ℕ) (hk : 1 ≤ k) (hk' : k < f.natDegree) :
    ∃ (C : ℝ) (α : ℝ), 0 < C ∧ 0 ≤ α ∧ α < 1 ∧ ∀ N : ℕ, 0 < N →
      (Set.ncard ({t : ℤ | ∃ g : Polynomial ℚ, g.natDegree = k ∧ g.Monic ∧
        g ∣ (f.map (Polynomial.evalRingHom (↑t : ℚ)))} ∩
        Set.Icc (-(N : ℤ)) (N : ℤ)) : ℝ) ≤ C * (N : ℝ) ^ α := by
  -- Pass to an integral model `F ∈ ℤ[T][X]` (Tschirnhaus scaling preserving absolute irr.).
  obtain ⟨F, hF_monic, hF_deg, hF_irr, hF_factor⟩ :=
    integral_model_exists f hf_irr hf_monic
  have hf_deg2 : 2 ≤ f.natDegree := lt_of_le_of_lt hk hk'
  -- Apply the counting core to `F`.
  obtain ⟨C, α, hC, hα, hα', hbound⟩ :=
    int_factor_locus_sublinear F hF_monic hF_irr k hk (hF_deg ▸ hk')
  refine ⟨C, α, hC, hα, hα', fun N hN ↦ ?_⟩
  -- The `ℚ`-reducible locus of `f` is contained in the `ℤ`-reducible locus of `F`.
  have hsub :
      ({t : ℤ | ∃ g : Polynomial ℚ, g.natDegree = k ∧ g.Monic ∧
          g ∣ (f.map (Polynomial.evalRingHom (↑t : ℚ)))} ∩ Set.Icc (-(N : ℤ)) (N : ℤ))
        ⊆ ({t : ℤ | ∃ g : Polynomial ℤ, g.natDegree = k ∧ g.Monic ∧
          g ∣ (F.map (Polynomial.evalRingHom t))} ∩ Set.Icc (-(N : ℤ)) (N : ℤ)) := by
    rintro t ⟨htmem, htIcc⟩
    exact ⟨hF_factor t k hk htmem, htIcc⟩
  refine le_trans ?_ (hbound N hN)
  exact_mod_cast Set.ncard_le_ncard hsub ((Set.finite_Icc _ _).inter_of_right _)


end KLOS.HilbertQ

end
