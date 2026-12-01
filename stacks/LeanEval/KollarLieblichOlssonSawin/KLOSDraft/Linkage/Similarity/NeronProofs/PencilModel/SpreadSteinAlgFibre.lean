module

public import Mathlib.RingTheory.Polynomial.Content
public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.RingTheory.Polynomial.GaussLemma
public import Mathlib.FieldTheory.PrimitiveElement
public import Mathlib.RingTheory.Discriminant
public import Mathlib.FieldTheory.RatFunc.Basic

set_option maxSynthPendingDepth 3

/-!
# The closed-fibre step: a nontrivial idempotent in `B / P B`
-/

@[expose] public noncomputable section

open Polynomial

namespace KLOS.Lsim

theorem field_idem {κ : Type*} [Field κ] (G : κ[X]) (hsep : G.Separable)
    (hdeg : 2 ≤ G.natDegree) (r : κ) (hr : G.IsRoot r) :
    ∃ s : κ[X], G ∣ s * (1 - s) ∧ ¬ G ∣ s ∧ ¬ G ∣ 1 - s := by
  have hG0 : G ≠ 0 := by rintro rfl; simp at hdeg
  set h := G /ₘ (X - C r) with hh
  have hfac : (X - C r) * h = G := (mul_divByMonic_eq_iff_isRoot).2 hr
  have hsep' : ((X - C r) * h).Separable := hfac ▸ hsep
  obtain ⟨u, v, huv⟩ := hsep'.isCoprime
  have hh0 : h ≠ 0 := by
    intro h0; rw [h0] at hfac; simp at hfac; exact hG0 hfac.symm
  have hdh : 1 ≤ h.natDegree := by
    have := natDegree_mul (X_sub_C_ne_zero r) hh0
    rw [hfac, natDegree_X_sub_C] at this; omega
  have h1s : 1 - u * (X - C r) = v * h := by linear_combination (-1 : κ[X]) * huv
  refine ⟨u * (X - C r), ?_, ?_, ?_⟩
  · rw [← hfac, h1s]; exact ⟨u * v, by ring⟩
  · intro hd; rw [← hfac] at hd
    have h1 : h ∣ u * (X - C r) := (Dvd.intro_left _ rfl).trans hd
    have h2 : h ∣ 1 := by rw [← huv]; exact dvd_add h1 (dvd_mul_left _ _)
    have := natDegree_eq_zero_of_isUnit (isUnit_of_dvd_one h2); omega
  · intro hd; rw [← hfac, h1s] at hd
    have h1 : (X - C r) ∣ v * h := (Dvd.intro _ rfl).trans hd
    have h2 : (X - C r) ∣ 1 := by
      rw [← huv]; exact dvd_add (dvd_mul_left _ _) h1
    have := natDegree_eq_zero_of_isUnit (isUnit_of_dvd_one h2)
    rw [natDegree_X_sub_C] at this; omega

theorem clear_denoms {K : Type*} [Field K] [CharZero K] (g : K[X][X])
    (hirr : Irreducible (g.map (algebraMap K[X] (RatFunc K)))) :
    ∃ u v : K[X][X], ∃ e : K[X], e ≠ 0 ∧ u * g + v * derivative g = C e := by
  have hsep := hirr.separable
  obtain ⟨a, b, hab⟩ := hsep
  obtain ⟨da, hda, ha⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors K[X]) a
  obtain ⟨db, hdb, hb⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors K[X]) b
  set ua := IsLocalization.integerNormalization (nonZeroDivisors K[X]) a
  set ub := IsLocalization.integerNormalization (nonZeroDivisors K[X]) b
  refine ⟨C db * ua, C da * ub, da * db, ?_, ?_⟩
  · exact mul_ne_zero (nonZeroDivisors.ne_zero hda) (nonZeroDivisors.ne_zero hdb)
  · apply Polynomial.map_injective (algebraMap K[X] (RatFunc K)) (IsFractionRing.injective _ _)
    have h1 := congrArg (fun p => p) hab
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, ← derivative_map]
    rw [ha, hb, ← algebraMap_smul (RatFunc K) da, ← algebraMap_smul (RatFunc K) db]
    simp only [smul_eq_C_mul, map_mul]
    linear_combination (C (algebraMap K[X] (RatFunc K) da) * C (algebraMap K[X] (RatFunc K) db)) * hab

/-- **Closed fibres, algebraic part.**  With `θ, g, d` as in `stein_alg_primitive`: for all but
finitely many irreducible `P ∈ K[t]` such that `g` has a root modulo `P`, the ring `B / P B` has a
nontrivial idempotent.

Proof sketch: `g` is irreducible over `K(t)` of characteristic `0`, hence coprime to `g'` there; clearing
denominators, `u g + v g' = C e` with `u, v ∈ A[Y]`, `e ∈ A \ 0`.  Take `F` the set of irreducible
factors of `d * e`.  For `P ∉ F` with `P ∣ g(a)`: over `κ = A/P`, `ḡ = (Y - ā) h`, with `(Y - ā)` coprime
to `h` (else `ḡ, ḡ'` have the common root `ā`, contradicting `u ḡ + v ḡ' = ē ≠ 0`), `deg h ≥ 1`.
Pick `u₁, v₁ ∈ A[Y]` with `u₁ (Y - a) + v₁ h̃ ≡ 1 mod P`; then `ε = u₁ (Y - a)` gives an idempotent
`ε(θ)` in `B / P B`.  It is nonzero and `≠ 1`: the kernel of `A[Y] → B/PB`, `Y ↦ θ`, is contained in
`(P, g)` (use `d • B ⊆ A[θ]`, `d` a unit mod `P`, and `g ∣ p` when `p(θ) = 0`). -/
theorem stein_alg_fibre {K : Type*} [Field K] [CharZero K] {B : Type*} [CommRing B]
    [Algebra K[X] B] (θ : B) (g : K[X][X]) (hg : g.Monic) (hθ : aeval θ g = 0)
    (hdvd : ∀ p : K[X][X], aeval θ p = 0 → g ∣ p) (hdeg : 2 ≤ g.natDegree)
    (hirr : Irreducible (g.map (algebraMap K[X] (RatFunc K))))
    (d : K[X]) (hd0 : d ≠ 0) (hcond : ∀ b : B, ∃ q : K[X][X], d • b = aeval θ q) :
    ∃ F : Finset K[X], ∀ P : K[X], P.Monic → Irreducible P → P ∉ F → (∃ a : K[X], P ∣ g.eval a) →
      ∃ e : B ⧸ Ideal.map (algebraMap K[X] B) (Ideal.span {P}),
        IsIdempotentElem e ∧ e ≠ 0 ∧ e ≠ 1 := by
  classical
  obtain ⟨u, v, e, he0, huv⟩ := clear_denoms g hirr
  have hde : d * e ≠ 0 := mul_ne_zero hd0 he0
  refine ⟨(UniqueFactorizationMonoid.normalizedFactors (d * e)).toFinset, ?_⟩
  intro P hPm hPirr hPF ⟨a, ha⟩
  have hPde : ¬ P ∣ d * e := by
    intro hdv
    apply hPF
    obtain ⟨r, hr, hass⟩ :=
      UniqueFactorizationMonoid.exists_mem_normalizedFactors_of_dvd hde hPirr hdv
    have h1 : normalize r = r := UniqueFactorizationMonoid.normalize_normalized_factor r hr
    have h2 : P = r := by
      rw [← hPm.normalize_eq_self, normalize_eq_normalize_iff_associated.2 hass, h1]
    rw [h2]; exact Multiset.mem_toFinset.2 hr
  haveI : (Ideal.span {P}).IsMaximal := PrincipalIdealRing.isMaximal_of_irreducible hPirr
  letI : Field (K[X] ⧸ Ideal.span {P}) := Ideal.Quotient.field _
  set π : K[X] →+* K[X] ⧸ Ideal.span {P} := Ideal.Quotient.mk (Ideal.span {P}) with hπdef
  have hπ : ∀ x, π x = 0 ↔ P ∣ x := fun x => by
    rw [hπdef, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
  have hπe : π e ≠ 0 := fun h => hPde (((hπ e).1 h).mul_left d)
  have hπd : π d ≠ 0 := fun h => hPde (((hπ d).1 h).mul_right e)
  have hπP : π P = 0 := (hπ P).2 dvd_rfl
  have hker : ∀ z : K[X][X], z.map π = 0 → C P ∣ z := by
    intro z hz
    have : z ∈ RingHom.ker (Polynomial.mapRingHom π) := by simpa using hz
    rw [Polynomial.ker_mapRingHom, hπdef, Ideal.mk_ker, Ideal.map_span, Set.image_singleton,
      Ideal.mem_span_singleton] at this
    exact this
  set I := Ideal.map (algebraMap K[X] B) (Ideal.span {P}) with hI
  have hmem : ∀ z : K[X][X], C P ∣ z → aeval θ z ∈ I := by
    rintro z ⟨w, rfl⟩
    rw [map_mul, aeval_C]
    exact Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ (Ideal.mem_span_singleton_self P))
  set gb := g.map π with hgb
  have hK : ∀ p : K[X][X], aeval θ p ∈ I → gb ∣ p.map π := by
    intro p hp
    rw [hI, Ideal.map_span, Set.image_singleton, Ideal.mem_span_singleton] at hp
    obtain ⟨c, hc⟩ := hp
    obtain ⟨q, hq⟩ := hcond c
    have h0 : aeval θ (C d * p - C P * q) = 0 := by
      rw [map_sub, map_mul, map_mul, aeval_C, aeval_C, hc, ← hq, Algebra.smul_def]
      ring
    have h1 := (Polynomial.map_dvd π (hdvd _ h0))
    rw [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_C,
      Polynomial.map_C, hπP] at h1
    simp only [map_zero, zero_mul, sub_zero] at h1
    have hu : IsUnit (C (π d)) := isUnit_C.2 (isUnit_iff_ne_zero.2 hπd)
    exact (hu.dvd_mul_left).1 h1
  have hsep : gb.Separable := by
    have h1 := congrArg (Polynomial.map π) huv
    rw [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_C,
      ← hgb, hgb, ← Polynomial.derivative_map] at h1
    refine ⟨C (π e)⁻¹ * u.map π, C (π e)⁻¹ * v.map π, ?_⟩
    have : C (π e)⁻¹ * C (π e) = (1 : (K[X] ⧸ Ideal.span {P})[X]) := by
      rw [← C_mul, inv_mul_cancel₀ hπe, C_1]
    linear_combination (C (π e)⁻¹) * h1 + this
  have hdeg' : 2 ≤ gb.natDegree := by rw [hgb, hg.natDegree_map]; exact hdeg
  have hroot : gb.IsRoot (π a) := by
    rw [Polynomial.IsRoot, hgb, Polynomial.eval_map_apply, (hπ _).2 ha]
  obtain ⟨s, hs1, hs2, hs3⟩ := field_idem gb hsep hdeg' (π a) hroot
  obtain ⟨s', hs'⟩ := Polynomial.map_surjective π Ideal.Quotient.mk_surjective s
  obtain ⟨r, hr⟩ := hs1
  obtain ⟨r', hr'⟩ := Polynomial.map_surjective π Ideal.Quotient.mk_surjective r
  refine ⟨Ideal.Quotient.mk I (aeval θ s'), ?_, ?_, ?_⟩
  · show _ * _ = _
    rw [← map_mul, Ideal.Quotient.eq]
    have hz : C P ∣ s' * s' - s' + g * r' := by
      apply hker
      rw [Polynomial.map_add, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_mul,
        hs', hr', ← hgb]
      linear_combination (-1 : (K[X] ⧸ Ideal.span {P})[X]) * hr
    have := hmem _ hz
    rw [map_add, map_mul, hθ, zero_mul, add_zero, map_sub, map_mul] at this
    exact this
  · intro h0
    rw [Ideal.Quotient.eq_zero_iff_mem] at h0
    exact hs2 (by simpa [hs'] using hK _ h0)
  · intro h1
    rw [← map_one (Ideal.Quotient.mk I), Ideal.Quotient.eq] at h1
    have h2 : aeval θ (s' - 1) ∈ I := by rw [map_sub, map_one]; exact h1
    have := hK _ h2
    rw [Polynomial.map_sub, hs', Polynomial.map_one] at this
    exact hs3 (by simpa using this.neg_right)

end KLOS.Lsim

end
