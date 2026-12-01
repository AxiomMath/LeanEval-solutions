module

public import Mathlib.RingTheory.Nullstellensatz
public import Mathlib.RingTheory.KrullDimension.NonZeroDivisors
public import Mathlib.RingTheory.KrullDimension.Polynomial
public import StacksFrontier.RingTheory.KrullDimension.FiniteTypeOverField

set_option maxSynthPendingDepth 3

/-!
# Algebra of cones in affine space (helper for `closureDim_add_two_le_of_avoided`)

* `exists_nonzero_point`: an irreducible closed cone `V(p) ⊆ 𝔸ᴺ` of dimension `≥ r + 1` meets the
  common zero set of any `r` polynomials vanishing at `0` in a nonzero point (Krull's height theorem
  and `dim S = height 𝔪`).
* `exists_minimalPrime_dim_ge`: some minimal prime of `J` has `dim A/p ≥ dim A/J`.
* `Cone`: minimal primes of a scaling-stable ideal are scaling-stable.
-/

@[expose] public noncomputable section

open MvPolynomial

namespace KLOS.Ji.Cone

variable {k : Type*} [Field k] [IsAlgClosed k] {N : ℕ}

/-- Krull intersection: a closed cone `V(p)` of dimension `≥ r + 1` meets `V(ℓ₁, …, ℓᵣ)` (with `ℓᵢ`
vanishing at the origin) in a nonzero point. -/
theorem exists_nonzero_point {p : Ideal (MvPolynomial (Fin N) k)} [p.IsPrime]
    (hp0 : p ≤ vanishingIdeal k ({0} : Set (Fin N → k))) {r : ℕ}
    (ℓ : Fin r → MvPolynomial (Fin N) k)
    (hℓ : ∀ i, ℓ i ∈ vanishingIdeal k ({0} : Set (Fin N → k)))
    (hdim : ((r + 1 : ℕ) : WithBot ℕ∞) ≤ ringKrullDim (MvPolynomial (Fin N) k ⧸ p)) :
    ∃ y : Fin N → k, y ≠ 0 ∧ y ∈ zeroLocus k p ∧ ∀ i, eval y (ℓ i) = 0 := by
  classical
  set m0 : Ideal (MvPolynomial (Fin N) k) := vanishingIdeal k ({0} : Set (Fin N → k)) with hm0
  have hm0max : m0.IsMaximal := isMaximal_iff_eq_vanishingIdeal_singleton.2 ⟨0, rfl⟩
  let mk := Ideal.Quotient.mk p
  have hsurj : Function.Surjective mk := Ideal.Quotient.mk_surjective
  have hcm : Ideal.comap mk (Ideal.map mk m0) = m0 := by
    rw [Ideal.comap_map_of_surjective mk hsurj, ← RingHom.ker_eq_comap_bot, Ideal.mk_ker]
    exact sup_eq_left.2 hp0
  have hMmax : (Ideal.map mk m0).IsMaximal := by
    rcases Ideal.map_eq_top_or_isMaximal_of_surjective mk hsurj hm0max with h | h
    · exfalso
      rw [h, Ideal.comap_top] at hcm
      exact hm0max.ne_top hcm.symm
    · exact h
  set M := Ideal.map mk m0 with hM
  let s : Finset (MvPolynomial (Fin N) k ⧸ p) := Finset.univ.image fun i => mk (ℓ i)
  have hsM : Ideal.span (s : Set (MvPolynomial (Fin N) k ⧸ p)) ≤ M := by
    rw [Ideal.span_le]
    intro x hx
    simp only [s, Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.mem_range] at hx
    obtain ⟨i, rfl⟩ := hx
    exact Ideal.mem_map_of_mem mk (hℓ i)
  obtain ⟨Q, hQ, hQM⟩ := Ideal.exists_minimalPrimes_le hsM
  haveI : Q.IsPrime := hQ.1.1
  have hQM' : Q ≠ M := by
    intro hQeq
    rw [hQeq] at hQ
    have h1 := Ideal.height_le_card_of_mem_minimalPrimes_span_finset hQ
    have h2 : (s.card : ℕ∞) ≤ r := by
      exact_mod_cast (Finset.card_image_le.trans (by simp))
    have h3 := h1.trans h2
    haveI : IsDomain (MvPolynomial (Fin N) k ⧸ p) := Ideal.Quotient.isDomain p
    haveI : Algebra.FiniteType k (MvPolynomial (Fin N) k ⧸ p) :=
      (inferInstance : Algebra.FiniteType k (MvPolynomial (Fin N) k)).of_surjective (Ideal.Quotient.mkₐ k p)
        Ideal.Quotient.mk_surjective
    have h4 := (Algebra.FiniteType.ringKrullDim_eq_height_of_isMaximal_and_length_eq_ringKrullDim
      k (MvPolynomial (Fin N) k ⧸ p)).1 M
    rw [h4] at hdim
    have : ((r + 1 : ℕ) : ℕ∞) ≤ M.height := by exact_mod_cast hdim
    have := this.trans h3
    have : ((r + 1 : ℕ) : ℕ∞) ≤ r := this
    exact absurd (by exact_mod_cast this : r + 1 ≤ r) (by omega)
  set q := Ideal.comap mk Q with hq
  haveI : q.IsPrime := Ideal.comap_isPrime mk Q
  have hqm0 : q ≤ m0 := by
    rw [← hcm]; exact Ideal.comap_mono hQM
  have hqne : q ≠ m0 := by
    intro h
    apply hQM'
    have := Ideal.map_comap_of_surjective mk hsurj Q
    rw [← hq, h] at this
    exact this.symm
  have hpq : p ≤ q := by
    intro x hx
    show mk x ∈ Q
    rw [(Ideal.Quotient.eq_zero_iff_mem).2 hx]; exact Q.zero_mem
  have hℓq : ∀ i, ℓ i ∈ q := by
    intro i
    show mk (ℓ i) ∈ Q
    apply hQ.1.2
    apply Ideal.subset_span
    simp [s]
  -- Nullstellensatz
  by_contra hcon
  push Not at hcon
  have hsub : zeroLocus k q ⊆ {0} := by
    intro y hy
    by_contra hy0
    obtain ⟨i, hi⟩ := hcon y hy0 (zeroLocus_anti_mono hpq hy)
    exact hi (by simpa using hy _ (hℓq i))
  have h5 : m0 ≤ q := by
    have := vanishingIdeal_anti_mono (k := k) (K := k) hsub
    rwa [IsPrime.vanishingIdeal_zeroLocus] at this
  exact hqne (le_antisymm hqm0 h5)

/-- Some minimal prime `p` of `J` has `dim R/p ≥ dim R/J`. -/
theorem exists_minimalPrime_dim_ge {R : Type*} [CommRing R] [IsNoetherianRing R] (J : Ideal R)
    (hJ : J ≠ ⊤) :
    ∃ p ∈ J.minimalPrimes, ringKrullDim (R ⧸ J) ≤ ringKrullDim (R ⧸ p) := by
  classical
  have hfin := Ideal.finite_minimalPrimes_of_isNoetherianRing R J
  obtain ⟨⟨p0, hp0⟩⟩ := Ideal.nonempty_minimalPrimes hJ
  obtain ⟨p, hp, hmax⟩ := Set.exists_max_image _ (fun p : Ideal R => ringKrullDim (R ⧸ p)) hfin
    ⟨p0, hp0⟩
  refine ⟨p, hp, ?_⟩
  rw [ringKrullDim_quotient]
  unfold Order.krullDim
  refine iSup_le fun l => ?_
  obtain ⟨p', hp', hle⟩ := Ideal.exists_minimalPrimes_le (J := l.head.1.asIdeal)
    (by simpa using (PrimeSpectrum.mem_zeroLocus _ _).1 l.head.2)
  refine le_trans ?_ (hmax p' hp')
  rw [ringKrullDim_quotient]
  haveI : p'.IsPrime := hp'.1.1
  let l' : LTSeries (PrimeSpectrum.zeroLocus (R := R) p') :=
    LTSeries.mk l.length (fun i => ⟨(l i).1, by
      rw [PrimeSpectrum.mem_zeroLocus]
      exact hle.trans (l.head_le i)⟩) (fun i j h => l.strictMono h)
  exact Order.LTSeries.length_le_krullDim l'

/-- Scaling `X i ↦ c X i`. -/
def scale (c : k) : MvPolynomial (Fin N) k →ₐ[k] MvPolynomial (Fin N) k :=
  aeval fun i => C c * X i

theorem eval_scale (c : k) (y : Fin N → k) (f : MvPolynomial (Fin N) k) :
    eval y (scale c f) = eval (c • y) f := by
  have : (aeval y).comp (scale c) = aeval (c • y) := by
    refine MvPolynomial.algHom_ext fun i => ?_
    simp [scale]
  have h := congrArg (fun g => g f) this
  simpa using h

theorem scale_scale (c d : k) (f : MvPolynomial (Fin N) k) :
    scale c (scale d f) = scale (d * c) f := by
  have : (scale (N := N) c).comp (scale d) = scale (d * c) := by
    refine MvPolynomial.algHom_ext fun i => ?_
    simp only [AlgHom.comp_apply, scale, aeval_X, map_mul, aeval_C, algebraMap_eq]
    ring
  exact congrArg (fun g => g f) this

theorem scale_one (f : MvPolynomial (Fin N) k) : scale (1 : k) f = f := by
  have : scale (N := N) (1 : k) = AlgHom.id k (MvPolynomial (Fin N) k) := by
    refine MvPolynomial.algHom_ext fun i => ?_
    simp [scale]
  exact congrArg (fun g => g f) this

/-- The set of points of a polynomial ring's scaling: comap of an ideal under `scale c`. -/
theorem comap_scale_mem_minimalPrimes {J : Ideal (MvPolynomial (Fin N) k)}
    (hJ : ∀ c : k, c ≠ 0 → ∀ f, f ∈ J → scale c f ∈ J) {c : k} (hc : c ≠ 0)
    {q : Ideal (MvPolynomial (Fin N) k)} (hq : q ∈ J.minimalPrimes) :
    Ideal.comap (scale c) q ∈ J.minimalPrimes := by
  haveI : q.IsPrime := hq.1.1
  have hcc : ∀ f : MvPolynomial (Fin N) k, scale c (scale c⁻¹ f) = f := fun f => by
    rw [scale_scale, inv_mul_cancel₀ hc, scale_one]
  have hcc' : ∀ f : MvPolynomial (Fin N) k, scale c⁻¹ (scale c f) = f := fun f => by
    rw [scale_scale, mul_inv_cancel₀ hc, scale_one]
  refine ⟨⟨Ideal.comap_isPrime _ _, fun f hf => hq.1.2 (hJ c hc f hf)⟩, ?_⟩
  rintro r ⟨hr, hJr⟩ hrq
  haveI : r.IsPrime := hr
  have hr'p : (Ideal.comap (scale (N := N) c⁻¹) r).IsPrime := Ideal.comap_isPrime _ _
  have h1 : J ≤ Ideal.comap (scale (N := N) c⁻¹) r := fun f hf =>
    hJr (hJ c⁻¹ (inv_ne_zero hc) f hf)
  have h2 : Ideal.comap (scale (N := N) c⁻¹) r ≤ q := by
    intro f hf
    have : scale c (scale c⁻¹ f) ∈ q := hrq hf
    rwa [hcc] at this
  have h3 := hq.2 ⟨hr'p, h1⟩ h2
  intro f hf
  have : scale c f ∈ Ideal.comap (scale (N := N) c⁻¹) r := h3 hf
  have : scale c⁻¹ (scale c f) ∈ r := this
  rwa [hcc'] at this

theorem comap_scale_comap (c d : k) (h : c * d = 1) (q : Ideal (MvPolynomial (Fin N) k)) :
    Ideal.comap (scale (N := N) c) (Ideal.comap (scale d) q) = q := by
  ext f
  simp only [Ideal.mem_comap, scale_scale, h, scale_one]

/-- A minimal prime of a scaling-stable ideal is scaling-stable (`k` algebraically closed:
the group `kˣ` is divisible and acts on the finite set of minimal primes). -/
theorem comap_scale_eq {J : Ideal (MvPolynomial (Fin N) k)}
    (hJ : ∀ c : k, c ≠ 0 → ∀ f, f ∈ J → scale c f ∈ J) {p : Ideal (MvPolynomial (Fin N) k)}
    (hp : p ∈ J.minimalPrimes) {c : k} (hc : c ≠ 0) : Ideal.comap (scale c) p = p := by
  classical
  have hfin := Ideal.finite_minimalPrimes_of_isNoetherianRing (MvPolynomial (Fin N) k) J
  haveI : Finite J.minimalPrimes := hfin.to_subtype
  haveI := Fintype.ofFinite J.minimalPrimes
  let π : kˣ →* Equiv.Perm J.minimalPrimes := MonoidHom.mk' (fun u =>
    { toFun := fun q => ⟨Ideal.comap (scale (u : k)) q.1,
        comap_scale_mem_minimalPrimes hJ u.ne_zero q.2⟩
      invFun := fun q => ⟨Ideal.comap (scale ((u⁻¹ : kˣ) : k)) q.1,
        comap_scale_mem_minimalPrimes hJ (u⁻¹).ne_zero q.2⟩
      left_inv := fun q => Subtype.ext (by
        simp only
        exact comap_scale_comap _ _ (by simp) q.1)
      right_inv := fun q => Subtype.ext (by
        simp only
        exact comap_scale_comap _ _ (by simp) q.1) }) (by
    intro u v
    ext q : 2
    simp only [Equiv.Perm.mul_apply, Equiv.coe_fn_mk]
    ext f
    simp [Ideal.mem_comap, scale_scale, Units.val_mul])
  have hm : 0 < Fintype.card (Equiv.Perm J.minimalPrimes) := Fintype.card_pos
  obtain ⟨d, hd⟩ := IsAlgClosed.exists_pow_nat_eq c hm
  have hd0 : d ≠ 0 := by
    rintro rfl
    rw [zero_pow hm.ne'] at hd
    exact hc hd.symm
  have hu : (Units.mk0 d hd0) ^ Fintype.card (Equiv.Perm J.minimalPrimes) = Units.mk0 c hc :=
    Units.ext (by simpa using hd)
  have h1 : π (Units.mk0 c hc) = 1 := by
    rw [← hu, map_pow]; exact pow_card_eq_one
  have h2 := congrArg (fun g => (g ⟨p, hp⟩).1) h1
  simpa [π] using h2

/-- A proper scaling-stable ideal of the polynomial ring is contained in the maximal ideal of
the origin (the cone `V(p)` contains `0`). -/
theorem le_vanishingIdeal_zero {p : Ideal (MvPolynomial (Fin N) k)} (hp : p ≠ ⊤)
    (hs : ∀ c : k, c ≠ 0 → ∀ f, f ∈ p → scale c f ∈ p) :
    p ≤ vanishingIdeal k ({0} : Set (Fin N → k)) := by
  obtain ⟨m, hm, hpm⟩ := Ideal.exists_le_maximal p hp
  obtain ⟨y, rfl⟩ := eq_vanishingIdeal_singleton_of_isMaximal k hm
  intro f hf
  rw [mem_vanishingIdeal_iff]
  rintro x rfl
  let ψ : MvPolynomial (Fin N) k →ₐ[k] Polynomial k :=
    aeval fun i => Polynomial.C (y i) * Polynomial.X
  have hψ : ∀ c : k, Polynomial.eval c (ψ f) = eval (c • y) f := by
    intro c
    have : (Polynomial.aeval c).comp ψ = aeval (c • y) := by
      refine MvPolynomial.algHom_ext fun i => ?_
      simp only [AlgHom.comp_apply, ψ, aeval_X, map_mul, Polynomial.aeval_C, Polynomial.aeval_X,
        Pi.smul_apply, smul_eq_mul, Algebra.algebraMap_self, RingHom.id_apply]
      ring
    have h := congrArg (fun g => g f) this
    simpa using h
  have hroot : ∀ c : k, c ≠ 0 → Polynomial.IsRoot (ψ f) c := by
    intro c hc
    show Polynomial.eval c (ψ f) = 0
    rw [hψ, ← eval_scale]
    have h1 := hpm (hs c hc f hf)
    have := (mem_vanishingIdeal_iff.1 h1) y rfl
    simpa using this
  have h0 : ψ f = 0 := by
    apply Polynomial.eq_zero_of_infinite_isRoot
    exact ((Set.infinite_univ (α := k)).diff (Set.finite_singleton (0 : k))).mono
      fun c hc => hroot c hc.2
  have := hψ 0
  rw [h0, Polynomial.eval_zero, zero_smul] at this
  simpa using this.symm

end KLOS.Ji.Cone

end
