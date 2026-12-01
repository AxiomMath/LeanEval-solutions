module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Core.Chow.N1.Calc.Forms
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Core.Chow.N1.Calc.CutoutAlgMain
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Core.Chow.N1.Calc.CutoutAlgPoint
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Core.Chow.N1.Calc.HilbInfra
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Core.Chow.N1.Calc.HilbDim

set_option maxSynthPendingDepth 3

/-!
# Hilbert-polynomial degree and the classical cut-out theorem (pure commutative algebra)

`IsHilbDeg I d δ` : the Hilbert function `n ↦ dim_K (K[x]/I)_n` of a homogeneous ideal is, for
`n ≫ 0`, a rational polynomial of degree exactly `d` with `d! · (leading coefficient) = δ > 0`
(i.e. `Proj K[x]/I` has dimension `d` and degree `δ`).

Leaves (EXTERNAL / classical, see the docstrings):
* `cutout_alg` : a homogeneous prime of degree `δ` is cut out by forms of degree `t ≥ max 1 δ`;
* `hilbDeg_le_of_minimal` : degree of a top-dimensional component of the base change of a prime;
* `exists_hilbDeg_of_dim` : Hilbert's dimension theorem for `Proj`.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Classical Limits Filter

universe u

namespace KLOS.Chow.N1.Calc.Emb

attribute [local instance] MvPolynomial.gradedAlgebra

variable {m : ℕ}

/-- **(A1-core, EXTERNAL / classical.)** The projection argument itself: for `K` algebraically
closed, `P` a relevant homogeneous prime with `IsHilbDeg P d δ` and `Q` a relevant homogeneous prime
with `P ⊄ Q`, there is a form of some degree `s ≤ δ` in `P` not in `Q`.  See `cutout_alg` for the
intended proof (generic linear projection to `ℙ^{d+1}`, hypersurface of degree `≤ δ`). -/
theorem cutout_alg_core {K : Type u} [Field K] [IsAlgClosed K] (P Q : PS m K) (d δ : ℕ)
    (hP : IsHilbDeg P.asHomogeneousIdeal.toIdeal d δ)
    (hPQ : ¬ P.asHomogeneousIdeal ≤ Q.asHomogeneousIdeal) :
    ∃ (s : ℕ) (F : Poly m K), s ≤ δ ∧ F.IsHomogeneous s ∧ F ∈ P.asHomogeneousIdeal.toIdeal ∧
      F ∉ Q.asHomogeneousIdeal.toIdeal := by
  have hnle : ¬ P.asHomogeneousIdeal.toIdeal ≤ Q.asHomogeneousIdeal.toIdeal := hPQ
  obtain ⟨f, hfP, hfQ⟩ := Set.not_subset.1 hnle
  obtain ⟨a, haQ, hfa⟩ := exists_point_of_not_mem Q.asHomogeneousIdeal.toIdeal Q.isPrime f hfQ
  obtain ⟨s, F, hs, hF, hFP, hFa⟩ := exists_form_of_point P.asHomogeneousIdeal.toIdeal P.isPrime
    P.asHomogeneousIdeal.isHomogeneous hP a f hfP hfa
  exact ⟨s, F, hs, hF, hFP, fun h => hFa (haQ F h)⟩

/-- A relevant homogeneous prime misses some coordinate. -/
theorem exists_X_not_mem {K : Type u} [Field K] (Q : PS m K) :
    ∃ i, (MvPolynomial.X i : Poly m K) ∉ Q.asHomogeneousIdeal.toIdeal := by
  by_contra hall
  push Not at hall
  apply Q.not_irrelevant_le
  intro a ha
  have ha0 : a.coeff 0 = 0 := by
    have h0 : ((DirectSum.decompose (MvPolynomial.homogeneousSubmodule (Fin (m + 1)) K) a 0 :
        _) : Poly m K) = 0 := (HomogeneousIdeal.mem_irrelevant_iff _ a).1 ha
    rw [show ((DirectSum.decompose (MvPolynomial.homogeneousSubmodule (Fin (m + 1)) K) a 0 :
        _) : Poly m K) = MvPolynomial.homogeneousComponent 0 a from
      MvPolynomial.decomposition.decompose'_apply a 0,
      MvPolynomial.homogeneousComponent_zero] at h0
    exact MvPolynomial.C_eq_zero.1 h0
  have : a ∈ Ideal.span (MvPolynomial.X '' (Set.univ : Set (Fin (m + 1))) : Set (Poly m K)) := by
    rw [MvPolynomial.mem_ideal_span_X_image]
    intro d hd
    have hd0 : d ≠ 0 := by
      rintro rfl
      exact (MvPolynomial.mem_support_iff.1 hd) ha0
    obtain ⟨i, hi⟩ := Finsupp.ne_iff.1 hd0
    exact ⟨i, Set.mem_univ _, by simpa using hi⟩
  refine Ideal.span_le.2 ?_ this
  rintro _ ⟨i, -, rfl⟩
  exact hall i

/-- **(A1, EXTERNAL / classical.)** Let `K` be algebraically closed, `P` a relevant homogeneous prime
of `K[x₀..x_m]` with `IsHilbDeg P d δ` (a variety of dimension `d`, degree `δ`), and `Q` a relevant
homogeneous prime with `P ⊄ Q` (a point of `ℙ^m` off the variety).  Then for every `t ≥ max 1 δ` there
is a form of degree `t` in `P` not in `Q`: *a variety of degree `δ` is cut out by hypersurfaces of
degree `δ`* (Mumford, *Algebraic geometry I*, Thm 5.5 / Harris, *Algebraic Geometry* Thm 18.?;
`t ≥ δ`: multiply by a coordinate `x_i ∉ Q`).  Intended proof: generic linear projection
`π : ℙ^m ⇢ ℙ^{d+1}` from a centre `Λ` with `Λ ∩ V(P) = ∅` and `π(q) ∉ π(V(P))` (dimension count
over the infinite field `K`); `π(V(P))` is a hypersurface `V(G)` of degree `deg V(P)/deg(π|V) ≤ δ`
(Hilbert polynomials of the finite module `K[x]/P` over `K[y₀..y_{d}]`, i.e. Noether
normalisation: minimal polynomial of a primitive element, char `0`); then `G(π(x)) ∈ P`, of degree
`≤ δ`, `∉ Q`; finally multiply by a coordinate to raise the degree to `t`. -/
theorem cutout_alg {K : Type u} [Field K] [IsAlgClosed K] (P Q : PS m K) (d δ : ℕ)
    (hP : IsHilbDeg P.asHomogeneousIdeal.toIdeal d δ)
    (hPQ : ¬ P.asHomogeneousIdeal ≤ Q.asHomogeneousIdeal) (t : ℕ) (ht : max 1 δ ≤ t) :
    ∃ F : Poly m K, F.IsHomogeneous t ∧ F ∈ P.asHomogeneousIdeal.toIdeal ∧
      F ∉ Q.asHomogeneousIdeal.toIdeal := by
  obtain ⟨s, F, hs, hF, hFP, hFQ⟩ := cutout_alg_core P Q d δ hP hPQ
  obtain ⟨i, hi⟩ := exists_X_not_mem Q
  have hst : s ≤ t := hs.trans ((le_max_right _ _).trans ht)
  refine ⟨F * MvPolynomial.X i ^ (t - s), ?_, Ideal.mul_mem_right _ _ hFP, ?_⟩
  · have := hF.mul ((MvPolynomial.isHomogeneous_X K i).pow (t - s))
    simpa [Nat.add_sub_cancel' hst] using this
  · intro h
    rcases Ideal.IsPrime.mem_or_mem Q.isPrime h with h | h
    · exact hFQ h
    · exact hi (Ideal.IsPrime.mem_of_pow_mem Q.isPrime _ h)

/-- **(A2, EXTERNAL / classical.)** Let `𝔭` be a relevant homogeneous prime of `k[x]` with
`IsHilbDeg 𝔭 d δ`, `k ⊆ Ω`, and `P` a relevant homogeneous prime of `Ω[x]` minimal over
`𝔭·Ω[x]` with `IsHilbDeg P d δ'` (a component of top dimension `d`).  Then `δ' ≤ δ`.
Intended proof: `(k[x]/𝔭) ⊗_k Ω = Ω[x]/𝔭Ω[x]` has the same Hilbert function as `k[x]/𝔭`
(`finrank` is invariant under field extension), a prime filtration of this graded module has
quotients `(Ω[x]/P_i)(-a_i)` and the multiplicity `d! · leading coeff` is additive over the
top-dimensional primes, with the multiplicity of `P` at least `1`. -/
theorem hilbDeg_le_of_minimal {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω]
    (𝔭 : PS m k) (P : PS m Ω) (d δ δ' : ℕ) (h𝔭 : IsHilbDeg 𝔭.asHomogeneousIdeal.toIdeal d δ)
    (hmin : P.asHomogeneousIdeal.toIdeal ∈
      (Ideal.map (MvPolynomial.map (algebraMap k Ω)) 𝔭.asHomogeneousIdeal.toIdeal).minimalPrimes)
    (hP : IsHilbDeg P.asHomogeneousIdeal.toIdeal d δ') : δ' ≤ δ := by
  obtain ⟨p, hdeg, hc, hδ, hev⟩ := h𝔭
  obtain ⟨p', hdeg', hc', hδ', hev'⟩ := hP
  set I := Ideal.map (MvPolynomial.map (algebraMap k Ω)) 𝔭.asHomogeneousIdeal.toIdeal with hI
  have hIhom : IsHom I := isHom_map _ 𝔭.asHomogeneousIdeal.isHomogeneous
  obtain ⟨r, Q, a, hQ, hsum, hmin'⟩ := exists_shifted_prime_decomp I hIhom
  obtain ⟨i0, hi0⟩ := hmin' _ hmin
  choose pp hpp using fun i => exists_hilbPoly (Q i) (hQ i).2.1
  set rr : Fin r → Polynomial ℚ := fun i => (pp i).comp (Polynomial.X - Polynomial.C (a i : ℚ))
    with hrr
  have hrr_ev : ∀ i, ∀ᶠ n : ℕ in atTop,
      (hilbFn (Q i) (n - a i) : ℚ) = (rr i).eval (n : ℚ) := by
    intro i
    filter_upwards [(tendsto_sub_atTop_nat (a i)).eventually (hpp i), eventually_ge_atTop (a i)]
      with n hn hna
    rw [hn, hrr]
    simp [Nat.cast_sub hna]
  have hall := eventually_all.2 hrr_ev
  have hpsum : p = ∑ i, rr i := by
    refine poly_eq_of_eventually_eval_eq ?_
    filter_upwards [hall, hsum, hev] with n h1 h2 h3
    rw [← h3, ← finrank_quotPiece_map (Ω := Ω)] 
    change (hilbFn I n : ℚ) = _
    rw [h2, Polynomial.eval_finset_sum]
    push_cast
    exact Finset.sum_congr rfl fun i _ => h1 i
  have hpp0 : pp i0 = p' := by
    refine poly_eq_of_eventually_eval_eq ?_
    filter_upwards [hpp i0, hev'] with n h1 h2
    rw [← h1, ← h2, hi0]
    rfl
  have hr0 : rr i0 = p'.comp (Polynomial.X - Polynomial.C (a i0 : ℚ)) := by rw [hrr]; simp only [hpp0]
  have hdeg_r0 : (rr i0).natDegree = d := by
    rw [hr0, Polynomial.natDegree_comp, Polynomial.natDegree_X_sub_C, mul_one, hdeg']
  have hcoef_r0 : (rr i0).coeff d = p'.coeff d := by
    have h1 : (rr i0).coeff (rr i0).natDegree = p'.coeff p'.natDegree := by
      rw [Polynomial.coeff_natDegree, Polynomial.coeff_natDegree, hr0, Polynomial.leadingCoeff_comp
        (by rw [Polynomial.natDegree_X_sub_C]; exact one_ne_zero), Polynomial.leadingCoeff_X_sub_C,
        one_pow, mul_one]
    rwa [hdeg_r0, hdeg'] at h1
  set T : Polynomial ℚ := ∑ i ∈ Finset.univ.erase i0, rr i with hT
  have hpT : p = rr i0 + T := by
    rw [hpsum, hT]; exact (Finset.add_sum_erase _ _ (Finset.mem_univ i0)).symm
  have hTnn : ∀ᶠ n : ℕ in atTop, 0 ≤ T.eval (n : ℚ) := by
    filter_upwards [hall] with n h1
    rw [hT, Polynomial.eval_finset_sum]
    exact Finset.sum_nonneg fun i _ => by rw [← h1 i]; positivity
  have hTdeg : T.natDegree ≤ d := by
    have : T = p - rr i0 := by rw [hpT]; ring
    rw [this]
    exact (Polynomial.natDegree_sub_le _ _).trans (max_le hdeg.le hdeg_r0.le)
  have hTc : 0 ≤ T.coeff d := by
    rcases hTdeg.lt_or_eq with h | h
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt h]
    · rw [← h, Polynomial.coeff_natDegree]
      exact leadingCoeff_nonneg_of_eventually_nonneg_nat T hTnn
  have hcoef : p'.coeff d ≤ p.coeff d := by
    rw [hpT, Polynomial.coeff_add, hcoef_r0]; linarith
  have : (δ' : ℚ) ≤ δ := by
    rw [← hδ, ← hδ']
    exact mul_le_mul_of_nonneg_right hcoef (by positivity)
  exact_mod_cast this

/-- **(A3a, EXTERNAL / classical: Hilbert's dimension theorem.)** The closed subset
`closure {P} ⊆ ℙ^m_K` (`P` a homogeneous prime) has dimension `d` iff the Hilbert polynomial of
`K[x]/P` has degree `d`; here the direction needed, together with positivity of the leading
coefficient. -/
theorem exists_hilbDeg_of_dim {K : Type u} [Field K] (P : PS m K) (d : ℕ)
    (hd : topologicalKrullDim (closure ({P} : Set (PS m K))) = d) :
    ∃ δ : ℕ, IsHilbDeg P.asHomogeneousIdeal.toIdeal d δ := by
  obtain ⟨p, hp⟩ := exists_hilbPoly P.asHomogeneousIdeal.toIdeal P.asHomogeneousIdeal.isHomogeneous
  have hdeg : p.natDegree = d := by
    have := topologicalKrullDim_closure_eq_natDegree P p hp
    rw [this] at hd
    exact_mod_cast hd
  have hnn : ∀ᶠ n : ℕ in Filter.atTop, 0 ≤ p.eval (n : ℚ) := by
    filter_upwards [hp] with n hn
    rw [← hn]; positivity
  have hlc := leadingCoeff_nonneg_of_eventually_nonneg_nat p hnn
  have hp0 : p ≠ 0 := by
    intro h0
    obtain ⟨n, hn⟩ := hp.exists
    have := one_le_hilbFn P n
    rw [h0] at hn
    simp only [Polynomial.eval_zero] at hn
    have : (1 : ℚ) ≤ hilbFn P.asHomogeneousIdeal.toIdeal n := by exact_mod_cast this
    linarith
  have hcpos : 0 < p.coeff d := by
    rw [← hdeg]
    exact lt_of_le_of_ne hlc (fun h => hp0 (Polynomial.leadingCoeff_eq_zero.1 h.symm))
  obtain ⟨z, hz⟩ := exists_intCast_eq_factorial_mul_coeff' (h := p) (k := d) hdeg.le
    (hp.mono fun n hn => ⟨hilbFn P.asHomogeneousIdeal.toIdeal n, by rw [← hn]; simp⟩)
  have hzpos : 0 < z := by
    have : (0 : ℚ) < z := by rw [hz]; positivity
    exact_mod_cast this
  refine ⟨z.toNat, p, hdeg, hcpos, ?_, hp⟩
  have : ((z.toNat : ℕ) : ℚ) = z := by exact_mod_cast Int.toNat_of_nonneg hzpos.le
  rw [this, hz]; ring

end KLOS.Chow.N1.Calc.Emb

end
