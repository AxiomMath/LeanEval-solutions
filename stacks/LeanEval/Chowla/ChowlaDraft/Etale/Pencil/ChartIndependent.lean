module

public import LeanEval.Chowla.ChowlaDraft.Etale.Pencil.ULA
public import LeanEval.Chowla.ChowlaDraft.Etale.MainEstimate.Boundary

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 100000

/-!
# SNC charts of the pencil from independence of the boundary forms

`exists_affineChartAlgData` (in `AffineChartAlg.lean`) is stated for a point over a *good* open `V`, but
its proof only uses goodness through the bound `#{α ∈ roots g | ℓ_α ∈ P} ≤ t` and through the existence of a
basic open `D(b) ⊆ V` containing `π P`.  Here we state it with these two as hypotheses, so that it applies
to points of the non-good fibre (over `c = (1, 0)`) that are not bad.
-/

@[expose] public noncomputable section

open Polynomial CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

namespace ChowlaDraft.Pencil

section AffineChart

variable {k : Type u} [Field k] [DecidableEq k] {f g : k[X]} {t : ℕ}

open scoped Classical in
/-- **Algebraic SNC chart from the cardinality bound** (generalization of `exists_affineChartAlgData`):
if at most `t` roots `α` of `g` have `ℓ_α ∈ P` and `D(b) ⊆ V` is a basic open around `π P`, then there is an
`AffineChartAlgData` for `P` over `V`. -/
theorem exists_affineChartAlgData_of_card_le [IsAlgClosed k] (hg : g.Monic) (V : (pencilBase k).Opens)
    (P : PrimeSpectrum (FibreRing k t))
    (hcard' : (g.roots.toFinset.filter (fun α => pencilLin f t α ∈ P.asIdeal)).card ≤ t)
    (b : BaseRing k)
    (hbP : b ∉ P.asIdeal.comap (algebraMap (BaseRing k) (FibreRing k t)))
    (hbV : ∀ p : PrimeSpectrum (BaseRing k), b ∉ p.asIdeal → p ∈ V) :
    Nonempty (AffineChartAlgData (f := f) (g := g) V P) := by
  classical
  have hCb : (MvPolynomial.C b : FibreRing k t) ∉ P.asIdeal := hbP
  obtain ⟨Q, hQ⟩ := exists_prime_over_map b P hCb
  set S : Finset k := g.roots.toFinset.filter (fun α => pencilLin f t α ∈ P.asIdeal) with hS
  have hcard : Fintype.card S ≤ t := by simpa [hS] using hcard'
  obtain ⟨ι⟩ : Nonempty (S ↪ Fin t) := Function.Embedding.nonempty_of_card_le (by simpa using hcard)
  set R := Localization.Away b with hR
  letI : Algebra k R := ((algebraMap (BaseRing k) R).comp (algebraMap k (BaseRing k))).toAlgebra
  haveI : Infinite k := inferInstance
  haveI : Q.asIdeal.IsPrime := Q.isPrime
  obtain ⟨τ, hτ1, hτ2⟩ := exists_affine_coord_change
    ((algebraMap (BaseRing k) R).comp (algebraMap k (BaseRing k))) t S ι
    (fun α => algebraMap (BaseRing k) R
      (MvPolynomial.X 0 * MvPolynomial.C (f.eval α) + MvPolynomial.X 1 * MvPolynomial.C (α ^ t)))
    Q.asIdeal
  set ℓ' : k → MvPolynomial (Fin t) R :=
    fun α => MvPolynomial.map (algebraMap (BaseRing k) R) (pencilLin f t α) with hℓ'def
  have hℓ' : ∀ α : S, ℓ' α = τ (MvPolynomial.X (ι α)) := by
    intro α
    rw [hτ1 α]
    simp [ℓ', pencilLin]
  set K : Finset (Fin t) := Finset.univ.map ι with hK
  set m : Fin t → ℕ := fun i => ∑ α : S, if ι α = i then g.roots.count (α : k) else 0 with hm
  have hmι : ∀ α : S, m (ι α) = g.roots.count (α : k) := by
    intro α
    simp [m, ι.injective.eq_iff]
  set u₀ : MvPolynomial (Fin t) R := ((g.roots.filter (fun α => α ∉ S)).map ℓ').prod with hu₀
  have hSroots : ∀ α : S, (α : k) ∈ g.roots := fun α => by
    have := α.2
    simp only [hS, Finset.mem_filter, Multiset.mem_toFinset] at this
    exact this.1
  refine ⟨⟨b, hbP, fun p hp => hbV p hp, τ, K, m, ?_, u₀, ?_, Q, ?_, ?_⟩⟩
  · intro i hi
    obtain ⟨α, -, rfl⟩ := Finset.mem_map.1 hi
    rw [hmι]
    exact Multiset.count_pos.2 (hSroots α)
  · rw [pencilNorm_eq_prod hg, map_multiset_prod, Multiset.map_map]
    have hsplit : (g.roots.map ((MvPolynomial.map (algebraMap (BaseRing k) R)) ∘ pencilLin f t)).prod =
        u₀ * ((g.roots.filter (fun α => α ∈ S)).map ℓ').prod := by
      rw [hu₀, mul_comm, ← Multiset.prod_add, ← Multiset.map_add, Multiset.filter_add_not]
      rfl
    rw [hsplit]
    congr 1
    have hfin : (g.roots.filter (fun α => α ∈ S)).toFinset = S := by
      ext α
      simp only [Multiset.toFinset_filter, Finset.mem_filter, Multiset.mem_toFinset, hS]
      constructor
      · exact fun h => h.2
      · intro h
        exact ⟨h.1, h⟩
    rw [Finset.prod_multiset_map_count, hfin]
    have hcount : ∀ α ∈ S, (g.roots.filter (fun α => α ∈ S)).count α = g.roots.count α :=
      fun α hα => Multiset.count_filter_of_pos hα
    rw [Finset.prod_congr rfl (fun α hα => by rw [hcount α hα]), ← Finset.prod_coe_sort S]
    rw [hK, Finset.prod_map, map_prod]
    refine Finset.prod_congr rfl fun α _ => ?_
    rw [hmι, map_pow, hℓ']
  · exact congrArg PrimeSpectrum.asIdeal hQ
  · haveI := Q.isPrime
    rw [Ideal.IsPrime.mul_mem_iff_mem_or_mem inferInstance, not_or]
    constructor
    · rw [hu₀, Ideal.IsPrime.multiset_prod_mem_iff_exists_mem inferInstance]
      rintro ⟨a, ha, haQ⟩
      obtain ⟨β, hβ, rfl⟩ := Multiset.mem_map.1 ha
      rw [Multiset.mem_filter] at hβ
      have : pencilLin f t β ∈ P.asIdeal := by
        have := congrArg PrimeSpectrum.asIdeal hQ
        rw [← this]; exact haQ
      exact hβ.2 (Finset.mem_filter.2 ⟨Multiset.mem_toFinset.2 hβ.1, this⟩)
    · rw [map_prod, Ideal.IsPrime.prod_mem_iff]
      rintro ⟨i, hi, hiQ⟩
      refine hτ2 i ?_ hiQ
      intro hr
      exact (Finset.mem_compl.1 hi) (Finset.mem_map.2 ⟨_, Finset.mem_univ _, hr.choose_spec⟩)

end AffineChart

variable {k : Type u} [Field k] {f g : k[X]} {t : ℕ} in
/-- A point of `ℙ^t_B` in the standard chart `D₊(x₀)` comes from a prime `P` of `B[h]`. -/
theorem exists_prime_chartAffine_eq (C : PencilCompactification k f g t) (x : C.Xbar)
    (hx0 : (C.e.hom.base x) ∈ Proj.basicOpen (projGrading k t) (MvPolynomial.X 0)) :
    ∃ P : PrimeSpectrum (FibreRing k t), (chartAffine k t).base P = C.e.hom.base x := by
  have hiso : IsIso (CommRingCat.ofHom (chartEquiv (BaseRing k) t).toRingHom) :=
    (ConcreteCategory.isIso_iff_bijective _).2 (chartEquiv (BaseRing k) t).bijective
  have := Proj.opensRange_awayι (projGrading k t) (MvPolynomial.X 0)
    (X_zero_mem_gr _ _) one_pos
  have hsurj : Function.Surjective
      (Spec.map (CommRingCat.ofHom (chartEquiv (BaseRing k) t).toRingHom)).base :=
    (Scheme.Hom.homeomorph (Spec.map (CommRingCat.ofHom (chartEquiv (BaseRing k) t).toRingHom))).surjective
  have e1 : Set.range (chartAffine k t).base = Set.range (Proj.awayι (projGrading k t) (MvPolynomial.X 0)
      (X_zero_mem_gr _ _) one_pos).base := by
    ext z
    constructor
    · rintro ⟨w, rfl⟩; exact ⟨_, rfl⟩
    · rintro ⟨w, rfl⟩
      obtain ⟨w', rfl⟩ := hsurj w
      exact ⟨w', rfl⟩
  have : C.e.hom.base x ∈ Set.range (chartAffine k t).base := by
    rw [e1, show Set.range (Proj.awayι (projGrading k t) (MvPolynomial.X 0)
        (X_zero_mem_gr _ _) one_pos).base = ↑(Proj.awayι (projGrading k t) (MvPolynomial.X 0)
        (X_zero_mem_gr _ _) one_pos).opensRange from rfl, this]
    exact hx0
  exact this

end ChowlaDraft.Pencil

namespace ChowlaDraft
namespace LocalModel
namespace PencilData

variable (k : Type u) [Field k] [IsAlgClosed k] (αs : Multiset k) (f : Polynomial k) (t : ℕ)

section Vandermonde

variable {k}

lemma coeff_sum_fin {K : Type*} [CommRing K] {t : ℕ} (a : Fin t → K) (j : Fin t) :
    (∑ i : Fin t, Polynomial.C (a i) * Polynomial.X ^ (i : ℕ)).coeff j = a j := by
  simp [Polynomial.finset_sum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, Fin.val_inj]

open scoped Classical in
/-- **Algebraic core of the card bound.**  Let `P` be a prime of `B[h]` over the point `c = (1, 0)` of `B`,
and suppose `ℓ_α ∈ P` for the `t + 1` (or more) distinct `α ∈ S`.  Then `P` is the kernel of the evaluation
at `(1, 0, h₀)` for some `h₀ : Fin t → k` with `f(α) + Σ h₀ j α^j = 0` for all `α ∈ S`. -/
theorem exists_eq_ker_eval_of_pencilLin_mem (P : PrimeSpectrum (Pencil.FibreRing k t))
    (hB : ∀ a : Pencil.BaseRing k, MvPolynomial.C a ∈ P.asIdeal ↔ badEv k a = 0)
    (S : Finset k) (hS : t ≤ S.card) (hSP : ∀ α ∈ S, Pencil.pencilLin f t α ∈ P.asIdeal) :
    ∃ h₀ : Fin t → k, P.asIdeal = RingHom.ker (MvPolynomial.eval₂Hom (badEv k) h₀) ∧
      ∀ α ∈ S, f.eval α + ∑ j : Fin t, h₀ j * α ^ (j : ℕ) = 0 := by
  haveI := P.isPrime
  set φ : Pencil.FibreRing k t →+* (Pencil.FibreRing k t ⧸ P.asIdeal) := Ideal.Quotient.mk P.asIdeal
  set κ : k →+* (Pencil.FibreRing k t ⧸ P.asIdeal) :=
    φ.comp (MvPolynomial.C.comp (algebraMap k (Pencil.BaseRing k))) with hκ
  have hκinj : Function.Injective κ := κ.injective
  have hφC : ∀ a : Pencil.BaseRing k, φ (MvPolynomial.C a) = κ (badEv k a) := by
    intro a
    have h1 : MvPolynomial.C (a - algebraMap k (Pencil.BaseRing k) (badEv k a)) ∈ P.asIdeal := by
      rw [hB]
      simp [badEv]
    rw [map_sub] at h1
    have := (Ideal.Quotient.eq).2 h1
    simpa [hκ] using this
  -- the polynomial `q̄ = Σ h̄_i X^i` over `K`
  set q : Polynomial (Pencil.FibreRing k t ⧸ P.asIdeal) :=
    ∑ i : Fin t, Polynomial.C (φ (MvPolynomial.X i)) * Polynomial.X ^ (i : ℕ) with hq
  have hqeval : ∀ α ∈ S, q.eval (κ α) = - κ (f.eval α) := by
    intro α hα
    have h0 : φ (Pencil.pencilLin f t α) = 0 := (Ideal.Quotient.eq_zero_iff_mem).2 (hSP α hα)
    simp only [Pencil.pencilLin] at h0
    rw [map_add, hφC] at h0
    have e1 : badEv k (MvPolynomial.X 0 * MvPolynomial.C (f.eval α) +
        MvPolynomial.X 1 * MvPolynomial.C (α ^ t)) = f.eval α := by simp [badEv]
    rw [e1] at h0
    simp only [map_sum, map_mul, hφC] at h0
    simp only [hq, Polynomial.eval_finset_sum, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X]
    have e2 : ∀ i : Fin t, badEv k (MvPolynomial.C (α ^ (i : ℕ))) = α ^ (i : ℕ) := fun i => by
      simp [badEv]
    have e3 : badEv k (MvPolynomial.C α) = α := by simp [badEv]
    simp only [e2, map_pow, e3] at h0
    rw [eq_neg_iff_add_eq_zero, add_comm]
    rw [← h0]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  obtain ⟨S₀, hS₀S, hS₀⟩ := Finset.exists_subset_card_eq hS
  obtain ⟨h₀, hh₀⟩ := Pencil.evalLM_surjective S₀ t hS₀.le (fun α => - f.eval (α : k))
  have hh₀' : ∀ α ∈ S₀, (h₀ : Polynomial k).eval α = - f.eval α := fun α hα => by
    have := congrFun hh₀ ⟨α, hα⟩
    simpa using this
  set r : Polynomial (Pencil.FibreRing k t ⧸ P.asIdeal) := q - (h₀ : Polynomial k).map κ with hr
  have hr0 : r = 0 := by
    refine Polynomial.eq_zero_of_degree_lt_of_eval_finset_eq_zero (S₀.image κ) ?_ ?_
    · rw [Finset.card_image_of_injective _ hκinj, hS₀]
      refine lt_of_le_of_lt (Polynomial.degree_sub_le _ _) (max_lt ?_ ?_)
      · exact Polynomial.degree_sum_fin_lt _
      · exact lt_of_le_of_lt Polynomial.degree_map_le (Polynomial.mem_degreeLT.1 h₀.2)
    · intro y hy
      obtain ⟨α, hα, rfl⟩ := Finset.mem_image.1 hy
      simp only [hr, Polynomial.eval_sub, Polynomial.eval_map_apply, hqeval α (hS₀S hα),
        Polynomial.eval₂_at_apply, hh₀' α hα, map_neg]
      ring
  have hcoeff : ∀ j : Fin t, φ (MvPolynomial.X j) = κ ((h₀ : Polynomial k).coeff j) := by
    intro j
    have := congrArg (fun p => Polynomial.coeff p j) hr0
    simp only [hr, Polynomial.coeff_sub, Polynomial.coeff_map, hq, coeff_sum_fin,
      Polynomial.coeff_zero] at this
    exact sub_eq_zero.1 this
  set h₁ : Fin t → k := fun j => (h₀ : Polynomial k).coeff j with hh₁
  have hφκ : φ = κ.comp (MvPolynomial.eval₂Hom (badEv k) h₁) := by
    refine MvPolynomial.ringHom_ext (fun a => ?_) (fun i => ?_)
    · simp [hφC]
    · simp [hcoeff, hh₁]
  have hker : P.asIdeal = RingHom.ker (MvPolynomial.eval₂Hom (badEv k) h₁) := by
    ext p
    rw [RingHom.mem_ker, ← Ideal.Quotient.eq_zero_iff_mem]
    change φ p = 0 ↔ _
    rw [hφκ, RingHom.comp_apply, map_eq_zero_iff _ hκinj]
  refine ⟨h₁, hker, fun α hα => ?_⟩
  have := hSP α hα
  rw [hker, RingHom.mem_ker] at this
  simpa [Pencil.pencilLin, badEv, mul_comm] using this

end Vandermonde

theorem evalHom_comp_chartEquiv (h₀ : Fin t → k) :
    (MvPolynomial.eval₂Hom (badEv k) h₀).comp (Pencil.chartEquiv (Pencil.BaseRing k) t).toRingHom =
      badAwayHom k t h₀ := by
  have hdehom : (MvPolynomial.eval₂Hom (badEv k) h₀).comp (Pencil.dehom (Pencil.BaseRing k) t) =
      badEval k t h₀ := by
    refine MvPolynomial.ringHom_ext (fun a => ?_) (fun i => ?_)
    · simp [Pencil.dehom, badEval, badEv]
    · refine Fin.cases ?_ (fun j => ?_) i <;>
        simp [Pencil.dehom, Pencil.dehomCoord, badEval]
  refine RingHom.ext fun z => ?_
  obtain ⟨n, a, ha, rfl⟩ := HomogeneousLocalization.Away.mk_surjective
    (Pencil.gr (Pencil.BaseRing k) t) (Pencil.X_zero_mem_gr (Pencil.BaseRing k) t) z
  have h1 := Pencil.chartEquiv_mk (Pencil.BaseRing k) t n a (by simpa using ha)
  have hden : (MvPolynomial.X 0 ^ n : MvPolynomial (Fin (t + 1)) (Pencil.BaseRing k)) ∈
      Pencil.projGrading k t (n • 1) := SetLike.pow_mem_graded n (badX0_mem k t)
  let Z : HomogeneousLocalization.NumDenSameDeg (Pencil.projGrading k t)
      (Submonoid.powers (badX0 k t)) := ⟨n • 1, ⟨a, ha⟩, ⟨MvPolynomial.X 0 ^ n, hden⟩, ⟨n, rfl⟩⟩
  have h2 := badAwayHom_mk k t h₀ Z
  simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe]
  rw [h1]
  exact (RingHom.congr_fun hdehom a).trans h2.symm

open scoped Classical in
/-- **At most `t` boundary forms vanish at a non-bad point of the special fibre** (affine chart).
Let `P` be a prime of `B[h]` over `c = (1, 0)` such that the point `x = P` of `ℙ^t_B` is not one of the bad
points `badXbar h₀`.  Then `#{α ∈ αs | ℓ_α ∈ P} ≤ t`.  Proof: otherwise take `t+1` such roots; the `t` first
give (Vandermonde) `h₀` with `h_i - h₀_i ∈ P`, the last one forces `f + h₀` to vanish at it, so `P` is
the maximal ideal of `(1, 0, h₀)`, `h₀ ∈ BadSet`, and `x = badXbar h₀` (`badK_apply`). -/
theorem card_filter_pencilLin_le_famC (hnd : αs.Nodup)
    (x : (pencilC k αs f t).Xbar) (hx : ∀ h₀ : BadSet αs f t, x ≠ badXbar k αs f t h₀)
    (hpi : (pencilC k αs f t).π x ∈ Set.range (specialPoint k ≫ baseToPencilBase k))
    (P : PrimeSpectrum (Pencil.FibreRing k t))
    (hP : (Pencil.chartAffine k t).base P = (pencilC k αs f t).e.hom.base x) :
    ((gOf k αs).roots.toFinset.filter (fun α => Pencil.pencilLin f t α ∈ P.asIdeal)).card ≤ t := by
  by_contra hcard
  rw [not_le] at hcard
  set S := (gOf k αs).roots.toFinset.filter (fun α => Pencil.pencilLin f t α ∈ P.asIdeal) with hS
  have hxP : x = (Pencil.chartAffine k t).base P := hP.symm
  -- `P` lies over `c = (1, 0)`
  have hB : ∀ a : Pencil.BaseRing k, MvPolynomial.C a ∈ P.asIdeal ↔ badEv k a = 0 := by
    intro a
    obtain ⟨p, hp⟩ := hpi
    have h1 : (pencilC k αs f t).π.base x =
        (Spec.map (CommRingCat.ofHom (algebraMap (Pencil.BaseRing k) (Pencil.FibreRing k t)))).base P := by
      have := congrArg (fun F : _ ⟶ Pencil.pencilBase k => F.base P) (Pencil.chartAffine_comp_π k t)
      simp only [Scheme.Hom.comp_apply] at this
      rw [← this, hxP]
      rfl
    have h2 := mem_baseToPencilBase_specialPoint_iff k p a
    have hp' : baseToPencilBase k (specialPoint k p) = (pencilC k αs f t).π.base x := hp
    have h3 : a ∈ ((pencilC k αs f t).π.base x).asIdeal ↔ MvPolynomial.C a ∈ P.asIdeal := by
      rw [h1]; rfl
    rw [← h3, ← hp']
    exact h2
  obtain ⟨h₀, hker, hroots⟩ := exists_eq_ker_eval_of_pencilLin_mem (f := f) (t := t) P hB S hcard.le
    (fun α hα => (Finset.mem_filter.1 hα).2)
  have hbad : t < Multiset.card (badRoots αs f h₀) := by
    have hsub : S.val ≤ badRoots αs f h₀ := by
      rw [badRoots, Multiset.le_iff_subset S.nodup]
      intro α hα
      rw [Multiset.mem_filter]
      refine ⟨?_, hroots α hα⟩
      have := (Finset.mem_filter.1 hα).1
      rw [Multiset.mem_toFinset] at this
      have hh : gOf k αs = rootPoly αs := rfl
      rwa [hh, rootPoly_roots] at this
    exact lt_of_lt_of_le hcard (by simpa using Multiset.card_le_card hsub)
  refine hx ⟨h₀, hbad⟩ ?_
  rw [hxP]
  have hPeq : P = (Spec.map (CommRingCat.ofHom (MvPolynomial.eval₂Hom (badEv k) h₀))).base
      (default : Spec (CommRingCat.of k)) := by
    refine PrimeSpectrum.ext ?_
    rw [hker]
    ext p
    show _ ↔ p ∈ Ideal.comap _ (default : Spec (CommRingCat.of k)).asIdeal
    haveI := (default : Spec (CommRingCat.of k)).isPrime
    rw [Ideal.eq_bot_of_prime (default : Spec (CommRingCat.of k)).asIdeal, Ideal.mem_comap,
      Ideal.mem_bot, RingHom.mem_ker]
    rfl
  have hmor : Spec.map (CommRingCat.ofHom (MvPolynomial.eval₂Hom (badEv k) h₀)) ≫ Pencil.chartAffine k t =
      badK k t h₀ := by
    unfold Pencil.chartAffine badK
    rw [← Category.assoc, ← Spec.map_comp]
    congr 2
    exact CommRingCat.hom_ext (evalHom_comp_chartEquiv k t h₀)
  rw [hPeq, ← Scheme.Hom.comp_apply, hmor, badK_apply]
  rfl

/-- **Charts at infinity over the special fibre** (case `x₀(x) = 0`): same as
`Pencil.exists_pencilChartPre_infty` but for a non-bad point of the special fibre `c = (1,0)` instead of a
point over a good open.  There `x₀ = 0` and `h ≠ 0`; the forms `y₀`, `ℓ^h_α` (`α ∈ I`) are independent as
soon as `#I + 1 ≤ t`, which holds at non-bad points. -/
theorem exists_pencilChartPre_famC_infty (hk : ringChar k ≠ 2) (hnd : αs.Nodup)
    (x : (pencilC k αs f t).Xbar) (hx : ∀ h₀ : BadSet αs f t, x ≠ badXbar k αs f t h₀)
    (hpi : (pencilC k αs f t).π x ∈ Set.range (specialPoint k ≫ baseToPencilBase k))
    (hx0 : ¬ ((pencilC k αs f t).e.hom.base x ∈
      Proj.basicOpen (Pencil.projGrading k t) (MvPolynomial.X 0))) :
    Nonempty (Pencil.PencilChartPre (pencilC k αs f t) ⊤
      (⟨x, trivial⟩ : ↥((pencilC k αs f t).π ⁻¹ᵁ ⊤))) := by
  classical
  have h2 : (2 : k) ≠ 0 := by
    intro h
    exact hk (CharP.ringChar_of_prime_eq_zero Nat.prime_two (by exact_mod_cast h))
  obtain ⟨j, hj⟩ := Pencil.exists_X_notMem_asHomogeneousIdeal k t ((pencilC k αs f t).e.hom.base x)
  have hj0 : j ≠ 0 := by
    rintro rfl
    exact hx0 ((Proj.mem_basicOpen _ _ _).2 hj)
  have hmem : (pencilC k αs f t).e.hom.base x ∈ ((Pencil.chartAffineAt k t j).opensRange : Set _) := by
    rw [Pencil.chartAffineAt_opensRange]; exact (Proj.mem_basicOpen _ _ _).2 hj
  obtain ⟨P, hP⟩ := hmem
  have hy0 : Pencil.chartY0 j hj0 (Pencil.BaseRing k) ∈ P.asIdeal := by
    by_contra hy
    apply hx0
    have hpre := Pencil.chartAffineAt_preimage_basicOpen k t j one_pos
      (Pencil.X_zero_mem_gr (Pencil.BaseRing k) t)
    have : P ∈ (Pencil.chartAffineAt k t j ⁻¹ᵁ Proj.basicOpen (Pencil.projGrading k t)
        (MvPolynomial.X 0) : Set _) := by
      rw [hpre]
      show Pencil.dehomAt (Pencil.BaseRing k) t j (MvPolynomial.X 0) ∉ P.asIdeal
      rw [Pencil.dehomAt_X_zero]; exact hy
    rw [← hP]
    exact this
  obtain ⟨D⟩ := Pencil.exists_inftyChartAlgData (f := f) (rootPoly_monic αs) ⊤ j hj0 P hy0 trivial
  exact D.nonempty_pencilChartPre (pencilC k αs f t) ⟨x, trivial⟩ h2 hP

open scoped Classical in
/-- **Charts in the affine part over the special fibre**: the case `x₀(x) ≠ 0` of
`exists_pencilChartPre_famC_of_not_mem_good`. -/
theorem exists_pencilChartPre_famC_affine (hk : ringChar k ≠ 2) (hnd : αs.Nodup)
    (x : (pencilC k αs f t).Xbar) (hx : ∀ h₀ : BadSet αs f t, x ≠ badXbar k αs f t h₀)
    (hpi : (pencilC k αs f t).π x ∈ Set.range (specialPoint k ≫ baseToPencilBase k))
    (hx0 : (pencilC k αs f t).e.hom.base x ∈
      Proj.basicOpen (Pencil.projGrading k t) (MvPolynomial.X 0)) :
    Nonempty (Pencil.PencilChartPre (pencilC k αs f t) ⊤
      (⟨x, trivial⟩ : ↥((pencilC k αs f t).π ⁻¹ᵁ ⊤))) := by
  obtain ⟨P, hP⟩ := Pencil.exists_prime_chartAffine_eq (pencilC k αs f t) x hx0
  have hcard := card_filter_pencilLin_le_famC k αs f t hnd x hx hpi P hP
  obtain ⟨D⟩ := Pencil.exists_affineChartAlgData_of_card_le (f := f) (rootPoly_monic αs) ⊤ P
    (by simpa [gOf, rootPoly_roots] using hcard) 1
    (by
      intro h
      have : (1 : Pencil.FibreRing k t) ∈ P.asIdeal := by simpa using h
      exact P.isPrime.ne_top ((Ideal.eq_top_iff_one _).2 this))
    (fun _ _ => trivial)
  exact D.nonempty_pencilChartPre (pencilC k αs f t) ⟨x, trivial⟩ (Ring.two_ne_zero hk) hP

end PencilData
end LocalModel
end ChowlaDraft
