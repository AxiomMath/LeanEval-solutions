module

public import Mathlib
public import LeanEval.Chowla.ChowlaDraft.NormResultant
public import LeanEval.Chowla.ChowlaDraft.ShortInterval.NormPolynomial
public import LeanEval.Chowla.ChowlaDraft.ShortInterval.BadPointCount

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 100000

/-!
# Evaluation at the roots: the torus coordinates

For `g : K[X]` monic, squarefree and split, the norm of the class of `f` in `K[X] ⧸ (g)` is
`∏ α ∈ g.roots.toFinset, f.eval α` (via `AdjoinRoot.norm_mk_eq_resultant` and
`Polynomial.resultant_eq_prod_eval`), `intervalNormPoly g a t` is a product of `m` affine-linear
forms, and evaluation at at most `t` distinct points gives independent linear forms on
`degreeLT K t` (Vandermonde / Lagrange interpolation).
-/

@[expose] public section

namespace ChowlaAndTwinPrimeOverFqT

open Polynomial

variable {K : Type*} [Field K] [DecidableEq K]

/-- The norm of `f` modulo a monic squarefree split `g` is the product of the values of `f` at the
roots of `g`. -/
theorem norm_mk_eq_prod_eval_roots {g : K[X]} (hg : g.Monic) (hsq : Squarefree g)
    (hs : g.Splits) (f : K[X]) :
    Algebra.norm K (Ideal.Quotient.mk (Ideal.span {g}) f) =
      ∏ α ∈ g.roots.toFinset, f.eval α := by
  have h1 : Algebra.norm K (AdjoinRoot.mk g f) = _ := AdjoinRoot.norm_mk_eq_resultant hg f
  have h2 := resultant_eq_prod_eval g f f.natDegree le_rfl hs
  have hnd := nodup_roots_of_squarefree_of_splits hsq hs
  rw [hg.leadingCoeff, one_pow, one_mul] at h2
  change Algebra.norm K (AdjoinRoot.mk g f) = _
  rw [h1, h2, Finset.prod_eq_multiset_prod, Multiset.toFinset_val, Multiset.dedup_eq_self.2 hnd]

/-- Over an infinite field over which `g` splits, `intervalNormPoly g a t` is a product of `m`
affine-linear forms, one for each root of `g`. -/
theorem intervalNormPoly_eq_prod [Infinite K] {g : K[X]} (hg : g.Monic)
    (hsq : Squarefree g) (hs : g.Splits) (a : K[X]) (t : ℕ) :
    intervalNormPoly g a t = ∏ α ∈ g.roots.toFinset,
      (MvPolynomial.C (a.eval α) + ∑ i : Fin t, MvPolynomial.C (α ^ (i : ℕ)) * MvPolynomial.X i) := by
  refine MvPolynomial.funext fun v => ?_
  rw [eval_intervalNormPoly hg, norm_mk_eq_prod_eval_roots hg hsq hs, map_prod]
  refine Finset.prod_congr rfl fun α _ => ?_
  simp [eval_finset_sum]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

/-- Evaluation at the points of `S` as a linear map on polynomials of degree `< t`. -/
noncomputable def evalOn (S : Finset K) (t : ℕ) : degreeLT K t →ₗ[K] (S → K) :=
  LinearMap.pi fun α => (Polynomial.leval (α : K)).comp (degreeLT K t).subtype

@[simp] theorem evalOn_apply (S : Finset K) (t : ℕ) (h : degreeLT K t) (α : S) :
    evalOn S t h α = (h : K[X]).eval (α : K) := rfl

/-- If `t ≤ #S`, evaluation at the points of `S` is injective on `degreeLT K t`. -/
theorem evalOn_injective {S : Finset K} {t : ℕ} (ht : t ≤ S.card) :
    Function.Injective (evalOn S t) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro h hh
  have h0 : (h : K[X]) = 0 := by
    refine eq_zero_of_degree_lt_of_eval_finset_eq_zero (s := S) ?_ fun x hx => ?_
    · exact (mem_degreeLT.1 h.2).trans_le (by exact_mod_cast ht)
    · exact congrFun hh ⟨x, hx⟩
  exact Subtype.ext h0

/-- If `#S ≤ t`, evaluation at the points of `S` is surjective on `degreeLT K t`. -/
theorem evalOn_surjective {S : Finset K} {t : ℕ} (ht : S.card ≤ t) :
    Function.Surjective (evalOn S t) := by
  intro w
  let p : K[X] := Lagrange.interpolate S id fun x => if hx : x ∈ S then w ⟨x, hx⟩ else 0
  have hp : p ∈ degreeLT K t := by
    rw [mem_degreeLT]
    exact (Lagrange.degree_interpolate_lt _ (Set.injOn_id _)).trans_le (by exact_mod_cast ht)
  refine ⟨⟨p, hp⟩, funext fun α => ?_⟩
  have := Lagrange.eval_interpolate_at_node
    (r := fun x => if hx : x ∈ S then w ⟨x, hx⟩ else 0) (Set.injOn_id _) α.2
  simpa [p, α.2] using this

/-- Core of the injectivity statement: for `t ≤ m`, a polynomial of degree `< t` is determined by its
values at the `m` roots of `g`. -/
theorem evalRoots_injective {g : K[X]} (hsq : Squarefree g) (hs : g.Splits) {t : ℕ}
    (ht : t ≤ g.natDegree) : Function.Injective (evalOn g.roots.toFinset t) := by
  refine evalOn_injective ?_
  rw [Multiset.toFinset_card_of_nodup (nodup_roots_of_squarefree_of_splits hsq hs)]
  exact ht.trans_eq (splits_iff_card_roots.1 hs).symm

/-- The evaluation functionals at the points of `S` on `degreeLT K t` are linearly independent
iff `#S ≤ t`. -/
theorem linearIndependent_evalOn_iff (S : Finset K) (t : ℕ) :
    LinearIndependent K (fun α : S => (Polynomial.leval (α : K)).comp (degreeLT K t).subtype) ↔
      S.card ≤ t := by
  constructor
  · intro h
    have := h.fintype_card_le_finrank
    rw [Fintype.card_coe, Subspace.dual_finrank_eq] at this
    have hf : Module.finrank K (degreeLT K t) = t := by
      rw [(degreeLTEquiv K t).finrank_eq]; simp
    exact hf ▸ this
  · intro ht
    rw [Fintype.linearIndependent_iff]
    intro c hc α
    obtain ⟨h, hh⟩ := evalOn_surjective ht (Pi.single α 1)
    have := congrArg (fun φ => φ h) hc
    simp only [LinearMap.sum_apply, Finset.sum_apply, LinearMap.smul_apply, LinearMap.comp_apply,
      Submodule.subtype_apply, Polynomial.leval, LinearMap.coe_mk, AddHom.coe_mk,
      smul_eq_mul, LinearMap.zero_apply] at this
    have h2 : ∀ β : S, (h : K[X]).eval (β : K) = (Pi.single α (1 : K) : S → K) β := fun β =>
      congrFun hh β
    simp only [h2] at this
    rw [Finset.sum_eq_single α (fun b _ hb => by rw [Pi.single_eq_of_ne hb, mul_zero])
      (fun h => absurd (Finset.mem_univ _) h)] at this
    simpa using this

end ChowlaAndTwinPrimeOverFqT
