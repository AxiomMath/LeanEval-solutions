module

public import Mathlib.RingTheory.AlgebraicIndependent.Transcendental
public import Mathlib.RingTheory.Henselian
public import Mathlib.RingTheory.RegularLocalRing.Defs
public import Mathlib.RingTheory.SimpleRing.Principal

set_option maxSynthPendingDepth 3

/-!
# Perturbing one element of an algebraically independent pair (helper for R1)

If `u, v` are algebraically independent over `k` and `w` is arbitrary, then `u + a w` and `v` are
algebraically independent for all but at most one `a ∈ k`.
-/

@[expose] public section

namespace KLOS.Bertini.Red

theorem pair_indep_iff {k F : Type*} [Field k] [Field F] [Algebra k F] {v : F}
    (hv : Transcendental k v) (x : F) :
    AlgebraicIndependent k ![x, v] ↔ Transcendental (Algebra.adjoin k {v}) x := by
  have hx : AlgebraicIndependent k (fun _ : Unit => v) :=
    algebraicIndependent_unique_type_iff.2 hv
  have hr : Set.range (fun _ : Unit => v) = {v} := Set.range_const
  have h1 := hx.option_iff_transcendental x
  rw [hr] at h1
  let e : Fin 2 ≃ Option Unit :=
    { toFun := fun i => if i = 0 then none else some ()
      invFun := fun o => o.elim 0 (fun _ => 1)
      left_inv := by intro i; fin_cases i <;> simp
      right_inv := by intro o; cases o <;> simp }
  have h2 : (![x, v] : Fin 2 → F) = (fun o : Option Unit => o.elim x (fun _ => v)) ∘ e := by
    funext i; fin_cases i <;> simp [e]
  rw [h2, algebraicIndependent_equiv e]
  exact h1

theorem pair_perturb_aux {k F : Type*} [Field k] [Field F] [Algebra k F]
    {u v w : F} (h : AlgebraicIndependent k ![u, v]) {a b : k} (hab : a ≠ b)
    (ha : ¬ AlgebraicIndependent k ![u + algebraMap k F a * w, v])
    (hb : ¬ AlgebraicIndependent k ![u + algebraMap k F b * w, v]) : False := by
  have hv : Transcendental k v := by
    have := h.comp (fun _ : Unit => (1 : Fin 2)) (fun _ _ _ => rfl)
    have h' : AlgebraicIndependent k (fun _ : Unit => v) := by
      simpa [Function.comp_def] using this
    exact algebraicIndependent_unique_type_iff.1 h'
  rw [pair_indep_iff hv] at h ha hb
  simp only [Transcendental, not_not] at h ha hb
  apply h
  set S := Algebra.adjoin k {v}
  have hs : IsAlgebraic S (algebraMap k F (a - b) • w) := by
    have := ha.sub hb
    have e : algebraMap k F (a - b) • w
        = (u + algebraMap k F a * w) - (u + algebraMap k F b * w) := by
      rw [smul_eq_mul, map_sub]; ring
    rw [e]; exact this
  have hc : ∀ c : k, IsAlgebraic S (algebraMap k F c) := fun c =>
    isAlgebraic_algebraMap (R := S) (A := F) (⟨algebraMap k F c, Subalgebra.algebraMap_mem _ _⟩ : S)
  have hw : IsAlgebraic S w := by
    have hne : a - b ≠ 0 := sub_ne_zero.2 hab
    have e : w = algebraMap k F (a - b)⁻¹ * (algebraMap k F (a - b) • w) := by
      rw [smul_eq_mul, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hne, map_one, one_mul]
    rw [e]; exact (hc _).mul hs
  have := ha.sub (hc a |>.mul hw)
  have e : (u + algebraMap k F a * w) - algebraMap k F a * w = u := by ring
  rw [e] at this
  exact this

/-- Two distinct bad parameters cannot exist: if `(u + a w, v)` and `(u + b w, v)` were both
algebraically dependent, then `u + a w` and `u + b w` are algebraic over `k(v)`, hence so are
`w` and `u`, contradicting the independence of `(u, v)`. -/
theorem algebraicIndependent_pair_perturb {k F : Type*} [Field k] [Field F] [Algebra k F]
    {u v w : F} (h : AlgebraicIndependent k ![u, v]) {a b : k} (hab : a ≠ b)
    (ha : ¬ AlgebraicIndependent k ![u + algebraMap k F a * w, v])
    (hb : ¬ AlgebraicIndependent k ![u + algebraMap k F b * w, v]) : False :=
  pair_perturb_aux h hab ha hb

/-- The same for the second entry. -/
theorem algebraicIndependent_pair_perturb' {k F : Type*} [Field k] [Field F] [Algebra k F]
    {u v w : F} (h : AlgebraicIndependent k ![u, v]) {a b : k} (hab : a ≠ b)
    (ha : ¬ AlgebraicIndependent k ![u, v + algebraMap k F a * w])
    (hb : ¬ AlgebraicIndependent k ![u, v + algebraMap k F b * w]) : False := by
  have sw : ∀ x y : F, AlgebraicIndependent k ![x, y] ↔ AlgebraicIndependent k ![y, x] := by
    intro x y
    have h2 : (![y, x] : Fin 2 → F) = ![x, y] ∘ Equiv.swap 0 1 := by
      funext i; fin_cases i <;> simp
    rw [h2, algebraicIndependent_equiv]
  rw [sw] at h ha hb
  exact pair_perturb_aux h hab ha hb

end KLOS.Bertini.Red
