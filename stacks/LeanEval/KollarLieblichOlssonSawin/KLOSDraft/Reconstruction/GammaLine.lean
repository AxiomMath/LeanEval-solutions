module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.ProjectiveGeometry.SemilinearZariski

set_option maxSynthPendingDepth 3

/-!
# Lines through a Zariski-open set, and `σ_m = σ_1` (KLOS 4.2.6)

A nonempty Zariski-open set meets every affine line in a cofinite set (Z1(c)); this is all that is
used to compare the semilinear maps `γ_m` and `γ_1` on a line.
-/

@[expose] public noncomputable section

namespace KLOS

open Module

section Line

variable {k V : Type*} [Field k] [Infinite k] [AddCommGroup V] [Module k V] [FiniteDimensional k V]

/-- Z1(c): along an affine line, a Zariski-open set is empty or cofinite. -/
theorem IsZariskiOpen.finite_line {U : Set V} (hU : IsZariskiOpen (k := k) U) {a b : V} {t0 : k}
    (h : a + t0 • b ∈ U) : {t : k | a + t • b ∉ U}.Finite := by
  classical
  let bs := Module.finBasis k V
  obtain ⟨T, hT⟩ := IsZariskiClosed.exists_basis hU bs
  have e : a + t0 • b ∉ Uᶜ := fun h' => h' h
  rw [hT] at e
  simp only [Set.mem_setOf_eq, not_forall] at e
  obtain ⟨p, hpT, hp⟩ := e
  let f : Fin (finrank k V) → Polynomial k := fun i =>
    Polynomial.C (bs.repr a i) + Polynomial.C (bs.repr b i) * Polynomial.X
  let q : Polynomial k := MvPolynomial.aeval f p
  have hq : ∀ t : k, q.eval t = MvPolynomial.eval (fun i => bs.repr (a + t • b) i) p := by
    intro t
    have : (Polynomial.evalRingHom t).comp (MvPolynomial.aeval f).toRingHom =
        MvPolynomial.eval (fun i => bs.repr (a + t • b) i) := by
      refine MvPolynomial.ringHom_ext (fun r => ?_) (fun i => ?_)
      · simp
      · simp only [f, RingHom.coe_comp, Function.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.aeval_X, MvPolynomial.eval_X, Polynomial.coe_evalRingHom, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_mul, Polynomial.eval_X, map_add, map_smul, Module.Basis.repr_self, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul]; ring
    exact congrArg (fun g => g p) this
  have hq0 : q ≠ 0 := by
    intro h0
    apply hp
    rw [← hq, h0]; simp
  refine (Polynomial.finite_setOf_isRoot hq0).subset ?_
  intro t ht
  have : a + t • b ∈ Uᶜ := ht
  rw [hT] at this
  exact (hq t).trans (this p hpT)

/-- A subset meets every affine line in a cofinite set or not at all. -/
def LineGen {k V : Type*} [Field k] [AddCommGroup V] [Module k V] (U : Set V) : Prop :=
  ∀ (a b : V) (t0 : k), a + t0 • b ∈ U → {t : k | a + t • b ∉ U}.Finite

theorem IsZariskiOpen.lineGen {U : Set V} (hU : IsZariskiOpen (k := k) U) : LineGen (k := k) U :=
  fun _ _ _ h => hU.finite_line h

end Line

section SigmaEq

variable {k k' N M : Type*} [Field k] [Infinite k] [Field k'] [AddCommGroup N] [Module k N]
  [FiniteDimensional k N] [AddCommGroup M] [Module k' M]

/-- Independence of the images of two independent vectors under an injective semilinear map. -/
theorem semilinear_indep (τ : k ≃+* k') (B : N → M) (hBadd : ∀ x y, B (x + y) = B x + B y)
    (hBs : ∀ (a : k) x, B (a • x) = τ a • B x) (hBinj : Function.Injective B) {u x : N}
    (hu : u ≠ 0) (hx : x ∉ Submodule.span k {u}) {α β : k'} (h : α • B u + β • B x = 0) :
    α = 0 ∧ β = 0 := by
  have B0 : B 0 = 0 := by simpa using hBs 0 0
  obtain ⟨α', rfl⟩ := τ.surjective α
  obtain ⟨β', rfl⟩ := τ.surjective β
  rw [← hBs, ← hBs, ← hBadd] at h
  have h' := hBinj (h.trans B0.symm)
  have hβ : β' = 0 := by
    by_contra hβ
    apply hx
    have : x = (-(α' / β')) • u := by
      have h2 : β' • x = -(α' • u) := eq_neg_of_add_eq_zero_right h'
      calc x = β'⁻¹ • (β' • x) := by rw [smul_smul, inv_mul_cancel₀ hβ, one_smul]
        _ = _ := by rw [h2, smul_neg, smul_smul, ← neg_smul, div_eq_inv_mul]
    rw [this]; exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self u)
  subst hβ
  rw [zero_smul, add_zero] at h'
  have hα : α' = 0 := by
    by_contra hα; exact hu ((smul_eq_zero.1 h').resolve_left hα)
  simp [hα]

/-- KLOS 4.2.6 (core): two semilinear injections that are pointwise proportional on a nonempty
Zariski-open subset of a space of dimension `≥ 2` are semilinear for the same field isomorphism. -/
theorem sigma_eq_of_proportional (σ τ : k ≃+* k') (A B : N → M)
    (hAadd : ∀ x y, A (x + y) = A x + A y) (hAs : ∀ (a : k) x, A (a • x) = σ a • A x)
    (hBadd : ∀ x y, B (x + y) = B x + B y) (hBs : ∀ (a : k) x, B (a • x) = τ a • B x)
    (hA : ∀ x, x ≠ 0 → A x ≠ 0) (hBinj : Function.Injective B)
    {U : Set N} (hU : LineGen (k := k) U) {u0 : N} (hu0U : u0 ∈ U) (hu0 : u0 ≠ 0)
    (h2 : 2 ≤ Module.finrank k N) (hprop : ∀ s ∈ U, ∃ c : k', A s = c • B s) :
    ∀ a, σ a = τ a := by
  classical
  -- a vector independent of `u0`
  obtain ⟨y, hy⟩ : ∃ y, y ∉ Submodule.span k {u0} := by
    by_contra hc
    push Not at hc
    have : Submodule.span k {u0} = ⊤ := Submodule.eq_top_iff'.2 hc
    have h1 := finrank_span_singleton (K := k) hu0
    rw [this, finrank_top] at h1
    omega
  have hfin1 := hU u0 y 0 (by simpa using hu0U)
  obtain ⟨t, ht⟩ : ∃ t : k, t ∉ ({t | u0 + t • y ∉ U} ∪ {0} : Set k) :=
    ((hfin1.union (Set.finite_singleton 0)).infinite_compl).nonempty
  simp only [Set.mem_union, Set.mem_setOf_eq, not_or, not_not, Set.mem_singleton_iff] at ht
  obtain ⟨htU, ht0⟩ := ht
  set x := u0 + t • y with hxdef
  have hx : x ∉ Submodule.span k {u0} := by
    intro hx
    apply hy
    have : t • y = x - u0 := by rw [hxdef]; abel
    have hm : t • y ∈ Submodule.span k {u0} :=
      this ▸ Submodule.sub_mem _ hx (Submodule.mem_span_singleton_self u0)
    have := Submodule.smul_mem _ t⁻¹ hm
    rwa [smul_smul, inv_mul_cancel₀ ht0, one_smul] at this
  have hx0 : x ≠ 0 := fun h => hx (h ▸ Submodule.zero_mem _)
  obtain ⟨c0, hc0⟩ := hprop u0 hu0U
  obtain ⟨c1, hc1⟩ := hprop x htU
  have hfin2 := hU u0 x 0 (by simpa using hu0U)
  have key : ∀ t' : k, u0 + t' • x ∈ U → σ t' * c1 = c0 * τ t' := by
    intro t' ht'
    obtain ⟨c, hc⟩ := hprop _ ht'
    rw [hAadd, hAs, hBadd, hBs, hc0, hc1, smul_smul, smul_add, smul_smul] at hc
    have h3 : (c0 - c) • B u0 + (σ t' * c1 - c * τ t') • B x = 0 := by
      calc _ = (c0 • B u0 + (σ t' * c1) • B x) - (c • B u0 + (c * τ t') • B x) := by
            simp only [sub_smul]; abel
        _ = 0 := sub_eq_zero.2 hc
    obtain ⟨e1, e2⟩ := semilinear_indep τ B hBadd hBs hBinj hu0 hx h3
    have : c = c0 := (sub_eq_zero.1 e1).symm
    subst this
    exact sub_eq_zero.1 e2
  have hc1ne : c1 ≠ 0 := by
    intro h; apply hA x hx0; rw [hc1, h, zero_smul]
  have hc0ne : c0 ≠ 0 := by
    intro h; apply hA u0 hu0; rw [hc0, h, zero_smul]
  have hr : ∀ t' : k, u0 + t' • x ∈ U → σ t' = (c0 / c1) * τ t' := by
    intro t' ht'
    have := key t' ht'
    field_simp
    linear_combination this
  obtain ⟨t1, ht1⟩ : ∃ t1 : k, t1 ∉ ({t | u0 + t • x ∉ U} ∪ {0} : Set k) :=
    ((hfin2.union (Set.finite_singleton 0)).infinite_compl).nonempty
  simp only [Set.mem_union, Set.mem_setOf_eq, not_or, not_not, Set.mem_singleton_iff] at ht1
  have hpre : {s : k | t1 * s ∈ {t | u0 + t • x ∉ U}}.Finite :=
    hfin2.preimage (fun a _ b _ h => mul_left_cancel₀ ht1.2 h)
  obtain ⟨t2, ht2⟩ : ∃ t2 : k, t2 ∉ (({t | u0 + t • x ∉ U} ∪ {0}) ∪
      {s : k | t1 * s ∈ {t | u0 + t • x ∉ U}} : Set k) :=
    (((hfin2.union (Set.finite_singleton 0)).union hpre).infinite_compl).nonempty
  simp only [Set.mem_union, Set.mem_setOf_eq, not_or, not_not, Set.mem_singleton_iff] at ht2
  have hrone : c0 / c1 = 1 := by
    have e1 := hr t1 ht1.1
    have e2 := hr t2 ht2.1.1
    have e3 := hr (t1 * t2) ht2.2
    rw [map_mul, e1, e2, map_mul] at e3
    have hτ1 : τ t1 ≠ 0 := by simpa using ht1.2
    have hτ2 : τ t2 ≠ 0 := by simpa using ht2.1.2
    have hrne : c0 / c1 ≠ 0 := div_ne_zero hc0ne hc1ne
    have : (c0 / c1) * (τ t1 * τ t2) * ((c0 / c1) - 1) = 0 := by linear_combination e3
    rcases mul_eq_zero.1 this with h | h
    · exact absurd h (mul_ne_zero hrne (mul_ne_zero hτ1 hτ2))
    · exact sub_eq_zero.1 h
  have hfun : (σ : k →+* k') = (τ : k →+* k') := by
    refine ringHom_eq_of_finite_ne _ _ (hfin2.subset ?_)
    intro a ha
    by_contra h
    apply ha
    have := hr a (by simpa using h)
    simpa [hrone] using this
  intro a
  exact DFunLike.congr_fun hfun a

end SigmaEq

end KLOS

end
