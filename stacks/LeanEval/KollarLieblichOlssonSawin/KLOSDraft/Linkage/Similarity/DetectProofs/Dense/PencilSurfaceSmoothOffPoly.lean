module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.Defs

set_option maxSynthPendingDepth 3

/-!
# From `IsGeneral` on a plane spanned by `v, w` to cofinitely many members `v + u w`

If a nonzero polynomial `F` on a finite-dimensional space `V` does not vanish identically on the
plane spanned by `v` and `w`, then for all but finitely many `u`, some nonzero multiple of `v + u w`
is not a zero of `F`.  (Used for the pencil `σ + uτ`: the property in question is invariant under
scaling the section, but the polynomial `F` is not homogeneous.)
-/

@[expose] public noncomputable section

open MvPolynomial

universe u

namespace KLOS.Lsim.Dense

variable {K : Type u} [Field K]

theorem polyEval_aux (Q : MvPolynomial (Fin 2) K) (a u : K) :
    Polynomial.eval u (aeval (![Polynomial.C a, Polynomial.C a * Polynomial.X] : Fin 2 → Polynomial K) Q)
    = MvPolynomial.eval ![a, a * u] Q := by
  have := congrArg (fun (φ : MvPolynomial (Fin 2) K →ₐ[K] K) => φ Q) (MvPolynomial.comp_aeval (R := K) (S₁ := Polynomial K) (B := K)
    (![Polynomial.C a, Polynomial.C a * Polynomial.X] : Fin 2 → Polynomial K) (Polynomial.aeval u))
  simp only [AlgHom.comp_apply] at this
  rw [Polynomial.coe_aeval_eq_eval] at this
  refine this.trans ?_
  show MvPolynomial.eval _ Q = _
  congr 2
  funext i
  fin_cases i <;> simp

theorem polyEval1_aux (Q : MvPolynomial (Fin 2) K) (b' a : K) :
    Polynomial.eval a (aeval (![Polynomial.X, Polynomial.C b'] : Fin 2 → Polynomial K) Q)
    = MvPolynomial.eval ![a, b'] Q := by
  have := congrArg (fun (φ : MvPolynomial (Fin 2) K →ₐ[K] K) => φ Q) (MvPolynomial.comp_aeval (R := K) (S₁ := Polynomial K) (B := K)
    (![Polynomial.X, Polynomial.C b'] : Fin 2 → Polynomial K) (Polynomial.aeval a))
  simp only [AlgHom.comp_apply] at this
  rw [Polynomial.coe_aeval_eq_eval] at this
  refine this.trans ?_
  show MvPolynomial.eval _ Q = _
  congr 2
  funext i
  fin_cases i <;> simp

theorem exists_cofinite_scaled [Infinite K] {V : Type*} [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] (v w : V) (hspan : Submodule.span K {v, w} = ⊤)
    (F : MvPolynomial (Fin (Module.finrank K V)) K) (hF : F ≠ 0) :
    ∃ R : Set K, R.Finite ∧ ∀ u ∉ R, ∃ a : K, a ≠ 0 ∧
      MvPolynomial.eval (KLOS.Bertini.coords (a • (v + u • w))) F ≠ 0 := by
  classical
  obtain ⟨x, hx⟩ : ∃ x : Fin (Module.finrank K V) → K, MvPolynomial.eval x F ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact hF (MvPolynomial.funext fun c => by simpa using hcon c)
  have hmem : (Module.finBasis K V).equivFun.symm x ∈ Submodule.span K {v, w} := by
    rw [hspan]; trivial
  obtain ⟨a₀, b₀, hab⟩ := Submodule.mem_span_pair.1 hmem
  let c : Fin (Module.finrank K V) → K := fun i => (Module.finBasis K V).repr v i
  let e : Fin (Module.finrank K V) → K := fun i => (Module.finBasis K V).repr w i
  let g : Fin (Module.finrank K V) → MvPolynomial (Fin 2) K := fun i => C (c i) * X 0 + C (e i) * X 1
  let Q : MvPolynomial (Fin 2) K := aeval g F
  have hQ : ∀ a b' : K, MvPolynomial.eval ![a, b'] Q
      = MvPolynomial.eval (fun i => a * c i + b' * e i) F := by
    intro a b'
    have := eval₂Hom_bind₁ (RingHom.id K) ![a, b'] g F
    simpa [Q, aeval_eq_bind₁, mul_comm, g] using this
  have hx' : MvPolynomial.eval ![a₀, b₀] Q ≠ 0 := by
    have hxe : (fun i => a₀ * c i + b₀ * e i) = x := by
      funext i
      have h1 := congrArg (Module.finBasis K V).equivFun hab
      rw [LinearEquiv.apply_symm_apply] at h1
      have h2 := congrFun h1 i
      simpa [c, e, Module.Basis.equivFun_apply] using h2
    rw [hQ, hxe]
    exact hx
  let q : Polynomial K := aeval (![Polynomial.X, Polynomial.C b₀] : Fin 2 → Polynomial K) Q
  have hq : q ≠ 0 := by
    intro h
    have h1 := polyEval1_aux Q b₀ a₀
    have h2 : Polynomial.eval a₀ q = 0 := by rw [h]; simp
    exact hx' (h1.symm.trans h2 |>.symm ▸ rfl)
  obtain ⟨a₁, ha₁⟩ := Infinite.exists_notMem_finset (q.roots.toFinset ∪ {0})
  have ha₁q : Polynomial.eval a₁ q ≠ 0 := fun h =>
    ha₁ (Finset.mem_union_left _ (by simp [Polynomial.mem_roots hq, h]))
  have ha₁0 : a₁ ≠ 0 := fun h => ha₁ (Finset.mem_union_right _ (by simp [h]))
  let P : Polynomial K := aeval (![Polynomial.C a₁, Polynomial.C a₁ * Polynomial.X] : Fin 2 → Polynomial K) Q
  have hP : P ≠ 0 := by
    intro h
    have h1 := polyEval_aux Q a₁ (b₀ / a₁)
    have h2 : Polynomial.eval (b₀ / a₁) P = 0 := by rw [h]; simp
    have h3 : MvPolynomial.eval ![a₁, a₁ * (b₀ / a₁)] Q = Polynomial.eval a₁ q := by
      rw [mul_div_cancel₀ _ ha₁0, ← polyEval1_aux Q b₀ a₁]
    exact ha₁q (h3.symm.trans (h1.symm.trans h2))
  refine ⟨{u | P.IsRoot u}, Polynomial.finite_setOf_isRoot hP, fun u hu => ⟨a₁, ha₁0, ?_⟩⟩
  have hu' : Polynomial.eval u P ≠ 0 := hu
  have h1 := polyEval_aux Q a₁ u
  have h4 : (fun i => (Module.finBasis K V).repr (a₁ • (v + u • w)) i) =
      fun i => a₁ * c i + (a₁ * u) * e i := by
    funext i
    simp [c, e]
    ring
  show MvPolynomial.eval (fun i => (Module.finBasis K V).repr (a₁ • (v + u • w)) i) F ≠ 0
  rw [h4, ← hQ, ← h1]
  exact hu'

theorem exists_translate_poly [Infinite K] {V : Type*} [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] (v₀ : V) (F : MvPolynomial (Fin (Module.finrank K V)) K) (hF : F ≠ 0) :
    ∃ H : MvPolynomial (Fin (Module.finrank K V)) K, H ≠ 0 ∧ ∀ t : V,
      MvPolynomial.eval (fun i => (Module.finBasis K V).repr t i) H ≠ 0 →
      ∃ R : Set K, R.Finite ∧ ∀ u ∉ R,
        MvPolynomial.eval (fun i => (Module.finBasis K V).repr (v₀ + u • t) i) F ≠ 0 := by
  classical
  obtain ⟨x, hx⟩ : ∃ x : Fin (Module.finrank K V) → K, MvPolynomial.eval x F ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact hF (MvPolynomial.funext fun c => by simpa using hcon c)
  let c : Fin (Module.finrank K V) → K := fun i => (Module.finBasis K V).repr v₀ i
  let g : Fin (Module.finrank K V) → Polynomial (MvPolynomial (Fin (Module.finrank K V)) K) :=
    fun i => Polynomial.C (MvPolynomial.C (c i)) + Polynomial.X * Polynomial.C (MvPolynomial.X i)
  let Φ : Polynomial (MvPolynomial (Fin (Module.finrank K V)) K) := aeval g F
  -- evaluation homomorphism
  have hev : ∀ (τ : Fin (Module.finrank K V) → K) (u : K),
      ∀ p : Polynomial (MvPolynomial (Fin (Module.finrank K V)) K), Polynomial.eval u (p.map (MvPolynomial.eval τ)) =
        Polynomial.aevalTower (MvPolynomial.aeval τ : MvPolynomial (Fin (Module.finrank K V)) K →ₐ[K] K) u p := by
    intro τ u p
    rw [Polynomial.eval_map]
    rfl
  have hΦev : ∀ (τ : Fin (Module.finrank K V) → K) (u : K),
      Polynomial.eval u (Φ.map (MvPolynomial.eval τ)) =
        MvPolynomial.eval (fun i => c i + u * τ i) F := by
    intro τ u
    rw [hev]
    have := congrArg (fun φ => φ F) (MvPolynomial.comp_aeval (R := K) (S₁ := Polynomial (MvPolynomial (Fin (Module.finrank K V)) K)) (B := K) g
      (Polynomial.aevalTower (MvPolynomial.aeval τ : MvPolynomial (Fin (Module.finrank K V)) K →ₐ[K] K) u))
    simp only [AlgHom.comp_apply] at this
    rw [this]
    show MvPolynomial.eval _ F = _
    congr 2
    funext i
    simp [g, MvPolynomial.aeval_C, MvPolynomial.aeval_X]
    ring
  have hΦ : Φ ≠ 0 := by
    intro h
    have h1 := hΦev (fun i => x i - c i) 1
    rw [h] at h1
    simp only [Polynomial.map_zero, Polynomial.eval_zero] at h1
    have h2 : (fun i => c i + 1 * (x i - c i)) = x := by funext i; ring
    rw [h2] at h1
    exact hx h1.symm
  refine ⟨Φ.leadingCoeff, Polynomial.leadingCoeff_ne_zero.2 hΦ, fun t ht => ?_⟩
  set τ : Fin (Module.finrank K V) → K := fun i => (Module.finBasis K V).repr t i with hτ
  have hmap : Φ.map (MvPolynomial.eval τ) ≠ 0 := by
    intro h
    apply ht
    have : (Φ.map (MvPolynomial.eval τ)).coeff Φ.natDegree = 0 := by rw [h]; simp
    rw [Polynomial.coeff_map] at this
    exact this
  refine ⟨{u | (Φ.map (MvPolynomial.eval τ)).IsRoot u}, Polynomial.finite_setOf_isRoot hmap, fun u hu => ?_⟩
  have hu' : Polynomial.eval u (Φ.map (MvPolynomial.eval τ)) ≠ 0 := hu
  rw [hΦev] at hu'
  have : (fun i => (Module.finBasis K V).repr (v₀ + u • t) i) = fun i => c i + u * τ i := by
    funext i; simp [c, τ]
  rw [this]
  exact hu'

end KLOS.Lsim.Dense

end
