module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.Defs
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.Ji.Graph
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.Ji.BertiniDecomp.Veronese
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.LefschetzProof.BaseChange
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.Ji.KernelExtBCF

set_option maxSynthPendingDepth 3

/-!
# Ji, field-extension step: descent of generic sets along `k ⊆ K` (helpers for `KernelExt.lean`)

* `isGenericSet_preimage_of_span` (proved): if `Φ : W →ₛₗ[k → K] W_K` is a semilinear map between
  finite-dimensional spaces whose image spans `W_K` over `K`, then the preimage of a `K`-generic
  subset of `W_K` is `k`-generic in `W`.  (A nonzero polynomial over `K` pulls back to a nonzero
  polynomial `Q` over `K` in the `k`-coordinates of `W`; applying a `k`-linear functional
  `φ : K → k` to the coefficients gives a nonzero polynomial over `k` whose non-vanishing implies
  the non-vanishing of `Q` at `k`-points.)
-/

@[expose] public noncomputable section

namespace KLOS.Ji.BC

open MvPolynomial

section Descent

variable {k K : Type*} [Field k] [Field K] [Algebra k K]
  {W WK : Type*} [AddCommGroup W] [Module k W] [AddCommGroup WK] [Module K WK]

/-- Applying a `k`-linear functional `φ : K → k` to the coefficients of a polynomial over `K`. -/
def coeffMap (φ : K →ₗ[k] k) {n : ℕ} (Q : MvPolynomial (Fin n) K) : MvPolynomial (Fin n) k :=
  ∑ d ∈ Q.support, monomial d (φ (Q.coeff d))

theorem eval_coeffMap (φ : K →ₗ[k] k) {n : ℕ} (Q : MvPolynomial (Fin n) K) (x : Fin n → k) :
    eval x (coeffMap φ Q) = φ (eval (fun i => algebraMap k K (x i)) Q) := by
  classical
  simp only [coeffMap, map_sum, eval_monomial]
  conv_rhs => rw [MvPolynomial.eval_eq' (fun i => algebraMap k K (x i)) Q]
  rw [map_sum]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [Finsupp.prod_fintype _ _ (fun i => by simp)]
  have : (∏ i, (algebraMap k K (x i)) ^ d i) = algebraMap k K (∏ i, x i ^ d i) := by simp
  rw [this, mul_comm (Q.coeff d), ← Algebra.smul_def, map_smul, smul_eq_mul, mul_comm]

/-- If `Q ≠ 0` there is a `k`-linear functional `φ : K → k` with `coeffMap φ Q ≠ 0`. -/
theorem exists_coeffMap_ne_zero {n : ℕ} {Q : MvPolynomial (Fin n) K} (hQ : Q ≠ 0) :
    ∃ φ : K →ₗ[k] k, coeffMap φ Q ≠ 0 := by
  classical
  obtain ⟨d, hd⟩ : ∃ d, Q.coeff d ≠ 0 := by
    by_contra h
    push Not at h
    exact hQ (MvPolynomial.ext _ _ fun d => by simpa using h d)
  obtain ⟨φ, hφ⟩ : ∃ φ : Module.Dual k K, φ (Q.coeff d) ≠ 0 := by
    by_contra h
    push Not at h
    exact hd ((Module.forall_dual_apply_eq_zero_iff k (Q.coeff d)).1 h)
  refine ⟨φ, fun h0 => hφ ?_⟩
  have := congrArg ((fun p : MvPolynomial _ _ => p.coeff d)) h0
  simpa [coeffMap, coeff_sum, coeff_monomial, hd] using this

/-- Descent of non-vanishing: if `Q(algebraMap ∘ x)` vanishes... (used below). -/
theorem eval_ne_zero_of_coeffMap {n : ℕ} (Q : MvPolynomial (Fin n) K) (φ : K →ₗ[k] k)
    (x : Fin n → k) (h : eval x (coeffMap φ Q) ≠ 0) :
    eval (fun i => algebraMap k K (x i)) Q ≠ 0 := by
  rw [eval_coeffMap] at h
  intro h0
  exact h (by rw [h0, map_zero])

/-- **Descent of generic sets** along a semilinear map `Φ : W → W_K` (over `k ⊆ K`) of finite
dimensional spaces whose image spans `W_K` over `K`: the preimage of a `K`-generic set is
`k`-generic. -/
theorem isGenericSet_preimage_of_span [Infinite K] [Module.Finite k W] [Module.Finite K WK]
    (Φ : W →ₛₗ[algebraMap k K] WK) (hΦ : Submodule.span K (Set.range Φ) = ⊤)
    {S : Set WK} (hS : KLOS.IsGenericSet (k := K) S) :
    KLOS.IsGenericSet (k := k) (Φ ⁻¹' S) := by
  classical
  obtain ⟨n, bK, P, hP, hPS⟩ := hS
  let b := Module.finBasis k W
  let N := Module.finrank k W
  let A : Fin n → Fin N → K := fun i j => bK.repr (Φ (b j)) i
  have hΦw : ∀ w, Φ w = ∑ j, algebraMap k K (b.repr w j) • Φ (b j) := by
    intro w
    conv_lhs => rw [← b.sum_repr w]
    rw [map_sum]
    exact Finset.sum_congr rfl fun j _ => map_smulₛₗ Φ _ _
  have hcoord : ∀ w i, bK.repr (Φ w) i = ∑ j, A i j * algebraMap k K (b.repr w j) := by
    intro w i
    rw [hΦw w]
    simp [map_sum, A, Algebra.smul_def]
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  let Q : MvPolynomial (Fin N) K := bind₁ (fun i => ∑ j, C (A i j) * X j) P
  have hevalQ : ∀ z : Fin N → K, eval z Q = eval (fun i => ∑ j, A i j * z j) P := by
    intro z
    show eval₂Hom (RingHom.id K) z (bind₁ _ P) = eval₂Hom (RingHom.id K) _ P
    rw [eval₂Hom_bind₁]
    refine congrArg (fun g => eval₂Hom (RingHom.id K) g P) (funext fun i => ?_)
    simp
  have hsurj : ∀ y : Fin n → K, ∃ z : Fin N → K, (fun i => ∑ j, A i j * z j) = y := by
    intro y
    have hv : bK.equivFun.symm y ∈ Submodule.span K (Set.range fun j => Φ (b j)) := by
      have : Submodule.span K (Set.range Φ) ≤ Submodule.span K (Set.range fun j => Φ (b j)) := by
        refine Submodule.span_le.2 ?_
        rintro _ ⟨w, rfl⟩
        rw [hΦw w]
        exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
      exact this (hΦ ▸ Submodule.mem_top)
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun K).1 hv
    refine ⟨c, funext fun i => ?_⟩
    have hy' : bK.repr (bK.equivFun.symm y) i = y i := by
      rw [← Module.Basis.equivFun_apply, LinearEquiv.apply_symm_apply]
    have := congrArg (fun v => bK.repr v i) hc
    simp only [map_sum, map_smul, Finsupp.coe_finset_sum, Finset.sum_apply, Finsupp.coe_smul,
      Pi.smul_apply, smul_eq_mul, hy'] at this
    rw [← this]
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  have hQ : Q ≠ 0 := by
    intro h0
    obtain ⟨y, hy⟩ : ∃ y : Fin n → K, eval y P ≠ 0 := by
      by_contra h
      push Not at h
      exact hP (MvPolynomial.funext fun x => by simpa using h x)
    obtain ⟨z, rfl⟩ := hsurj y
    apply hy
    rw [← hevalQ, h0, map_zero]
  obtain ⟨φ, hφ⟩ := exists_coeffMap_ne_zero (k := k) hQ
  refine ⟨N, b, coeffMap φ Q, hφ, fun w hw => ?_⟩
  apply hPS
  have := eval_ne_zero_of_coeffMap (k := k) Q φ _ hw
  rw [hevalQ] at this
  simpa [hcoord] using this

end Descent

section Bridge

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Stacks.Ample
  KLOS.LeanEvalDefs

universe u

variable {X : Scheme.{u}} {k : Type u} [Field k] {f : X ⟶ Spec (.of k)}

/-- **Graph closures are invariant under isomorphism of the line bundle.**  If `e : L ≅ L'` is an
isomorphism of invertible sheaves on `X` then `(X', p, q)` is a normalised graph closure of `σ`
iff it is one of `e ∘ σ` (the base-free open `X ∖ B`, the sections `σᵢ|_U`, and hence the map
`φ_U : U → ℙᵐ` they define, are transported by `e`). -/
theorem isGraphClosure_of_iso {L L' : X.Modules} [IsInvertibleModule X L] [IsInvertibleModule X L']
    (e : L ≅ L') {m : ℕ} (σ : Fin (m + 1) → Γ(L, ⊤)) {X' : Scheme.{u}} {p : X' ⟶ X}
    {q : X' ⟶ projectiveSpaceOver m (Spec (.of k))}
    (hG : KLOS.Ji.IsGraphClosure (L := L) σ f X' p q) :
    KLOS.Ji.IsGraphClosure (L := L') (fun i => e.hom.app ⊤ (σ i)) f X' p q :=
  isGraphClosure_of_iso' e σ hG

variable {K : Type u} [Field K] [Algebra k K]
variable (L₀ : X.Modules) [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 L₀] {d : ℕ}
  [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 (tensorPowModule X L₀ (d : ℤ))]

/-- **The base-changed linear system** (flat base change, `Γ(X_K, M_K) = Γ(X, M) ⊗_k K`).
For `V ⊆ Γ(X, L₀^d)` containing a Veronese system of a closed embedding there are

* an isomorphism `e : (L₀^d)_K ≅ (L₀_K)^d` on `X_K`,
* a finite dimensional `K`-linear system `V_K ⊆ Γ(X_K, (L₀_K)^d)` which again contains a Veronese
  system (the closed embedding `X ↪ ℙᴺ_k` base changes to `X_K ↪ ℙᴺ_K`, and monomials pull back to
  monomials), and
* a semilinear map `ι : V → V_K` with `ι(s) = e (s_K)` whose image spans `V_K` over `K`
  (`V_K` is the `K`-span of the pull-backs of the sections of `V`). -/
theorem exists_bc_linSys (hX : NPVar X k f) (V : KLOS.Bertini.LinSys f (tensorPowModule X L₀ (d : ℤ)))
    (hV : KLOS.Ji.ContainsVeronese f L₀ d V) :
    ∃ (e : Lefschetz.bcModule f K (tensorPowModule X L₀ (d : ℤ)) ≅
        tensorPowModule (Bertini.baseChange f K) (Lefschetz.bcModule f K L₀) (d : ℤ))
      (VK : KLOS.Bertini.LinSys (Lefschetz.bcStruct f K)
        (tensorPowModule (Bertini.baseChange f K) (Lefschetz.bcModule f K L₀) (d : ℤ)))
      (ι : V →ₛₗ[algebraMap k K] VK),
      Module.Finite K VK ∧ KLOS.Ji.ContainsVeronese (Lefschetz.bcStruct f K)
        (Lefschetz.bcModule f K L₀) d VK ∧ Submodule.span K (Set.range ι) = ⊤ ∧
      ∀ s : V, KLOS.Bertini.sec (ι s) =
        e.hom.app ⊤ (Lefschetz.bcSec f K _ (s : Stacks.Bertini.globalSections k f _)) :=
  exists_bc_linSys' L₀ hX V hV

end Bridge

end KLOS.Ji.BC

end
