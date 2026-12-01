module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.Defs
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.Descent

set_option maxSynthPendingDepth 3

/-!
# Descent of `IsGeneral` along field extensions (for Ji 2.13 / 2.15)

Pure algebra: `IsGeneral.of_semilinear` and `exists_mvPolynomial_descent`.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry

universe u

namespace KLOS.Ji

open KLOS.Bertini

/-- **Polynomial descent.**  A nonzero polynomial `G ∈ K[x]` yields a nonzero `H ∈ k[x]` such that
`H(x) ≠ 0 ⇒ G(x) ≠ 0` for all `k`-rational points `x`. -/
theorem exists_mvPolynomial_descent {k K σ : Type*} [Field k] [Field K] [Algebra k K]
    (G : MvPolynomial σ K) (hG : G ≠ 0) :
    ∃ H : MvPolynomial σ k, H ≠ 0 ∧ ∀ x : σ → k,
      MvPolynomial.eval x H ≠ 0 → MvPolynomial.eval (fun i => algebraMap k K (x i)) G ≠ 0 := by
  obtain ⟨m, hm⟩ : ∃ m, G.coeff m ≠ 0 := by
    by_contra h
    push Not at h
    exact hG (MvPolynomial.ext _ _ (by simpa using h))
  obtain ⟨l, hl⟩ : ∃ l : Module.Dual k K, l (G.coeff m) ≠ 0 := by
    by_contra h
    push Not at h
    exact hm ((Module.forall_dual_apply_eq_zero_iff k _).1 h)
  classical
  let H : MvPolynomial σ k := ∑ d ∈ G.support, MvPolynomial.monomial d (l (G.coeff d))
  have hcoef : ∀ d, H.coeff d = if d ∈ G.support then l (G.coeff d) else 0 := by
    intro d
    simp only [H, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
    simp
  refine ⟨H, fun h => hl ?_, fun x hx hG0 => hx ?_⟩
  · have := hcoef m
    rw [h, if_pos (MvPolynomial.mem_support_iff.2 hm)] at this
    simpa using this.symm
  · have h0 : l (MvPolynomial.eval (fun i => algebraMap k K (x i)) G) = 0 := by
      rw [hG0, map_zero]
    rw [MvPolynomial.eval_eq, map_sum] at h0
    simp only [H, map_sum, MvPolynomial.eval_monomial]
    rw [← h0]
    refine Finset.sum_congr rfl fun d _ => ?_
    have this : (∏ i ∈ d.support, (algebraMap k K (x i)) ^ d i) =
        algebraMap k K (∏ i ∈ d.support, x i ^ d i) := by simp [map_prod, map_pow]
    have key : ∀ (c : K) (P : k), c * algebraMap k K P = P • c := fun c P => by
      rw [Algebra.smul_def, mul_comm]
    rw [this, key, map_smul, smul_eq_mul, mul_comm]
    rfl

/-- **Descent of generality along a semilinear coordinate comparison.**  Let `φ : V → V'` be
`k`-semilinear (for `k ⊆ K`), injective, with `K`-span of the range `⊤` and equal dimensions.
If `P'` holds generally on `V'` over `K` and `P' (φ v) → P v`, then `P` holds generally on `V`
over `k`. -/
theorem IsGeneral.of_semilinear {k K : Type*} [Field k] [Field K] [Algebra k K]
    {V V' : Type*} [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    [AddCommGroup V'] [Module K V'] [FiniteDimensional K V']
    (φ : V →ₛₗ[algebraMap k K] V') (hspan : Submodule.span K (Set.range φ) = ⊤)
    (hdim : Module.finrank K V' = Module.finrank k V)
    {P : V → Prop} {P' : V' → Prop} (hP : ∀ v, P' (φ v) → P v) (h : IsGeneral (k := K) P') :
    IsGeneral (k := k) P := by
  obtain ⟨F, hF, hFP⟩ := h
  let b := Module.finBasis k V
  have hspan' : ⊤ ≤ Submodule.span K (Set.range (fun i => φ (b i))) := by
    rw [← hspan, Submodule.span_le]
    rintro _ ⟨v, rfl⟩
    have : v = ∑ i, b.repr v i • b i := (b.sum_repr v).symm
    rw [this, map_sum]
    refine Submodule.sum_mem _ fun i _ => ?_
    rw [LinearMap.map_smulₛₗ]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  let b' : Module.Basis (Fin (Module.finrank k V)) K V' :=
    basisOfTopLeSpanOfCardEqFinrank (fun i => φ (b i)) hspan' (by simp [hdim])
  have hb' : ∀ i, b' i = φ (b i) := fun i => by simp [b']
  have hrepr : ∀ v, b'.repr (φ v) = fun i => algebraMap k K (b.repr v i) := by
    intro v
    have : φ v = ∑ i, algebraMap k K (b.repr v i) • b' i := by
      conv_lhs => rw [← b.sum_repr v]
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [LinearMap.map_smulₛₗ, hb']
    rw [this, b'.repr_sum_self]
  obtain ⟨G, hG, hGF⟩ := exists_poly_of_basis b' (Module.finBasis K V') F hF
  obtain ⟨H, hH, hHG⟩ := exists_mvPolynomial_descent (k := k) G hG
  refine ⟨H, hH, fun v hv => hP v (hFP _ ?_)⟩
  have := hHG (b.repr v) hv
  rw [← hrepr v] at this
  rw [hGF (φ v)] at this
  exact this

/-- The map `(Fin r → V) × (Fin r → V) → (Fin r → V') × (Fin r → V')` induced coordinatewise by a
semilinear `φ`. -/
def prodPiMap {k K : Type*} [Field k] [Field K] [Algebra k K] {V V' : Type*} [AddCommGroup V]
    [Module k V] [AddCommGroup V'] [Module K V'] (φ : V →ₛₗ[algebraMap k K] V') (r : ℕ) :
    ((Fin r → V) × (Fin r → V)) →ₛₗ[algebraMap k K] ((Fin r → V') × (Fin r → V')) where
  toFun st := (fun i => φ (st.1 i), fun i => φ (st.2 i))
  map_add' x y := by ext <;> simp
  map_smul' c x := by ext <;> simp

theorem prodPiMap_injective {k K : Type*} [Field k] [Field K] [Algebra k K] {V V' : Type*}
    [AddCommGroup V] [Module k V] [AddCommGroup V'] [Module K V'] (φ : V →ₛₗ[algebraMap k K] V')
    (hφ : Function.Injective φ) (r : ℕ) : Function.Injective (prodPiMap φ r) := by
  intro x y h
  have h1 := congrArg Prod.fst h
  have h2 := congrArg Prod.snd h
  refine Prod.ext (funext fun i => hφ ?_) (funext fun i => hφ ?_)
  · exact congrFun h1 i
  · exact congrFun h2 i

theorem prodPiMap_span {k K : Type*} [Field k] [Field K] [Algebra k K] {V V' : Type*}
    [AddCommGroup V] [Module k V] [AddCommGroup V'] [Module K V'] (φ : V →ₛₗ[algebraMap k K] V')
    (hspan : Submodule.span K (Set.range φ) = ⊤) (r : ℕ) :
    Submodule.span K (Set.range (prodPiMap φ r)) = ⊤ := by
  set T := Submodule.span K (Set.range (prodPiMap φ r))
  have key : ∀ (ι : V' →ₗ[K] (Fin r → V') × (Fin r → V')),
      (∀ v : V, ι (φ v) ∈ T) → ∀ x, ι x ∈ T := by
    intro ι h x
    have : Submodule.span K (Set.range φ) ≤ T.comap ι := by
      rw [Submodule.span_le]; rintro _ ⟨v, rfl⟩; exact h v
    rw [hspan] at this
    exact this (Submodule.mem_top (x := x))
  rw [eq_top_iff]
  rintro ⟨a, b⟩ -
  have ha : (a, (0 : Fin r → V')) ∈ T := by
    have : (a, (0 : Fin r → V')) = ∑ i, (LinearMap.inl K _ _ ∘ₗ LinearMap.single K (fun _ => V') i)
        (a i) := by
      ext j <;> simp [Prod.fst_sum, Prod.snd_sum, Finset.sum_apply, Pi.single_apply]
    rw [this]
    refine Submodule.sum_mem _ fun i _ => key _ (fun v => ?_) _
    refine Submodule.subset_span ⟨(Pi.single i v, 0), ?_⟩
    ext j <;> simp [prodPiMap, Pi.single_apply] <;> split_ifs <;> simp
  have hb : ((0 : Fin r → V'), b) ∈ T := by
    have : ((0 : Fin r → V'), b) = ∑ i, (LinearMap.inr K _ _ ∘ₗ LinearMap.single K (fun _ => V') i)
        (b i) := by
      ext j <;> simp [Prod.fst_sum, Prod.snd_sum, Finset.sum_apply, Pi.single_apply]
    rw [this]
    refine Submodule.sum_mem _ fun i _ => key _ (fun v => ?_) _
    refine Submodule.subset_span ⟨(0, Pi.single i v), ?_⟩
    ext j <;> simp [prodPiMap, Pi.single_apply] <;> split_ifs <;> simp
  simpa using T.add_mem ha hb

/-- `X_K → X` is surjective. -/
theorem baseChangeProj_surjective' {X : Scheme.{u}} {k : Type u} [Field k] (f : X ⟶ Spec (.of k))
    (K : Type u) [Field K] [Algebra k K] : Function.Surjective (Bertini.baseChangeProj f K) := by
  haveI : Surjective (Spec.map (CommRingCat.ofHom (algebraMap k K))) := inferInstance
  haveI : Surjective (CategoryTheory.Limits.pullback.fst f
      (Spec.map (CommRingCat.ofHom (algebraMap k K)))) := inferInstance
  exact (CategoryTheory.Limits.pullback.fst f
      (Spec.map (CommRingCat.ofHom (algebraMap k K)))).surjective

/-- If the preimage of `Z ⊆ X` in `X_K` is irreducible, so is `Z` (`X_K → X` is a continuous
surjection). -/
theorem isIrreducible_of_preimage_baseChange {X : Scheme.{u}} {k : Type u} [Field k]
    (f : X ⟶ Spec (.of k)) (K : Type u) [Field K] [Algebra k K] {Z : Set X}
    (h : IsIrreducible (Bertini.baseChangeProj f K ⁻¹' Z)) : IsIrreducible Z := by
  have hc : Continuous (Bertini.baseChangeProj f K) :=
    (CategoryTheory.Limits.pullback.fst f
      (Spec.map (CommRingCat.ofHom (algebraMap k K)))).continuous
  have := h.image _ hc.continuousOn
  rwa [Set.image_preimage_eq _ (baseChangeProj_surjective' f K)] at this

end KLOS.Ji
