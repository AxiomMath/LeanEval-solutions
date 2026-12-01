module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.Defs

set_option maxSynthPendingDepth 3

/-!
# Generic linear independence of images (linear algebra over a finite extension)

`isGeneral_linearIndependent`: if the `K`-span of the image of a `k`-linear map `φ : V → N` is all of
the finite-dimensional `K`-space `N` (`K/k` finite), then for `c ≤ dim_K N` the tuples
`(s₁,…,s_c) ∈ V^c` with `φ(s_i)` `K`-linearly independent are *general* (nonzero polynomial in the
coordinates: a suitable `c × c` minor, taken to the `K/k`-norm).
-/

@[expose] public noncomputable section

universe u v

namespace KLOS.Link.Res.BP

open MvPolynomial in
/-- The linear polynomial (in coordinates) representing a linear functional. -/
def bpLin_poly {k : Type*} [Field k] {V : Type*} [AddCommGroup V] [Module k V]
    [FiniteDimensional k V] (l : V →ₗ[k] k) : MvPolynomial (Fin (Module.finrank k V)) k :=
  ∑ j, C (l (Module.finBasis k V j)) * X j

open MvPolynomial in
theorem bpLin_eval_poly {k : Type*} [Field k] {V : Type*} [AddCommGroup V] [Module k V]
    [FiniteDimensional k V] (l : V →ₗ[k] k) (s : V) :
    eval (KLOS.Bertini.coords s) (bpLin_poly l) = l s := by
  simp only [bpLin_poly, map_sum, map_mul, eval_C, eval_X]
  have : l s = ∑ x, (Module.finBasis k V).repr s x * l (Module.finBasis k V x) := by
    conv_lhs => rw [← (Module.finBasis k V).sum_repr s]
    rw [map_sum]
    simp only [map_smul, smul_eq_mul]
  rw [this]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

/-- Coordinates of the image under `u`, as polynomials in the coordinates of the source. -/
def bpLin_pull {k : Type*} [Field k] {V₁ V₂ : Type*} [AddCommGroup V₁] [Module k V₁]
    [FiniteDimensional k V₁] [AddCommGroup V₂] [Module k V₂] [FiniteDimensional k V₂]
    (u : V₁ →ₗ[k] V₂) (i : Fin (Module.finrank k V₂)) :
    MvPolynomial (Fin (Module.finrank k V₁)) k :=
  bpLin_poly ((Module.finBasis k V₂).coord i ∘ₗ u)

theorem bpLin_eval_pull {k : Type*} [Field k] {V₁ V₂ : Type*} [AddCommGroup V₁] [Module k V₁]
    [FiniteDimensional k V₁] [AddCommGroup V₂] [Module k V₂] [FiniteDimensional k V₂]
    (u : V₁ →ₗ[k] V₂) (i : Fin (Module.finrank k V₂)) (s : V₁) :
    MvPolynomial.eval (KLOS.Bertini.coords s) (bpLin_pull u i) = KLOS.Bertini.coords (u s) i := by
  simp [bpLin_pull, bpLin_eval_poly, KLOS.Bertini.coords]

open MvPolynomial in
theorem bpLin_pull_comp {k : Type*} [Field k] {V₁ V₂ V₃ : Type*} [AddCommGroup V₁] [Module k V₁]
    [FiniteDimensional k V₁] [AddCommGroup V₂] [Module k V₂] [FiniteDimensional k V₂]
    [AddCommGroup V₃] [Module k V₃] [FiniteDimensional k V₃]
    (u : V₁ →ₗ[k] V₂) (w : V₂ →ₗ[k] V₃) (i : Fin (Module.finrank k V₃)) :
    bind₁ (bpLin_pull u) (bpLin_pull w i) = bpLin_pull (w ∘ₗ u) i := by
  simp only [bpLin_pull, bpLin_poly, map_sum, map_mul, bind₁_C_right, bind₁_X_right]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  have h : ∀ x : V₂, (Module.finBasis k V₃).coord i (w x) =
      ∑ l, (Module.finBasis k V₂).repr x l * (Module.finBasis k V₃).coord i (w (Module.finBasis k V₂ l)) := by
    intro x
    conv_lhs => rw [← (Module.finBasis k V₂).sum_repr x]
    rw [map_sum, map_sum]
    simp only [map_smul, smul_eq_mul]
  simp only [LinearMap.comp_apply, h (u (Module.finBasis k V₁ j)), map_sum, Finset.sum_mul, C_mul,
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun l _ => ?_
  simp [mul_comm, mul_left_comm, mul_assoc]

open MvPolynomial in
theorem bpLin_pull_id {k : Type*} [Field k] {V : Type*} [AddCommGroup V] [Module k V]
    [FiniteDimensional k V] (i : Fin (Module.finrank k V)) :
    bpLin_pull (LinearMap.id : V →ₗ[k] V) i = X i := by
  simp [bpLin_pull, bpLin_poly, Finsupp.single_apply]

open MvPolynomial in
theorem bpLin_det {k : Type*} [Field k] {V : Type*} [AddCommGroup V] [Module k V]
    [FiniteDimensional k V] {ι : Type*} [Fintype ι] [DecidableEq ι] (l : ι → ι → (V →ₗ[k] k)) :
    ∃ F : MvPolynomial (Fin (Module.finrank k V)) k,
      ∀ s, eval (KLOS.Bertini.coords s) F = (Matrix.of fun r q => l r q s).det := by
  refine ⟨(Matrix.of fun r q => bpLin_poly (l r q)).det, fun s => ?_⟩
  rw [RingHom.map_det]
  congr 1
  ext r q
  simp [bpLin_eval_poly]

/-- The `k`-linear map `k^{c×d} → N`, `μ ↦ ∑ μ_{ia} • (e_a • φ(s_i))`. -/
def bpLin_T {k : Type*} [Field k] {K : Type*} [Field K] [Algebra k K] {d : ℕ} (e : Fin d → K)
    {V N : Type*} [AddCommGroup V] [Module k V] [AddCommGroup N] [Module K N] [Module k N]
    (φ : V →ₗ[k] N) {c : ℕ} (s : Fin c → V) : (Fin c × Fin d → k) →ₗ[k] N :=
  Fintype.linearCombination k (fun q : Fin c × Fin d => e q.2 • φ (s q.1))

theorem bpLin_T_apply {k : Type*} [Field k] {K : Type*} [Field K] [Algebra k K] {d : ℕ}
    (e : Module.Basis (Fin d) k K)
    {V N : Type*} [AddCommGroup V] [Module k V] [AddCommGroup N] [Module K N] [Module k N]
    [IsScalarTower k K N]
    (φ : V →ₗ[k] N) {c : ℕ} (s : Fin c → V) (μ : Fin c × Fin d → k) :
    bpLin_T e φ s μ = ∑ i, (∑ a, μ (i, a) • e a) • φ (s i) := by
  simp only [bpLin_T, Fintype.linearCombination_apply, Fintype.sum_prod_type, Finset.sum_smul,
    smul_assoc]

theorem bpLin_T_inj_iff {k : Type*} [Field k] {K : Type*} [Field K] [Algebra k K] {d : ℕ}
    (e : Module.Basis (Fin d) k K)
    {V N : Type*} [AddCommGroup V] [Module k V] [AddCommGroup N] [Module K N] [Module k N]
    [IsScalarTower k K N]
    (φ : V →ₗ[k] N) {c : ℕ} (s : Fin c → V) :
    Function.Injective (bpLin_T e φ s) ↔ LinearIndependent K (fun i => φ (s i)) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot', Fintype.linearIndependent_iff]
  constructor
  · intro h g hg
    have h1 : ∀ i, (∑ a, e.repr (g i) a • e a) = g i := fun i => e.sum_repr (g i)
    have := h (fun q => e.repr (g q.1) q.2) (by
      rw [bpLin_T_apply]
      simp only [h1]
      exact hg)
    intro i
    have h2 : e.repr (g i) = 0 := by
      ext a
      exact congrFun this (i, a)
    simpa using h2
  · intro h μ hμ
    rw [bpLin_T_apply] at hμ
    have := h (fun i => ∑ a, μ (i, a) • e a) hμ
    funext ⟨i, a⟩
    have h3 := (Fintype.linearIndependent_iff.mp e.linearIndependent) (fun a => μ (i, a)) (this i)
    exact h3 a

theorem bpLin_exists_indep {k : Type*} [Field k] {K : Type*} [Field K] [Algebra k K]
    {V N : Type*} [AddCommGroup V] [Module k V] [AddCommGroup N] [Module K N] [Module k N]
    [FiniteDimensional K N] (φ : V →ₗ[k] N) (hspan : Submodule.span K (Set.range φ) = ⊤)
    (c : ℕ) (hc : c ≤ Module.finrank K N) :
    ∃ v : Fin c → V, LinearIndependent K (fun i => φ (v i)) := by
  obtain ⟨b, hb, hsp, hli⟩ := exists_linearIndependent K (Set.range φ)
  haveI : Finite b := hli.finite
  haveI := Fintype.ofFinite b
  have hcard : Fintype.card b = Module.finrank K N := by
    rw [← finrank_span_eq_card hli] 
    rw [show Set.range (Subtype.val : b → N) = b by simp, hsp, hspan]
    simp
  let e : Fin (Fintype.card b) ≃ b := (Fintype.equivFin b).symm
  have hc' : c ≤ Fintype.card b := hcard ▸ hc
  have hmem : ∀ i : Fin c, ((e (Fin.castLE hc' i) : b) : N) ∈ Set.range φ :=
    fun i => hb (e (Fin.castLE hc' i)).2
  choose v hv using hmem
  refine ⟨v, ?_⟩
  have : (fun i => φ (v i)) = fun i : Fin c => ((e (Fin.castLE hc' i) : b) : N) :=
    funext hv
  rw [this]
  exact hli.comp (fun i : Fin c => e (Fin.castLE hc' i))
    (e.injective.comp (Fin.castLE_injective hc'))

theorem isGeneral_linearIndependent {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K]
    [FiniteDimensional k K] {V : Type v} [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    {N : Type v} [AddCommGroup N] [Module K N] [Module k N] [IsScalarTower k K N]
    [FiniteDimensional K N] (φ : V →ₗ[k] N) (hspan : Submodule.span K (Set.range φ) = ⊤)
    (c : ℕ) (hc : c ≤ Module.finrank K N) :
    KLOS.Bertini.IsGeneral (k := k) (V := Fin c → V)
      (fun s => LinearIndependent K (fun i => φ (s i))) := by
  classical
  obtain ⟨v, hv⟩ := bpLin_exists_indep φ hspan c hc
  let e := Module.finBasis k K
  have hTv : Function.Injective (bpLin_T e φ v) := (bpLin_T_inj_iff e φ v).mpr hv
  obtain ⟨π, hπ⟩ := LinearMap.exists_leftInverse_of_injective (bpLin_T e φ v)
    (LinearMap.ker_eq_bot.mpr hTv)
  let sm : Fin (Module.finrank k K) → N →ₗ[k] N :=
    fun a => ((LinearMap.lsmul K N) (e a)).restrictScalars k
  let l : (Fin c × Fin (Module.finrank k K)) → (Fin c × Fin (Module.finrank k K)) →
      ((Fin c → V) →ₗ[k] k) :=
    fun r q => LinearMap.proj r ∘ₗ π ∘ₗ sm q.2 ∘ₗ φ ∘ₗ LinearMap.proj q.1
  obtain ⟨F, hF⟩ := bpLin_det l
  have hM : ∀ (s : Fin c → V) μ, (Matrix.of fun r q => l r q s).mulVec μ =
      π (bpLin_T e φ s μ) := by
    intro s μ
    funext r
    simp [Matrix.mulVec, dotProduct, l, bpLin_T, Fintype.linearCombination_apply, map_sum,
      map_smul, sm]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  refine ⟨F, ?_, ?_⟩
  · intro h0
    have h1 := hF v
    rw [h0, map_zero] at h1
    have hinj : Function.Injective (Matrix.of fun r q => l r q v).mulVec := by
      intro x y hxy
      have := congrArg π.comp (rfl : bpLin_T e φ v = bpLin_T e φ v)
      rw [hM, hM] at hxy
      have h2 := congrFun (congrArg DFunLike.coe hπ) x
      have h3 := congrFun (congrArg DFunLike.coe hπ) y
      simp only [LinearMap.comp_apply, LinearMap.id_apply] at h2 h3
      rw [← h2, ← h3, hxy]
    have := (Matrix.mulVec_injective_iff_isUnit.mp hinj)
    rw [Matrix.isUnit_iff_isUnit_det] at this
    exact this.ne_zero h1.symm
  · intro s hs
    rw [hF s] at hs
    have hu : IsUnit (Matrix.of fun r q => l r q s) := by
      rw [Matrix.isUnit_iff_isUnit_det]; exact isUnit_iff_ne_zero.mpr hs
    have hinj := Matrix.mulVec_injective_iff_isUnit.mpr hu
    rw [← bpLin_T_inj_iff e φ s]
    intro x y hxy
    apply hinj
    rw [hM, hM, hxy]

/-- Genericity pulls back along a surjective linear map. -/
theorem isGeneral_of_surjective {k : Type u} [Field k] {W : Type v} {V : Type v} [AddCommGroup W]
    [Module k W] [FiniteDimensional k W] [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    (g : W →ₗ[k] V) (hg : Function.Surjective g) {P : V → Prop}
    (h : KLOS.Bertini.IsGeneral (k := k) P) : KLOS.Bertini.IsGeneral (k := k) (fun w => P (g w)) := by
  obtain ⟨F, hF, hP⟩ := h
  obtain ⟨σ, hσ⟩ := LinearMap.exists_rightInverse_of_surjective g
    (LinearMap.range_eq_top.mpr hg)
  refine ⟨MvPolynomial.bind₁ (bpLin_pull g) F, fun hz => hF ?_, fun w hw => hP (g w) ?_⟩
  · have := congrArg (MvPolynomial.bind₁ (bpLin_pull σ)) hz
    rw [MvPolynomial.bind₁_bind₁] at this
    simp only [bpLin_pull_comp, hσ, bpLin_pull_id, MvPolynomial.bind₁_X_left, map_zero] at this
    simpa using this
  · have h2 := MvPolynomial.eval₂Hom_bind₁ (RingHom.id k) (KLOS.Bertini.coords w) (bpLin_pull g) F
    have h3 : (fun i => (MvPolynomial.eval₂Hom (RingHom.id k) (KLOS.Bertini.coords w))
        (bpLin_pull g i)) = KLOS.Bertini.coords (g w) :=
      funext fun i => bpLin_eval_pull g i w
    rw [h3] at h2
    change MvPolynomial.eval (KLOS.Bertini.coords w) (MvPolynomial.bind₁ (bpLin_pull g) F) ≠ 0 at hw
    rw [show MvPolynomial.eval (KLOS.Bertini.coords w) = MvPolynomial.eval₂Hom (RingHom.id k)
      (KLOS.Bertini.coords w) from rfl, h2] at hw
    exact hw

end KLOS.Link.Res.BP

end
