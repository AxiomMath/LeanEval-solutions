module

public import Mathlib.GroupTheory.CosetCover
public import Mathlib.Algebra.Module.Submodule.Union
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.ProjectiveGeometry.Definable

set_option maxSynthPendingDepth 3

/-!
# Zariski density and semilinear maps (KLOS Z1)

* `KLOS.IsZariskiDense`: not contained in a proper Zariski-closed subset.
* `KLOS.isZariskiClosed_of_basis`, `KLOS.IsZariskiClosed.exists_basis`: the Zariski topology can be
  computed in any basis.
* nonempty Zariski opens of a finite-dimensional space over an infinite field are dense and meet
  pairwise (`KLOS.IsZariskiOpen.inter_nonempty`, `KLOS.IsZariskiOpen.isZariskiDense`).
* `KLOS.IsZariskiDense.eq_zero_of_eval`: a polynomial in `σ`-twisted coordinates vanishing on a dense
  set is zero.
* `KLOS.IsZariskiDense.image_of_bijective`: the image of a dense set under a `σ`-semilinear bijection
  is dense.
* `KLOS.AddMonoidHom.eq_of_finite_ne`: two additive maps on an infinite group agreeing off a finite
  set are equal.
-/

@[expose] public noncomputable section

open Module MvPolynomial

namespace KLOS

section Dense

variable {k : Type*} {V : Type*} [Field k] [AddCommGroup V] [Module k V]

/-- A subset is Zariski dense if it is contained in no proper Zariski-closed subset. -/
def IsZariskiDense (S : Set V) : Prop :=
  ∀ T : Set V, IsZariskiClosed (k := k) T → S ⊆ T → T = Set.univ

/-- Zero sets of polynomials in the coordinates of any (finite) basis are Zariski closed. -/
theorem isZariskiClosed_of_basis {ι : Type*} [Fintype ι] (b : Basis ι k V)
    (T : Set (MvPolynomial ι k)) :
    IsZariskiClosed (k := k) {v : V | ∀ p ∈ T, MvPolynomial.eval (fun i => b.repr v i) p = 0} := by
  classical
  let e := Fintype.equivFin ι
  refine ⟨Fintype.card ι, b.reindex e, (MvPolynomial.rename e) '' T, ?_⟩
  ext v
  simp only [Set.mem_setOf_eq, Set.mem_image, forall_exists_index, and_imp,
    forall_apply_eq_imp_iff₂, MvPolynomial.eval_rename]
  refine forall₂_congr fun p _ => ?_
  have : ((fun i => (b.reindex e).repr v i) ∘ e) = fun i => b.repr v i := by
    ext i; simp [Basis.repr_reindex_apply]
  rw [this]

/-- Basis independence of the Zariski topology. -/
theorem IsZariskiClosed.exists_basis {S : Set V} (hS : IsZariskiClosed (k := k) S) {ι : Type*}
    [Fintype ι] (b : Basis ι k V) :
    ∃ T : Set (MvPolynomial ι k),
      S = {v : V | ∀ p ∈ T, MvPolynomial.eval (fun i => b.repr v i) p = 0} := by
  classical
  obtain ⟨n, b₀, T, rfl⟩ := hS
  refine ⟨(fun p => MvPolynomial.bind₁
    (fun i : Fin n => ∑ j, MvPolynomial.C (b₀.repr (b j) i) * MvPolynomial.X j) p) '' T, ?_⟩
  ext v
  simp only [Set.mem_setOf_eq, Set.mem_image, forall_exists_index, and_imp,
    forall_apply_eq_imp_iff₂]
  refine forall₂_congr fun p _ => ?_
  have h1 : ∀ i, b₀.repr v i = ∑ j, b.repr v j * b₀.repr (b j) i := by
    intro i
    have := congrArg (fun w => b₀.repr w i) (b.sum_repr v)
    simp only [map_sum, Finsupp.coe_finset_sum, Finset.sum_apply, map_smul,
      Finsupp.smul_apply, smul_eq_mul] at this
    exact this.symm
  have h2 : MvPolynomial.eval (fun i => b.repr v i)
      (MvPolynomial.bind₁ (fun i : Fin n => ∑ j, MvPolynomial.C (b₀.repr (b j) i) *
        MvPolynomial.X j) p) = MvPolynomial.eval (fun i => b₀.repr v i) p := by
    have := MvPolynomial.aeval_bind₁ (R := k) (S := k) (fun i => b.repr v i)
      (fun i : Fin n => ∑ j, MvPolynomial.C (b₀.repr (b j) i) * MvPolynomial.X j) p
    have hf : (fun i : Fin n => MvPolynomial.aeval (fun i => b.repr v i)
        (∑ j, MvPolynomial.C (b₀.repr (b j) i) * MvPolynomial.X j)) = fun i => b₀.repr v i := by
      ext i
      simp [h1, mul_comm]
    rw [hf] at this
    exact this
  rw [h2]

/-- A nonzero polynomial does not vanish at every point (over an infinite field). -/
theorem exists_eval_ne_zero [Infinite k] {ι : Type*} [Fintype ι] (b : Basis ι k V)
    {p : MvPolynomial ι k} (hp : p ≠ 0) :
    ∃ v : V, MvPolynomial.eval (fun i => b.repr v i) p ≠ 0 := by
  by_contra h
  push Not at h
  apply hp
  refine MvPolynomial.funext fun x => ?_
  have := h (b.equivFun.symm x)
  have hx : (fun i => b.repr (b.equivFun.symm x) i) = x := by
    ext i; exact congrFun (b.equivFun.apply_symm_apply x) i
  rw [hx] at this
  simpa using this

section Open

variable [Infinite k] [FiniteDimensional k V]

/-- Nonempty Zariski-open subsets of a finite-dimensional space over an infinite field pairwise
meet (KLOS Z1(b)). -/
theorem IsZariskiOpen.inter_nonempty {U₁ U₂ : Set V} (h₁ : IsZariskiOpen (k := k) U₁)
    (h₂ : IsZariskiOpen (k := k) U₂) (n₁ : U₁.Nonempty) (n₂ : U₂.Nonempty) :
    (U₁ ∩ U₂).Nonempty := by
  let b := Module.finBasis k V
  obtain ⟨T₁, hT₁⟩ := IsZariskiClosed.exists_basis h₁ b
  obtain ⟨T₂, hT₂⟩ := IsZariskiClosed.exists_basis h₂ b
  obtain ⟨u₁, hu₁⟩ := n₁
  obtain ⟨u₂, hu₂⟩ := n₂
  have e₁ : u₁ ∉ U₁ᶜ := fun h => h hu₁
  have e₂ : u₂ ∉ U₂ᶜ := fun h => h hu₂
  rw [hT₁] at e₁
  rw [hT₂] at e₂
  simp only [Set.mem_setOf_eq, not_forall] at e₁ e₂
  obtain ⟨p₁, hp₁, hne₁⟩ := e₁
  obtain ⟨p₂, hp₂, hne₂⟩ := e₂
  have z₁ : p₁ ≠ 0 := fun h => hne₁ (by simp [h])
  have z₂ : p₂ ≠ 0 := fun h => hne₂ (by simp [h])
  obtain ⟨v, hv⟩ := exists_eval_ne_zero b (mul_ne_zero z₁ z₂)
  rw [map_mul] at hv
  refine ⟨v, ?_, ?_⟩
  · by_contra h
    have : v ∈ U₁ᶜ := h
    rw [hT₁] at this
    exact left_ne_zero_of_mul hv (this p₁ hp₁)
  · by_contra h
    have : v ∈ U₂ᶜ := h
    rw [hT₂] at this
    exact right_ne_zero_of_mul hv (this p₂ hp₂)

/-- Nonempty Zariski-open subsets are Zariski dense. -/
theorem IsZariskiOpen.isZariskiDense {U : Set V} (h : IsZariskiOpen (k := k) U) (n : U.Nonempty) :
    IsZariskiDense (k := k) U := by
  intro T hT hUT
  by_contra hne
  obtain ⟨w, hw⟩ : ∃ w, w ∉ T := by
    by_contra h'
    push Not at h'
    exact hne (Set.eq_univ_of_forall h')
  have hTc : IsZariskiOpen (k := k) Tᶜ := by
    unfold IsZariskiOpen; rwa [compl_compl]
  obtain ⟨x, hxU, hxT⟩ := IsZariskiOpen.inter_nonempty h hTc n ⟨w, hw⟩
  exact hxT (hUT hxU)

end Open

end Dense

section Twist

variable {k k' : Type*} [Field k] [Field k'] {V : Type*} [AddCommGroup V] [Module k V]

theorem sigma_eval_map_symm (σ : k ≃+* k') {ι : Type*} (x : ι → k) (p : MvPolynomial ι k') :
    σ (MvPolynomial.eval x (MvPolynomial.map (σ.symm : k' →+* k) p)) =
      MvPolynomial.eval (fun i => σ (x i)) p := by
  rw [MvPolynomial.eval_map]
  have h := MvPolynomial.hom_eval₂ p (σ.symm : k' →+* k) (σ : k →+* k') x
  refine h.trans ?_
  show MvPolynomial.eval₂ _ _ p = MvPolynomial.eval₂ _ _ p
  congr 1
  ext a
  simp

/-- A polynomial in the `σ`-twisted coordinates that vanishes on a Zariski-dense set is zero
(KLOS Z1(a)). -/
theorem IsZariskiDense.eq_zero_of_eval [Infinite k] (σ : k ≃+* k') {ι : Type*} [Fintype ι]
    (b : Basis ι k V) {S : Set V} (hS : IsZariskiDense (k := k) S) (p : MvPolynomial ι k')
    (h : ∀ v ∈ S, MvPolynomial.eval (fun i => σ (b.repr v i)) p = 0) : p = 0 := by
  haveI : Infinite k' := Infinite.of_injective σ σ.injective
  set q := MvPolynomial.map (σ.symm : k' →+* k) p with hq
  have hcl := isZariskiClosed_of_basis b {q}
  have hsub : S ⊆ {v : V | ∀ p' ∈ ({q} : Set (MvPolynomial ι k)),
      MvPolynomial.eval (fun i => b.repr v i) p' = 0} := by
    intro v hv p' hp'
    rw [Set.mem_singleton_iff] at hp'
    subst hp'
    apply σ.injective
    rw [sigma_eval_map_symm, map_zero]
    exact h v hv
  have huniv := hS _ hcl hsub
  refine MvPolynomial.funext fun y => ?_
  have hy : MvPolynomial.eval (fun i => σ.symm (y i)) q = 0 := by
    have hmem : b.equivFun.symm (fun i => σ.symm (y i)) ∈ {v : V | ∀ p' ∈ ({q} : Set (MvPolynomial ι k)),
      MvPolynomial.eval (fun i => b.repr v i) p' = 0} := by rw [huniv]; trivial
    have h2 := hmem q rfl
    have hx : (fun i => b.repr (b.equivFun.symm (fun i => σ.symm (y i))) i) =
        fun i => σ.symm (y i) := by
      ext i; exact congrFun (b.equivFun.apply_symm_apply _) i
    rwa [hx] at h2
  have := sigma_eval_map_symm σ (fun i => σ.symm (y i)) p
  simp only [RingEquiv.apply_symm_apply] at this
  rw [← this, hy]; simp

/-- The image of a Zariski-dense set under a bijective `σ`-semilinear map is Zariski dense
(KLOS Z1(a)). -/
theorem IsZariskiDense.image_of_bijective {V' : Type*} [AddCommGroup V'] [Module k' V']
    (σ : k ≃+* k') (f : V →ₛₗ[(σ : k →+* k')] V') (hf : Function.Bijective f) {S : Set V}
    (hS : IsZariskiDense (k := k) S) : IsZariskiDense (k := k') (f '' S) := by
  classical
  intro T hT hST
  obtain ⟨n, b', T', rfl⟩ := hT
  let e := Equiv.ofBijective f hf
  -- the basis of `V` pulled back along `f`
  have hli : LinearIndependent k (fun i : Fin n => e.symm (b' i)) := by
    rw [linearIndependent_iff']
    intro s g hg i hi
    have h1 := congrArg f hg
    simp only [map_sum, map_smulₛₗ, map_zero] at h1
    have h2 : ∀ i, f (e.symm (b' i)) = b' i := fun i => e.apply_symm_apply _
    simp only [h2] at h1
    have := (linearIndependent_iff'.1 b'.linearIndependent) s (fun i => σ (g i)) h1 i hi
    exact σ.injective (by simpa using this)
  have hsp : ⊤ ≤ Submodule.span k (Set.range fun i : Fin n => e.symm (b' i)) := by
    intro v _
    have h2 : ∀ i, f (e.symm (b' i)) = b' i := fun i => e.apply_symm_apply _
    have : v = ∑ i, σ.symm (b'.repr (f v) i) • e.symm (b' i) := by
      apply hf.1
      simp only [map_sum, map_smulₛₗ, h2, RingHom.coe_coe, RingEquiv.apply_symm_apply]
      exact (b'.sum_repr _).symm
    rw [this]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  let b := Basis.mk hli hsp
  have hb : ∀ v i, b.repr v i = σ.symm (b'.repr (f v) i) := by
    intro v i
    have : v = ∑ i, σ.symm (b'.repr (f v) i) • b i := by
      have h2 : ∀ i, b i = e.symm (b' i) := fun i => by simp [b]
      simp only [h2]
      apply hf.1
      have h2' : ∀ i, f (e.symm (b' i)) = b' i := fun i => e.apply_symm_apply _
      simp only [map_sum, map_smulₛₗ, h2', RingHom.coe_coe, RingEquiv.apply_symm_apply]
      exact (b'.sum_repr _).symm
    conv_lhs => rw [this]
    rw [Basis.repr_sum_self]
  have hpre : f ⁻¹' {w : V' | ∀ p ∈ T', MvPolynomial.eval (fun i => b'.repr w i) p = 0} =
      {v : V | ∀ p ∈ (MvPolynomial.map (σ.symm : k' →+* k) '' T'),
        MvPolynomial.eval (fun i => b.repr v i) p = 0} := by
    ext v
    simp only [Set.mem_preimage, Set.mem_setOf_eq, Set.mem_image, forall_exists_index, and_imp,
      forall_apply_eq_imp_iff₂]
    refine forall₂_congr fun p _ => ?_
    have : MvPolynomial.eval (fun i => b'.repr (f v) i) p =
        σ (MvPolynomial.eval (fun i => b.repr v i) (MvPolynomial.map (σ.symm : k' →+* k) p)) := by
      rw [sigma_eval_map_symm]
      have hh : (fun i => b'.repr (f v) i) = fun i => σ (b.repr v i) := by
        ext i; simp [hb]
      rw [hh]
    rw [this]
    simp
  have hcl := isZariskiClosed_of_basis b (MvPolynomial.map (σ.symm : k' →+* k) '' T')
  rw [← hpre] at hcl
  have hsub : S ⊆ f ⁻¹' {w : V' | ∀ p ∈ T', MvPolynomial.eval (fun i => b'.repr w i) p = 0} :=
    fun v hv => hST ⟨v, hv, rfl⟩
  have := hS _ hcl hsub
  refine Set.eq_univ_of_forall fun w => ?_
  obtain ⟨v, rfl⟩ := hf.2 w
  have : v ∈ f ⁻¹' {w : V' | ∀ p ∈ T', MvPolynomial.eval (fun i => b'.repr w i) p = 0} := by
    rw [‹f ⁻¹' _ = Set.univ›]; trivial
  exact this

end Twist

section Additive

/-- Two additive maps on an infinite group that agree off a finite set are equal (the additivity
trick of KLOS 4.2.6). -/
theorem addHom_eq_of_finite_ne {A M : Type*} [AddCommGroup A] [Infinite A] [AddGroup M]
    (f g : A →+ M) (h : {a | f a ≠ g a}.Finite) : f = g := by
  ext a
  have hfin : ({t | f t ≠ g t} ∪ {t | f (a - t) ≠ g (a - t)}).Finite := by
    refine h.union ?_
    have : {t | f (a - t) ≠ g (a - t)} = (fun t => a - t) ⁻¹' {t | f t ≠ g t} := rfl
    rw [this]
    exact h.preimage (fun x _ y _ hxy => by simpa using hxy)
  obtain ⟨t, ht⟩ := hfin.infinite_compl.nonempty
  simp only [Set.mem_compl_iff, Set.mem_union, Set.mem_setOf_eq, not_or, not_not] at ht
  have e : t + (a - t) = a := by abel
  calc f a = f t + f (a - t) := by rw [← map_add, e]
    _ = g t + g (a - t) := by rw [ht.1, ht.2]
    _ = g a := by rw [← map_add, e]

/-- Two ring homomorphisms from an infinite field that agree off a finite set are equal. -/
theorem ringHom_eq_of_finite_ne {k k' : Type*} [Field k] [Infinite k] [Ring k']
    (f g : k →+* k') (h : {a | f a ≠ g a}.Finite) : f = g := by
  have : (f : k →+ k') = (g : k →+ k') :=
    addHom_eq_of_finite_ne (A := k) (M := k') _ _ h
  exact RingHom.ext fun a => DFunLike.congr_fun this a

end Additive

/-- A vector space over an infinite field is not a finite union of proper subspaces (KLOS Z1(d)). -/
theorem exists_notMem_of_ne_top {k V : Type*} [Field k] [Infinite k] [AddCommGroup V] [Module k V]
    {ι : Type*} [Finite ι] (p : ι → Submodule k V) (h : ∀ i, p i ≠ ⊤) :
    ∃ v : V, ∀ i, v ∉ p i := by
  by_contra hc
  push Not at hc
  obtain ⟨i, hi⟩ := Subspace.exists_eq_top_of_iUnion_eq_univ (k := k) (p := p)
    (Set.eq_univ_of_forall fun v => Set.mem_iUnion.2 (hc v))
  exact h i hi

end KLOS

end
