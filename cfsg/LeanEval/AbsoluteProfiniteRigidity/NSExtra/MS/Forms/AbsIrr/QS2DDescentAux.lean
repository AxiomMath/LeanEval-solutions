module

public import Mathlib

/-! # Descent to the trace field: the `K`-form of a spanning multiplicative set of `2 × 2` matrices

Auxiliary linear algebra for `QS2DDescent.lean` (`exists_conj_mem_sl2Sub`), which is step 1 of the
Dickson classification `qs_two_dim_dickson` (node 11 of `BLUEPRINT-AbsIrr.md`, case B5 with `m = 2`).

Let `F` be a finite field, `K ≤ F` a subfield and `P ⊆ M_2(F)` a multiplicative set containing `1`,
spanning `M_2(F)` over `F`, with all traces in `K`.  Non-degeneracy of the trace form shows that the
`K`-span `A` of `P` is a `K`-form of `M_2(F)` (`coords_mem_of_trace`, `linearIndependent_of_kform`,
`span_mul_mem`).  By (little) Wedderburn `A` is not a division ring, so it contains a nonzero
singular matrix (`exists_singular_in_span`), which has rank one (`rank_one_range`).  Then `W = A u`
is a `K`-form of `F²` stable under `P` (`exists_kform_subspace`), and a `K`-basis of `W` conjugates
`P` into `M_2(K)`.

## Main results

* `kform_conj` : such a set `P` is conjugate into `M_2(K)` (the descent statement).
* `exists_basis_in_span`, `coords_mem_of_trace`, `exists_kform_subspace` : the intermediate steps.

## References

* Wedderburn's little theorem (a finite division ring is commutative).
* Huppert, *Endliche Gruppen I*, II.8 (subgroups of `SL_2(q)`); Dickson, *Linear groups* (1901).
-/

@[expose] public section

namespace NikolovSegal.MS.Forms.AbsIrr

open Matrix

variable {F : Type} [Field F] [Finite F] (K : Subfield F)

/-- A spanning multiplicative set `P` of `M_2(F)` contains an `F`-basis of `M_2(F)`. -/
theorem exists_basis_in_span (P : Set (Matrix (Fin 2) (Fin 2) F))
    (hspan : Submodule.span F P = ⊤) :
    ∃ (ι : Type) (_ : Fintype ι) (b : Module.Basis ι F (Matrix (Fin 2) (Fin 2) F)),
      ∀ i, b i ∈ P := by
  obtain ⟨s, hs, hsp, hli⟩ := exists_linearIndependent F P
  haveI : Finite s := Subtype.finite
  refine ⟨s, Fintype.ofFinite _, Module.Basis.mk hli ?_, fun i => ?_⟩
  · rw [Subtype.range_coe, hsp, hspan]
  · simpa using hs i.2

/-- Coordinates in a basis of `M_2(F)` lying in a trace-closed multiplicative set `P` are in `K`
for elements of the `K`-span of `P` (non-degeneracy of the trace form). -/
theorem coords_mem_of_trace (P : Set (Matrix (Fin 2) (Fin 2) F))
    (hmul : ∀ x ∈ P, ∀ y ∈ P, x * y ∈ P) (htr : ∀ x ∈ P, x.trace ∈ K)
    {ι : Type} [Fintype ι] (b : Module.Basis ι F (Matrix (Fin 2) (Fin 2) F)) (hb : ∀ i, b i ∈ P) :
    ∀ x ∈ Submodule.span K P, ∀ i, b.repr x i ∈ K := by
  classical
  let G : Matrix ι ι F := fun i j => (b i * b j).trace
  have hGK : ∀ i j, G i j ∈ K := fun i j => htr _ (hmul _ (hb i) _ (hb j))
  have hxK : ∀ x ∈ Submodule.span K P, ∀ j, (x * b j).trace ∈ K := by
    intro x hx j
    induction hx using Submodule.span_induction with
    | mem x hx => exact htr _ (hmul _ hx _ (hb j))
    | zero => simp
    | add x y _ _ hx hy => rw [add_mul, trace_add]; exact K.add_mem hx hy
    | smul k x _ hx =>
      rw [← algebraMap_smul F k x, smul_mul_assoc, trace_smul, smul_eq_mul]
      exact K.mul_mem k.2 hx
  -- trace of `x` against the basis
  have hrepr : ∀ x j, (x * b j).trace = (b.repr x ᵥ* G) j := by
    intro x j
    conv_lhs => rw [← b.sum_repr x]
    simp only [Finset.sum_mul, trace_sum, smul_mul_assoc, trace_smul, smul_eq_mul, vecMul, dotProduct, G]
  have hdet : G.det ≠ 0 := by
    intro h0
    obtain ⟨v, hv0, hv⟩ := Matrix.exists_vecMul_eq_zero_iff.2 h0
    set x := b.equivFun.symm v with hxdef
    have hxr : ⇑(b.repr x) = v := by
      rw [hxdef, Module.Basis.equivFun_symm_apply]; exact b.repr_sum_self v
    have hx0 : x ≠ 0 := by
      intro h; apply hv0; rw [← hxr, h]; simp
    have hxb : ∀ j, (x * b j).trace = 0 := fun j => by rw [hrepr, hxr, hv]; rfl
    have hxy : ∀ y, (x * y).trace = 0 := by
      intro y
      conv_lhs => rw [← b.sum_repr y]
      simp only [Finset.mul_sum, trace_sum, mul_smul_comm, trace_smul, hxb, smul_zero,
        Finset.sum_const_zero]
    apply hx0
    ext i j
    have := hxy (Matrix.single j i 1)
    fin_cases i <;> fin_cases j <;>
      simpa [Matrix.trace, Matrix.mul_apply, Matrix.single_apply, Fin.sum_univ_two] using this
  intro x hx
  let GK : Matrix ι ι K := fun i j => ⟨G i j, hGK i j⟩
  have hGKmap : (algebraMap K F).mapMatrix GK = G := by ext i j; rfl
  have hdetK : GK.det ≠ 0 := by
    intro h; apply hdet; rw [← hGKmap, ← RingHom.map_det, h, map_zero]
  let dK : ι → K := fun j => ⟨(x * b j).trace, hxK x hx j⟩
  let c' : ι → K := dK ᵥ* GK⁻¹
  have hcd : c' ᵥ* GK = dK := by
    simp only [c', Matrix.vecMul_vecMul, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hdetK),
      Matrix.vecMul_one]
  have hc' : (fun i => algebraMap K F (c' i)) ᵥ* G = b.repr x ᵥ* G := by
    funext j
    rw [← hrepr]
    have h1 := congrArg (fun v => algebraMap K F (v j)) hcd
    simp only [vecMul, dotProduct, map_sum, map_mul] at h1
    exact h1
  have h0 : ((fun i => algebraMap K F (c' i)) - ⇑(b.repr x)) ᵥ* G = 0 := by
    rw [Matrix.sub_vecMul, hc', sub_self]
  have h1 := Matrix.eq_zero_of_vecMul_eq_zero hdet h0
  intro i
  have h2 := congrFun h1 i
  simp only [Pi.sub_apply, Pi.zero_apply] at h2
  have h3 : b.repr x i = algebraMap K F (c' i) := (sub_eq_zero.1 h2).symm
  rw [h3]
  exact (c' i).2

/-- `K`-linearly independent elements of the `K`-span of `P` are `F`-linearly independent. -/
theorem linearIndependent_of_kform (P : Set (Matrix (Fin 2) (Fin 2) F))
    (hmul : ∀ x ∈ P, ∀ y ∈ P, x * y ∈ P) (hspan : Submodule.span F P = ⊤)
    (htr : ∀ x ∈ P, x.trace ∈ K) {κ : Type} (x : κ → Matrix (Fin 2) (Fin 2) F)
    (hx : ∀ k, x k ∈ Submodule.span K P) (hind : LinearIndependent K x) :
    LinearIndependent F x := by
  classical
  obtain ⟨ι, _, b, hb⟩ := exists_basis_in_span P hspan
  have hco := coords_mem_of_trace K P hmul htr b hb
  let c : κ → ι → K := fun k j => ⟨b.repr (x k) j, hco _ (hx k) j⟩
  have hcind : LinearIndependent K c := by
    rw [linearIndependent_iff']
    intro s g hg k hk
    refine (linearIndependent_iff'.1 hind s g ?_) k hk
    apply b.repr.injective
    ext j
    have := congrFun hg j
    have h2 := congrArg (algebraMap K F) this
    have key : ∀ k, b.repr (g k • x k) j = algebraMap K F (g k) * algebraMap K F (c k j) := by
      intro k
      rw [← algebraMap_smul F (g k) (x k), map_smul, Finsupp.smul_apply, smul_eq_mul]; rfl
    rw [map_sum, Finsupp.finset_sum_apply]
    simp only [key, Finsupp.coe_zero, Pi.zero_apply]
    simpa [map_sum, vecMul, dotProduct] using h2
  have hF : LinearIndependent F (fun k => algebraMap K F ∘ c k) :=
    (linearIndependent_algebraMap_comp_iff).2 hcind
  have hF' : LinearIndependent F (fun k => b.equivFun (x k)) := by
    convert hF using 1
    funext k j
    rfl
  have := hF'.map' b.equivFun.symm.toLinearMap (LinearEquiv.ker _)
  convert this using 1
  ext k
  simp

/-- The `K`-span of a multiplicative set containing `1` is closed under multiplication. -/
theorem span_mul_mem (P : Set (Matrix (Fin 2) (Fin 2) F)) (hmul : ∀ x ∈ P, ∀ y ∈ P, x * y ∈ P) :
    ∀ x ∈ Submodule.span K P, ∀ y ∈ Submodule.span K P, x * y ∈ Submodule.span K P := by
  intro x hx y hy
  induction hx using Submodule.span_induction with
  | mem x hx =>
    induction hy using Submodule.span_induction with
    | mem y hy => exact Submodule.subset_span (hmul _ hx _ hy)
    | zero => simp
    | add y z _ _ hy hz => rw [mul_add]; exact add_mem hy hz
    | smul k y _ hy => rw [mul_smul_comm]; exact Submodule.smul_mem _ _ hy
  | zero => simp
  | add x z _ _ hx hz => rw [add_mul]; exact add_mem hx hz
  | smul k x _ hx => rw [smul_mul_assoc]; exact Submodule.smul_mem _ _ hx

/-- A set of matrices spanning `M_2(F)` is not commutative. -/
theorem not_comm_of_span_top (P : Set (Matrix (Fin 2) (Fin 2) F))
    (hspan : Submodule.span F P = ⊤) : ∃ x ∈ P, ∃ y ∈ P, x * y ≠ y * x := by
  by_contra hcon
  push Not at hcon
  have h1 : ∀ m ∈ Submodule.span F P, ∀ y ∈ P, m * y = y * m := by
    intro m hm y hy
    induction hm using Submodule.span_induction with
    | mem x hx => exact hcon x hx y hy
    | zero => simp
    | add x z _ _ hx hz => rw [add_mul, mul_add, hx, hz]
    | smul k x _ hx => rw [smul_mul_assoc, mul_smul_comm, hx]
  have h2 : ∀ m ∈ Submodule.span F P, ∀ n ∈ Submodule.span F P, m * n = n * m := by
    intro m hm n hn
    induction hn using Submodule.span_induction with
    | mem y hy => exact h1 m hm y hy
    | zero => simp
    | add x z _ _ hx hz => rw [mul_add, add_mul, hx, hz]
    | smul k x _ hx => rw [mul_smul_comm, smul_mul_assoc, hx]
  rw [hspan] at h2
  have := h2 (Matrix.single 0 0 1) trivial (Matrix.single 0 1 1) trivial
  have h3 := congrFun (congrFun this 0) 1
  simp [Matrix.mul_apply, Matrix.single_apply, Fin.sum_univ_two] at h3

/-- The `K`-span of `P` contains a nonzero singular matrix (Wedderburn). -/
theorem exists_singular_in_span (P : Set (Matrix (Fin 2) (Fin 2) F)) (h1 : (1 : Matrix (Fin 2) (Fin 2) F) ∈ P)
    (hmul : ∀ x ∈ P, ∀ y ∈ P, x * y ∈ P) (hspan : Submodule.span F P = ⊤) :
    ∃ a ∈ Submodule.span K P, a ≠ 0 ∧ a.det = 0 := by
  classical
  by_contra hcon
  push Not at hcon
  let AS : Subalgebra K (Matrix (Fin 2) (Fin 2) F) :=
    Submodule.toSubalgebra (Submodule.span K P) (Submodule.subset_span h1)
      (fun x y hx hy => span_mul_mem K P hmul x hx y hy)
  haveI : NoZeroDivisors AS := by
    refine ⟨fun {x y} hxy => ?_⟩
    by_cases hx : x = 0
    · exact Or.inl hx
    · right
      have hxm : (x : Matrix (Fin 2) (Fin 2) F) ≠ 0 := fun h => hx (Subtype.ext h)
      have hdet : (x : Matrix (Fin 2) (Fin 2) F).det ≠ 0 := fun h => hcon _ x.2 hxm h
      have hu : IsUnit (x : Matrix (Fin 2) (Fin 2) F) := (Matrix.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 hdet)
      apply Subtype.ext
      have := congrArg (fun z : AS => (z : Matrix (Fin 2) (Fin 2) F)) hxy
      simp only [Subalgebra.coe_mul, Subalgebra.coe_zero] at this
      exact hu.mul_right_eq_zero.1 this
  haveI : IsDomain AS := NoZeroDivisors.to_isDomain AS
  haveI : Finite AS := inferInstance
  have hfield : IsField AS := Finite.isDomain_to_isField AS
  obtain ⟨x, hx, y, hy, hne⟩ := not_comm_of_span_top P hspan
  apply hne
  have := hfield.mul_comm ⟨x, Submodule.subset_span hx⟩ ⟨y, Submodule.subset_span hy⟩
  exact congrArg (fun z : AS => (z : Matrix (Fin 2) (Fin 2) F)) this

/-- A nonzero singular `2 × 2` matrix has rank one: its image is spanned by `a e` for any `e` with
`a e ≠ 0`. -/
theorem rank_one_range (a : Matrix (Fin 2) (Fin 2) F) (hdet : a.det = 0) (e : Fin 2 → F)
    (he : a *ᵥ e ≠ 0) (v : Fin 2 → F) : ∃ c : F, a *ᵥ v = c • (a *ᵥ e) := by
  classical
  obtain ⟨z, hz0, haz⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hdet
  have hind : LinearIndependent F ![e, z] := by
    rw [LinearIndependent.pair_iff]
    intro s t hst
    have h1 := congrArg (fun w => a *ᵥ w) hst
    simp only [Matrix.mulVec_add, Matrix.mulVec_smul, haz, smul_zero, add_zero, mulVec_zero] at h1
    have hs : s = 0 := by
      by_contra hs
      exact he (by
        have := smul_eq_zero.1 h1
        rcases this with h | h
        · exact absurd h hs
        · exact h)
    subst hs
    simp only [zero_smul, zero_add] at hst
    exact ⟨rfl, (smul_eq_zero.1 hst).resolve_right hz0⟩
  have hspan : Submodule.span F (Set.range ![e, z]) = ⊤ := by
    apply hind.span_eq_top_of_card_eq_finrank'
    simp
  have hv : v ∈ Submodule.span F (Set.range ![e, z]) := by rw [hspan]; trivial
  rw [Submodule.mem_span_range_iff_exists_fun] at hv
  obtain ⟨c, hc⟩ := hv
  refine ⟨c 0, ?_⟩
  rw [← hc]
  simp [Fin.sum_univ_two, Matrix.mulVec_add, Matrix.mulVec_smul, haz]

/-- The `F`-linear map `m ↦ m z` on `M_2(F)`. -/
def mulVecRight (z : Fin 2 → F) : Matrix (Fin 2) (Fin 2) F →ₗ[F] (Fin 2 → F) where
  toFun m := m *ᵥ z
  map_add' m n := Matrix.add_mulVec m n z
  map_smul' c m := by simp [Matrix.smul_mulVec]

/-- The matrices killing a nonzero vector `z` form a subspace of dimension at most `2`. -/
theorem finrank_ker_mulVecRight_le (z : Fin 2 → F) (hz : z ≠ 0) :
    Module.finrank F (LinearMap.ker (mulVecRight z)) ≤ 2 := by
  classical
  obtain ⟨i, hi⟩ : ∃ i, z i ≠ 0 := by
    by_contra h; push Not at h; exact hz (funext h)
  have hsurj : Function.Surjective (mulVecRight z) := by
    intro y
    refine ⟨Matrix.of fun r s => if s = i then y r / z i else 0, ?_⟩
    ext r
    simp only [mulVecRight, LinearMap.coe_mk, AddHom.coe_mk, Matrix.mulVec, dotProduct,
      Matrix.of_apply, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    exact div_mul_cancel₀ _ hi
  have := LinearMap.finrank_range_add_finrank_ker (mulVecRight z)
  rw [LinearMap.range_eq_top.2 hsurj, finrank_top, Module.finrank_matrix] at this
  simp at this
  omega

/-- A `K`-submodule `S` of the `K`-span of `P` lying in an `F`-subspace `R` has `K`-dimension at
most the `F`-dimension of `R`. -/
theorem finrank_le_of_kform (P : Set (Matrix (Fin 2) (Fin 2) F))
    (hmul : ∀ x ∈ P, ∀ y ∈ P, x * y ∈ P) (hspan : Submodule.span F P = ⊤)
    (htr : ∀ x ∈ P, x.trace ∈ K) (S : Submodule K (Matrix (Fin 2) (Fin 2) F))
    (hSA : S ≤ Submodule.span K P) (R : Submodule F (Matrix (Fin 2) (Fin 2) F))
    (hSR : ∀ x ∈ S, x ∈ R) : Module.finrank K S ≤ Module.finrank F R := by
  classical
  let bS := Module.finBasis K S
  let y : Fin (Module.finrank K S) → Matrix (Fin 2) (Fin 2) F := fun i => (bS i : _)
  have hyK : LinearIndependent K y := bS.linearIndependent.map' S.subtype (Submodule.ker_subtype S)
  have hyF : LinearIndependent F y :=
    linearIndependent_of_kform K P hmul hspan htr y (fun i => hSA (bS i).2) hyK
  let y' : Fin (Module.finrank K S) → R := fun i => ⟨y i, hSR _ (bS i).2⟩
  have : LinearIndependent F y' := LinearIndependent.of_comp R.subtype hyF
  simpa using this.fintype_card_le_finrank

/-- The `K`-form `W = A u` of `F²`: it has `K`-dimension `2` and spans `F²` over `F`. -/
theorem exists_kform_subspace (P : Set (Matrix (Fin 2) (Fin 2) F)) (h1 : (1 : Matrix (Fin 2) (Fin 2) F) ∈ P)
    (hmul : ∀ x ∈ P, ∀ y ∈ P, x * y ∈ P) (hspan : Submodule.span F P = ⊤)
    (htr : ∀ x ∈ P, x.trace ∈ K) :
    ∃ W : Submodule K (Fin 2 → F), Module.finrank K W ≤ 2 ∧ Submodule.span F (W : Set (Fin 2 → F)) = ⊤ ∧
      ∀ x ∈ P, ∀ w ∈ W, x *ᵥ w ∈ W := by
  classical
  set A := Submodule.span K P with hA
  have hAmul := span_mul_mem K P hmul
  obtain ⟨a, haA, ha0, hadet⟩ := exists_singular_in_span K P h1 hmul hspan
  obtain ⟨z, hz0, haz⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hadet
  obtain ⟨e, he⟩ : ∃ e, a *ᵥ e ≠ 0 := by
    by_contra h
    push Not at h
    apply ha0
    ext i j
    have := congrFun (h (Pi.single j 1)) i
    simpa using this
  set u := a *ᵥ e with hu
  have hrank := rank_one_range a hadet e he
  let Lu : Matrix (Fin 2) (Fin 2) F →ₗ[K] (Fin 2 → F) :=
    { toFun := fun x => x *ᵥ u
      map_add' := fun x y => Matrix.add_mulVec x y u
      map_smul' := fun k x => by
        show (k • x) *ᵥ u = k • (x *ᵥ u)
        rw [← algebraMap_smul F k x, Matrix.smul_mulVec, algebraMap_smul] }
  let La : Matrix (Fin 2) (Fin 2) F →ₗ[K] Matrix (Fin 2) (Fin 2) F := LinearMap.mulRight K a
  have hker : ∀ x : Matrix (Fin 2) (Fin 2) F, x * a = 0 ↔ x *ᵥ u = 0 := by
    intro x
    constructor
    · intro h
      rw [hu, Matrix.mulVec_mulVec, h, Matrix.zero_mulVec]
    · intro h
      ext i j
      obtain ⟨c, hc⟩ := hrank (Pi.single j 1)
      have := congrFun (show (x * a) *ᵥ (Pi.single j 1) = 0 by
        rw [← Matrix.mulVec_mulVec, hc, Matrix.mulVec_smul, h, smul_zero]) i
      simpa using this
  haveI : Module.Finite K (Matrix (Fin 2) (Fin 2) F) := Module.Finite.of_finite
  let ψ : A →ₗ[K] (Fin 2 → F) := Lu.domRestrict A
  let ψ' : A →ₗ[K] Matrix (Fin 2) (Fin 2) F := La.domRestrict A
  have hkerEq : LinearMap.ker ψ = LinearMap.ker ψ' := by
    ext x
    simp only [LinearMap.mem_ker, ψ, ψ', LinearMap.domRestrict_apply]
    exact (hker x).symm
  have h1' := LinearMap.finrank_range_add_finrank_ker ψ
  have h2' := LinearMap.finrank_range_add_finrank_ker ψ'
  rw [hkerEq] at h1'
  have hSA : LinearMap.range ψ' ≤ A := by
    rintro _ ⟨x, rfl⟩
    exact hAmul _ x.2 a haA
  have hS : Module.finrank K (LinearMap.range ψ') ≤ 2 := by
    calc Module.finrank K (LinearMap.range ψ')
        ≤ Module.finrank F (LinearMap.ker (mulVecRight z)) :=
          finrank_le_of_kform K P hmul hspan htr (LinearMap.range ψ') hSA _ (by
            rintro _ ⟨x, rfl⟩
            show ((x : Matrix (Fin 2) (Fin 2) F) * a) *ᵥ z = 0
            rw [← Matrix.mulVec_mulVec, haz, Matrix.mulVec_zero])
      _ ≤ 2 := finrank_ker_mulVecRight_le z hz0
  refine ⟨LinearMap.range ψ, by omega, ?_, ?_⟩
  · rw [eq_top_iff]
    intro y _
    obtain ⟨m, hm⟩ : ∃ m : Matrix (Fin 2) (Fin 2) F, m *ᵥ u = y := by
      obtain ⟨i, hi⟩ : ∃ i, u i ≠ 0 := by
        by_contra h; push Not at h; exact he (funext h)
      refine ⟨Matrix.of fun r s => if s = i then y r / u i else 0, ?_⟩
      ext r
      simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, ite_mul, zero_mul,
        Finset.sum_ite_eq', Finset.mem_univ, if_true]
      exact div_mul_cancel₀ _ hi
    have hmP : m ∈ Submodule.span F P := by rw [hspan]; trivial
    rw [← hm]
    clear hm
    induction hmP using Submodule.span_induction with
    | mem x hx =>
      exact Submodule.subset_span ⟨⟨x, Submodule.subset_span hx⟩, rfl⟩
    | zero => simp
    | add x y _ _ hx hy => rw [Matrix.add_mulVec]; exact add_mem hx hy
    | smul c x _ hx => rw [Matrix.smul_mulVec]; exact Submodule.smul_mem _ _ hx
  · rintro x hx _ ⟨m, rfl⟩
    refine ⟨⟨x * m, hAmul _ (Submodule.subset_span hx) _ m.2⟩, ?_⟩
    show (x * (m : Matrix (Fin 2) (Fin 2) F)) *ᵥ u = x *ᵥ ((m : Matrix (Fin 2) (Fin 2) F) *ᵥ u)
    simp only [Matrix.mulVec_mulVec]

/-- Spanning set of `F²` from a `K`-basis of a `K`-form. -/
theorem span_basis_eq_top {ι : Type} [Fintype ι] (W : Submodule K (Fin 2 → F))
    (hW : Submodule.span F (W : Set (Fin 2 → F)) = ⊤) (b : Module.Basis ι K W) :
    Submodule.span F (Set.range fun i => ((b i : W) : Fin 2 → F)) = ⊤ := by
  rw [eq_top_iff, ← hW]
  refine Submodule.span_le.2 (fun w hw => ?_)
  have hw' : (⟨w, hw⟩ : W) = ∑ i, b.repr ⟨w, hw⟩ i • b i := (b.sum_repr _).symm
  have : w = ∑ i, (algebraMap K F (b.repr ⟨w, hw⟩ i)) • ((b i : W) : Fin 2 → F) := by
    have := congrArg (fun y : W => (y : Fin 2 → F)) hw'
    simp only [Submodule.coe_sum, Submodule.coe_smul] at this
    refine this.trans ?_
    simp [algebraMap_smul]
  have hmem : (∑ i, (algebraMap K F (b.repr ⟨w, hw⟩ i)) • ((b i : W) : Fin 2 → F)) ∈
      Submodule.span F (Set.range fun i => ((b i : W) : Fin 2 → F)) :=
    Submodule.sum_mem _ (fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩))
  rw [← this] at hmem
  exact hmem

/-- **Descent.**  If `P` is a multiplicative set of `2 × 2` matrices over a finite field `F`
containing `1`, spanning `M_2(F)`, with traces in a subfield `K`, then `P` is conjugate into
`M_2(K)`. -/
theorem kform_conj (P : Set (Matrix (Fin 2) (Fin 2) F)) (h1 : (1 : Matrix (Fin 2) (Fin 2) F) ∈ P)
    (hmul : ∀ x ∈ P, ∀ y ∈ P, x * y ∈ P) (hspan : Submodule.span F P = ⊤)
    (htr : ∀ x ∈ P, x.trace ∈ K) :
    ∃ g : (Matrix (Fin 2) (Fin 2) F)ˣ, ∀ x ∈ P, ∀ i j,
      ((g : Matrix (Fin 2) (Fin 2) F) * x * ((g⁻¹ : (Matrix (Fin 2) (Fin 2) F)ˣ) :
        Matrix (Fin 2) (Fin 2) F)) i j ∈ K := by
  classical
  obtain ⟨W, hWdim, hWspan, hWstab⟩ := exists_kform_subspace K P h1 hmul hspan htr
  have hge : 2 ≤ Module.finrank K W := by
    let b0 := Module.finBasis K W
    have h := span_basis_eq_top K W hWspan b0
    have := finrank_range_le_card (R := F) (fun i => ((b0 i : W) : Fin 2 → F))
    rw [Set.finrank, h, finrank_top] at this
    simpa using this
  have hn : Module.finrank K W = 2 := le_antisymm hWdim hge
  let bW := Module.finBasisOfFinrankEq K W hn
  let wf : Fin 2 → (Fin 2 → F) := fun i => ((bW i : W) : Fin 2 → F)
  have hwspan : Submodule.span F (Set.range wf) = ⊤ := span_basis_eq_top K W hWspan bW
  have hwind : LinearIndependent F wf :=
    linearIndependent_of_top_le_span_of_card_eq_finrank (le_of_eq hwspan.symm) (by simp)
  let g0 : Matrix (Fin 2) (Fin 2) F := Matrix.of fun r j => wf j r
  have hg0 : IsUnit g0 := by
    rw [← Matrix.linearIndependent_cols_iff_isUnit]
    exact hwind
  obtain ⟨g0u, hg0u⟩ := hg0
  refine ⟨g0u⁻¹, fun x hx i j => ?_⟩
  -- coefficients of `x * wf j` in the basis
  have hcol : ∀ j, x *ᵥ wf j ∈ W := fun j => hWstab x hx _ (bW j).2
  let k : Fin 2 → Fin 2 → K := fun i j => bW.repr ⟨x *ᵥ wf j, hcol j⟩ i
  have hxk : ∀ j, x *ᵥ wf j = ∑ i, (algebraMap K F (k i j)) • wf i := by
    intro j
    have hw' : (⟨x *ᵥ wf j, hcol j⟩ : W) = ∑ i, k i j • bW i := (bW.sum_repr _).symm
    have := congrArg (fun y : W => (y : Fin 2 → F)) hw'
    simp only [Submodule.coe_sum, Submodule.coe_smul] at this
    rw [this]
    simp [algebraMap_smul, wf]
  let km : Matrix (Fin 2) (Fin 2) F := Matrix.of fun i j => algebraMap K F (k i j)
  have hmat : x * g0 = g0 * km := by
    ext r j
    have := congrFun (hxk j) r
    simp only [Matrix.mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at this
    simp only [Matrix.mul_apply, g0, km, Matrix.of_apply]
    rw [this]
    apply Finset.sum_congr rfl
    intro i _
    ring
  have : ((g0u⁻¹ : (Matrix (Fin 2) (Fin 2) F)ˣ) : Matrix (Fin 2) (Fin 2) F) * x *
      (((g0u⁻¹)⁻¹ : (Matrix (Fin 2) (Fin 2) F)ˣ) : Matrix (Fin 2) (Fin 2) F) = km := by
    rw [inv_inv, mul_assoc]
    have hx' : x * (g0u : Matrix (Fin 2) (Fin 2) F) = (g0u : Matrix (Fin 2) (Fin 2) F) * km := by
      rw [hg0u]; exact hmat
    rw [hx', ← mul_assoc, Units.inv_mul, one_mul]
  rw [this]
  exact (k i j).2

end NikolovSegal.MS.Forms.AbsIrr
