module

public import Mathlib
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.ProjectiveGeometry.SemilinearZariski

set_option maxSynthPendingDepth 3

/-!
# Linear algebra for the openness of `NonVertAt`

* `exists_det_ne_zero_of_linearIndependent_cols`: a matrix over a field with linearly independent
  columns has a square `ι × ι` submatrix (rows chosen by `σ`) with nonzero determinant.
-/

@[expose] public noncomputable section

namespace KLOS.NicePencil.GenPos

open Matrix

variable {k : Type*} [Field k] {r : Type*} [Fintype r] {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem exists_det_ne_zero_of_linearIndependent_cols (A : Matrix r ι k)
    (h : LinearIndependent k A.col) : ∃ σ : ι → r, (A.submatrix σ id).det ≠ 0 := by
  classical
  have hrank : A.rank = Fintype.card ι := by
    rw [Matrix.rank_eq_finrank_span_cols, finrank_span_eq_card h]
  have hT : Aᵀ.rank = Fintype.card ι := by rw [Matrix.rank_transpose, hrank]
  rw [Matrix.rank_eq_finrank_span_cols] at hT
  have hrows : Set.range (Aᵀ.col) = Set.range (fun j => A j) := rfl
  rw [hrows] at hT
  obtain ⟨b, hbs, hspan, hbi⟩ := exists_linearIndependent k (Set.range (fun j => A j))
  have hbfin : b.Finite := (Set.finite_range _).subset hbs
  haveI : Fintype b := hbfin.fintype
  have hcard : Fintype.card b = Fintype.card ι := by
    have := finrank_span_eq_card hbi
    rw [Subtype.range_coe, hspan] at this
    rw [← this]; exact hT
  let e : ι ≃ b := Fintype.equivOfCardEq hcard.symm
  have hex : ∀ i, ∃ j, A j = (e i : ι → k) := fun i => by
    obtain ⟨j, hj⟩ := hbs (e i).2
    exact ⟨j, hj⟩
  choose σ hσ using hex
  refine ⟨σ, ?_⟩
  have hli : LinearIndependent k (fun i => (A.submatrix σ id) i) := by
    have : (fun i => (A.submatrix σ id) i) = (fun x : b => (x : ι → k)) ∘ e := by
      funext i; exact hσ i
    rw [this]
    exact hbi.comp _ e.injective
  have := Matrix.linearIndependent_rows_iff_isUnit.1 hli
  rw [Matrix.isUnit_iff_isUnit_det] at this
  exact this.ne_zero

theorem linearIndependent_cols_of_det_submatrix_ne_zero (A : Matrix r ι k) (σ : ι → r)
    (h : (A.submatrix σ id).det ≠ 0) : LinearIndependent k A.col := by
  have h1 := Matrix.linearIndependent_cols_of_det_ne_zero h
  have heq : ⇑(LinearMap.funLeft k k σ) ∘ A.col = (A.submatrix σ id).col := by
    funext i j; rfl
  refine LinearIndependent.of_comp (LinearMap.funLeft k k σ) ?_
  rw [heq]; exact h1

section Poly

variable {W : Type*} [AddCommGroup W] [Module k W] [FiniteDimensional k W]

/-- `g` is given by a polynomial in the coordinates w.r.t. `Module.finBasis`. -/
def IsPolyFn (g : W → k) : Prop :=
  ∃ P : MvPolynomial (Fin (Module.finrank k W)) k,
    ∀ w, MvPolynomial.eval (fun i => (Module.finBasis k W).repr w i) P = g w

theorem IsPolyFn.of_linear (φ : W →ₗ[k] k) : IsPolyFn (k := k) φ := by
  classical
  refine ⟨∑ i, MvPolynomial.C (φ ((Module.finBasis k W) i)) * MvPolynomial.X i, fun v => ?_⟩
  simp only [map_sum, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X]
  have h := congrArg φ ((Module.finBasis k W).sum_repr v)
  simp only [map_sum, map_smul, smul_eq_mul] at h
  simpa [mul_comm] using h

theorem IsPolyFn.det {ι : Type*} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι (W → k))
    (hM : ∀ i j, IsPolyFn (M i j)) : IsPolyFn (fun w => (Matrix.of fun i j => M i j w).det) := by
  choose P hP using hM
  refine ⟨(Matrix.of fun i j => P i j).det, fun w => ?_⟩
  have := RingHom.map_det (MvPolynomial.eval (fun i => (Module.finBasis k W).repr w i) :
      MvPolynomial (Fin (Module.finrank k W)) k →+* k) (Matrix.of fun i j => P i j)
  rw [this]
  congr 1
  ext i j
  simp [hP]

theorem isZariskiOpen_of_polys {τ : Type*} (g : τ → W → k) (hg : ∀ σ, IsPolyFn (g σ)) :
    IsZariskiOpen (k := k) {w : W | ∃ σ, g σ w ≠ 0} := by
  choose P hP using hg
  unfold IsZariskiOpen
  have : ({w : W | ∃ σ, g σ w ≠ 0})ᶜ = {v : W | ∀ p ∈ Set.range P,
      MvPolynomial.eval (fun i => (Module.finBasis k W).repr v i) p = 0} := by
    ext v
    simp only [Set.mem_compl_iff, Set.mem_setOf_eq, not_exists, not_not, Set.mem_range,
      forall_exists_index, forall_apply_eq_imp_iff, hP]
  rw [this]
  exact KLOS.isZariskiClosed_of_basis (Module.finBasis k W) _

end Poly

section Field

variable {κ : Type*} [Field κ] [Algebra k κ]

/-- The columns `(b, ω_1 a, …, ω_n a)` are `k`-linearly independent iff `a ≠ 0` and `b / a` is
transcendental over `k`; here `ω` is a `k`-basis of the relative algebraic closure. -/
theorem linearIndependent_cols_iff {n : ℕ} (ω : Module.Basis (Fin n) k (algebraicClosure k κ))
    (a b : κ) :
    LinearIndependent k (fun c : Option (Fin n) =>
        Option.elim c b (fun i => (ω i : κ) * a)) ↔ a ≠ 0 ∧ Transcendental k (b / a) := by
  classical
  haveI : Nonempty (Fin n) := ω.index_nonempty
  have hmemL : ∀ x : κ, IsAlgebraic k x → ∃ l : Fin n → k, x = ∑ i, l i • (ω i : κ) := by
    intro x hx
    have hxL : x ∈ algebraicClosure k κ := (mem_algebraicClosure_iff).2 hx
    refine ⟨fun i => ω.repr ⟨x, hxL⟩ i, ?_⟩
    have h2 := congrArg (fun z : algebraicClosure k κ => (z : κ)) (ω.sum_repr ⟨x, hxL⟩)
    simp only [IntermediateField.coe_sum, IntermediateField.coe_smul] at h2
    exact h2.symm
  constructor
  · intro hli
    have ha : a ≠ 0 := by
      intro ha
      have := hli.ne_zero (some (Classical.arbitrary (Fin n)))
      simp [ha] at this
    refine ⟨ha, fun halg => ?_⟩
    obtain ⟨l, hl⟩ := hmemL _ halg
    rw [Fintype.linearIndependent_iff] at hli
    have := hli (fun c => Option.elim c 1 (fun i => - l i)) (by
      rw [Fintype.sum_option]
      simp only [Option.elim, one_smul, neg_smul]
      rw [Finset.sum_neg_distrib]
      have hb : b = (b / a) * a := by field_simp
      rw [hb, hl, Finset.sum_mul]
      simp [smul_mul_assoc]) none
    simp at this
  · rintro ⟨ha, htr⟩
    rw [Fintype.linearIndependent_iff]
    intro g hg
    rw [Fintype.sum_option] at hg
    simp only [Option.elim] at hg
    have hsum : (∑ i, g (some i) • ((ω i : κ) * a)) = (∑ i, g (some i) • (ω i : κ)) * a := by
      rw [Finset.sum_mul]; simp [smul_mul_assoc]
    have hg0 : g none = 0 := by
      by_contra hne
      apply htr
      let y : algebraicClosure k κ := -(g none)⁻¹ • ∑ i, g (some i) • ω i
      have hy : (y : κ) = b / a := by
        simp only [y, IntermediateField.coe_neg, IntermediateField.coe_smul,
          IntermediateField.coe_sum]
        rw [hsum] at hg
        field_simp
        have h3 : g none • b = -((∑ i, g (some i) • (ω i : κ)) * a) :=
          eq_neg_of_add_eq_zero_left hg
        have h4 : (1 / g none) • (g none • b) = b := by
          rw [smul_smul, one_div, inv_mul_cancel₀ hne, one_smul]
        rw [h3, smul_neg] at h4
        rw [neg_smul, neg_mul, smul_mul_assoc]
        exact h4
      rw [← hy]
      exact (mem_algebraicClosure_iff).1 y.2
    rw [hg0, zero_smul, zero_add, hsum] at hg
    have h5 : (∑ i, g (some i) • (ω i : κ)) = 0 := by
      rcases mul_eq_zero.1 hg with h | h
      · exact h
      · exact absurd h ha
    have h6 : (∑ i, g (some i) • ω i) = 0 := by
      apply Subtype.ext
      simpa using h5
    have h7 := Fintype.linearIndependent_iff.1 ω.linearIndependent (fun i => g (some i)) h6
    intro c
    cases c with
    | none => exact hg0
    | some i => exact h7 i

end Field

section Main

variable {κ : Type*} [Field κ] [Algebra k κ] {V : Type*} [AddCommGroup V] [Module k V]
  [FiniteDimensional k V]

/-- **Openness of transcendence of ratios**: for a `k`-linear map `ev : V → κ` into a field with
finite-dimensional relative algebraic closure, the pairs `(s,t)` with `ev s ≠ 0` and `ev t / ev s`
transcendental over `k` form a Zariski-open set of `V × V`. -/
theorem isZariskiOpen_transcendental_ratio [FiniteDimensional k (algebraicClosure k κ)]
    (ev : V →ₗ[k] κ) :
    IsZariskiOpen (k := k) {p : V × V | ev p.1 ≠ 0 ∧ Transcendental k (ev p.2 / ev p.1)} := by
  classical
  set L := algebraicClosure k κ
  set n := Module.finrank k L
  let ω : Module.Basis (Fin n) k L := Module.finBasis k L
  let bV := Module.finBasis k V
  let gen : Fin n × Fin (Module.finrank k V) → κ := fun q => (ω q.1 : κ) * ev (bV q.2)
  let T : Submodule k κ := Submodule.span k (Set.range gen)
  haveI : FiniteDimensional k T := FiniteDimensional.span_of_finite k (Set.finite_range gen)
  have hmemT : ∀ (i : Fin n) (v : V), (ω i : κ) * ev v ∈ T := by
    intro i v
    let φ : V →ₗ[k] κ := (LinearMap.mulLeft k (ω i : κ)) ∘ₗ ev
    have : φ v ∈ T := by
      have hv : v ∈ Submodule.span k (Set.range bV) := by rw [bV.span_eq]; trivial
      have := Submodule.mem_map_of_mem (f := φ) hv
      rw [Submodule.map_span] at this
      refine Submodule.span_mono ?_ this
      rintro _ ⟨_, ⟨j, rfl⟩, rfl⟩
      exact ⟨(i, j), rfl⟩
    exact this
  have hmemT1 : ∀ v : V, ev v ∈ T := by
    intro v
    have h1 : (1 : κ) = ∑ i, ω.repr 1 i • (ω i : κ) := by
      have := congrArg (fun z : L => (z : κ)) (ω.sum_repr 1)
      simp only [IntermediateField.coe_sum, IntermediateField.coe_smul] at this
      simpa using this.symm
    have : ev v = ∑ i, ω.repr 1 i • ((ω i : κ) * ev v) := by
      calc ev v = (1 : κ) * ev v := (one_mul _).symm
        _ = (∑ i, ω.repr 1 i • (ω i : κ)) * ev v := by rw [← h1]
        _ = _ := by rw [Finset.sum_mul]; simp [smul_mul_assoc]
    rw [this]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (hmemT i v)
  let bT := Module.finBasis k T
  let colκ : Option (Fin n) → (V × V) →ₗ[k] κ := fun c =>
    Option.elim c (ev ∘ₗ LinearMap.snd k V V)
      (fun i => ((LinearMap.mulLeft k (ω i : κ)) ∘ₗ ev) ∘ₗ LinearMap.fst k V V)
  have hcolT : ∀ c w, colκ c w ∈ T := by
    intro c w
    cases c with
    | none => exact hmemT1 w.2
    | some i => exact hmemT i w.1
  let colT : Option (Fin n) → (V × V) →ₗ[k] T := fun c => (colκ c).codRestrict T (hcolT c)
  let g : Option (Fin n) → Fin (Module.finrank k T) → (V × V) → k :=
    fun c j w => bT.repr (colT c w) j
  let A : (V × V) → Matrix (Fin (Module.finrank k T)) (Option (Fin n)) k := fun w j c => g c j w
  have hcolκ : ∀ w : V × V, (fun c => colκ c w) =
      fun c : Option (Fin n) => Option.elim c (ev w.2) (fun i => (ω i : κ) * ev w.1) := by
    intro w; funext c; cases c <;> rfl
  have hiff : ∀ w : V × V, LinearIndependent k (A w).col ↔
      (ev w.1 ≠ 0 ∧ Transcendental k (ev w.2 / ev w.1)) := by
    intro w
    rw [← linearIndependent_cols_iff ω (ev w.1) (ev w.2), ← hcolκ w]
    have h1 : (A w).col = bT.equivFun ∘ (fun c => colT c w) := by
      funext c j; rfl
    have h2 : (fun c => colκ c w) = T.subtype ∘ (fun c => colT c w) := by
      funext c; rfl
    rw [h1, h2]
    constructor
    · intro h
      have h' : LinearIndependent k (fun c => colT c w) :=
        LinearIndependent.of_comp bT.equivFun.toLinearMap h
      exact h'.map' T.subtype (Submodule.ker_subtype T)
    · intro h
      have h' : LinearIndependent k (fun c => colT c w) :=
        LinearIndependent.of_comp T.subtype h
      exact h'.map' bT.equivFun.toLinearMap bT.equivFun.ker
  have hset : {p : V × V | ev p.1 ≠ 0 ∧ Transcendental k (ev p.2 / ev p.1)} =
      {w : V × V | ∃ σ : Option (Fin n) → Fin (Module.finrank k T),
        ((Matrix.of fun i c => g c (σ i) w : Matrix _ _ k)).det ≠ 0} := by
    ext w
    simp only [Set.mem_setOf_eq]
    rw [← hiff w]
    constructor
    · intro h
      obtain ⟨σ, hσ⟩ := exists_det_ne_zero_of_linearIndependent_cols (A w) h
      exact ⟨σ, hσ⟩
    · rintro ⟨σ, hσ⟩
      exact linearIndependent_cols_of_det_submatrix_ne_zero (A w) σ hσ
  rw [hset]
  refine isZariskiOpen_of_polys _ fun σ => ?_
  exact IsPolyFn.det (fun i c => g c (σ i)) fun i c =>
    IsPolyFn.of_linear ((bT.coord (σ i)) ∘ₗ colT c)

end Main

end KLOS.NicePencil.GenPos

end
