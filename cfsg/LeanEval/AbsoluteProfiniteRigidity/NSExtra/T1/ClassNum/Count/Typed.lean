module

public import LeanEval.AbsoluteProfiniteRigidity.NSExtra.T1.ClassNum.Decomp
public import LeanEval.AbsoluteProfiniteRigidity.NSExtra.T1.ClassNum.Count.Charts
public import LeanEval.AbsoluteProfiniteRigidity.NSExtra.T1.ClassNum.Count.Conj
public import LeanEval.AbsoluteProfiniteRigidity.NSExtra.T1.ClassNum.Count.Lists

/-!
# Class numbers: typed decompositions

Blueprint node: step C (counting), item 2 ("types" of an isometry) of `BLUEPRINT-ClassNumber.md`.
Main results: the structure `TypedDecomp` (an orthogonal decomposition into nonzero two-generated
charts, each carrying its `PieceData`), `exists_typedDecomp` (obtained from step D3,
`exists_twoGen_decomposition`), and `TypedDecomp.toList`, whose dimensions sum to `dim V`
(`TypedDecomp.sum_d`, `TypedDecomp.toList_spec`).

Reference: G. E. Wall, J. Austral. Math. Soc. 3 (1963); input to Nikolov–Segal,
Ann. of Math. 165 (2007), arXiv:1102.3037.
-/

@[expose] public section

namespace NikolovSegal.KeyThm.T1.ClassNum

open Module

variable {F : Type*} [Field F] [Fintype F] {V : Type*} [AddCommGroup V] [Module F V] {σ : F →+* F}
  {X : ℕ → Type*}

/-- A nonzero two-generated subspace has a chart together with its piece datum. -/
theorem exists_piece [FiniteDimensional F V] (B : V →ₗ[F] V →ₛₗ[σ] F) {g : V ≃ₗ[F] V}
    (hg : IsIsometry B g) (ex : ∀ {d}, ((Fin d → F) →ₗ[F] V) → X d) (v w : V)
    (hne : twoGen g v w ≠ ⊥) :
    ∃ (d : ℕ) (e : (Fin d → F) →ₗ[F] V) (p : PieceData σ X d), 0 < d ∧ Function.Injective e ∧
      LinearMap.range e = twoGen g v w ∧
      (∀ x, g (e x) = e ((p.mat : Matrix (Fin d) (Fin d) F).mulVec x)) ∧
      (∀ x y, B (e x) (e y) = p.form x y) ∧ ex e = p.extra := by
  obtain ⟨e0, c0, hinj, hr, hge⟩ := exists_chart g (twoGen g v w) (twoGen_stable g v w)
  generalize finrank F (twoGen g v w) = d at e0 c0 hinj hr hge
  let κ : ConjClasses (Matrix.GeneralLinearGroup (Fin d) F) := ConjClasses.mk c0
  have hconj : IsConj c0 (clsRep κ) := ConjClasses.mk_eq_mk_iff_isConj.1 (mk_clsRep κ).symm
  obtain ⟨e, hre, hie, hge'⟩ := exists_chart_of_isConj g e0 c0 _ hge hconj
  have hi := hie hinj
  have hr' : LinearMap.range e = twoGen g v w := hre.trans hr
  have h2 : TwoGenMat (clsRep κ) := twoGenMat_of_chart g e hi _ hge' v w hr'
  have hinv : InvForm (clsRep κ) (pullForm B e) := fun x y => by
    simp only [pullForm_apply]
    rw [← hge', ← hge', hg]
  refine ⟨d, e, ⟨⟨κ, h2⟩, ⟨⟨pullForm B e, hinv⟩, ex e⟩⟩, ?_, hi, hr', hge', fun x y => rfl, rfl⟩
  by_contra hd0
  have hd0 : d = 0 := Nat.eq_zero_of_not_pos hd0
  apply hne
  rw [← hr']
  apply eq_bot_iff.2
  rintro _ ⟨x, rfl⟩
  have : x = 0 := by
    funext i
    exact absurd i.2 (by omega)
  simp [this]

/-- An internal direct sum decomposition indexed by `Fin s` can be re-indexed (along an injection
`Fin s' → Fin s`) so that all summands are nonzero. -/
theorem exists_reindex_ne_bot {s : ℕ} (U : Fin s → Submodule F V) (h : DirectSum.IsInternal U) :
    ∃ (s' : ℕ) (ι : Fin s' → Fin s), Function.Injective ι ∧ (∀ i, U (ι i) ≠ ⊥) ∧
      DirectSum.IsInternal (U ∘ ι) := by
  classical
  let S : Finset (Fin s) := Finset.univ.filter (fun i => U i ≠ ⊥)
  let ι : Fin S.card → Fin s := fun k => S.orderEmbOfFin rfl k
  have hι : Function.Injective ι := (S.orderEmbOfFin rfl).injective
  have hmem : ∀ k, ι k ∈ S := fun k => S.orderEmbOfFin_mem rfl k
  refine ⟨S.card, ι, hι, fun k => by simpa [S] using hmem k, ?_⟩
  rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top] at h ⊢
  refine ⟨h.1.comp hι, ?_⟩
  rw [eq_top_iff, ← h.2]
  refine iSup_le fun i => ?_
  by_cases hi : U i = ⊥
  · rw [hi]; exact bot_le
  · have : i ∈ Set.range ι := by
      have : i ∈ (S : Set (Fin s)) := by simpa [S] using hi
      rwa [← Finset.range_orderEmbOfFin S rfl] at this
    obtain ⟨k, rfl⟩ := this
    exact le_iSup (U ∘ ι) k


/-- A decomposition of `V` into charts of nonzero two-generated pieces, with their data. -/
structure TypedDecomp (B : V →ₗ[F] V →ₛₗ[σ] F) (g : V ≃ₗ[F] V) (X : ℕ → Type*)
    (ex : ∀ {d}, ((Fin d → F) →ₗ[F] V) → X d) where
  s : ℕ
  d : Fin s → ℕ
  pos : ∀ i, 0 < d i
  e : ∀ i, (Fin (d i) → F) →ₗ[F] V
  inj : ∀ i, Function.Injective (e i)
  internal : DirectSum.IsInternal (fun i => LinearMap.range (e i))
  orth : ∀ i j, i ≠ j → ∀ x y, B (e i x) (e j y) = 0
  p : ∀ i, PieceData σ X (d i)
  hg : ∀ i x, g (e i x) = e i (((p i).mat : Matrix (Fin (d i)) (Fin (d i)) F).mulVec x)
  hJ : ∀ i x y, B (e i x) (e i y) = (p i).form x y
  hx : ∀ i, ex (e i) = (p i).extra

/-- Every isometry `g` of a nondegenerate `ε`-hermitian form on a finite-dimensional space admits
a typed decomposition (from step D3, `exists_twoGen_decomposition`, after discarding zero pieces). -/
theorem exists_typedDecomp [FiniteDimensional F V] {ε : F} {B : V →ₗ[F] V →ₛₗ[σ] F}
    (hB : IsEpsHermitian σ ε B) (hnd : NondegOn B ⊤) {g : V ≃ₗ[F] V} (hg : IsIsometry B g)
    (ex : ∀ {d}, ((Fin d → F) →ₗ[F] V) → X d) : Nonempty (TypedDecomp B g X ex) := by
  obtain ⟨s, v, w, -, horth, hint⟩ := exists_twoGen_decomposition hB hnd hg
  obtain ⟨s', ι, hι, hne, hint'⟩ :=
    exists_reindex_ne_bot (fun i => twoGen g (v i) (w i)) hint
  choose d e p hpos hinj hr hge hJ hx using
    fun k => exists_piece (X := X) B hg ex (v (ι k)) (w (ι k)) (hne k)
  refine ⟨⟨s', d, hpos, e, hinj, ?_, ?_, p, hge, hJ, hx⟩⟩
  · have : (fun k => LinearMap.range (e k)) = (fun i => twoGen g (v i) (w i)) ∘ ι := funext hr
    rw [this]; exact hint'
  · intro i j hij x y
    refine horth (ι i) (ι j) (hι.ne hij) _ ?_ _ ?_
    · rw [← hr i]; exact ⟨x, rfl⟩
    · rw [← hr j]; exact ⟨y, rfl⟩

/-- The piece dimensions of a typed decomposition sum to `dim V`. -/
theorem TypedDecomp.sum_d [FiniteDimensional F V] {B : V →ₗ[F] V →ₛₗ[σ] F} {g : V ≃ₗ[F] V}
    {ex : ∀ {d}, ((Fin d → F) →ₗ[F] V) → X d} (D : TypedDecomp B g X ex) :
    ∑ i, D.d i = finrank F V := by
  let E := LinearEquiv.ofBijective (DirectSum.toModule F (Fin D.s) V D.e)
    (chartsSum_bijective D.e D.inj D.internal)
  have := E.finrank_eq
  rw [Module.finrank_directSum] at this
  simpa using this

/-- The type (list of piece data) of a typed decomposition. -/
noncomputable def TypedDecomp.toList {B : V →ₗ[F] V →ₛₗ[σ] F} {g : V ≃ₗ[F] V}
    {ex : ∀ {d}, ((Fin d → F) →ₗ[F] V) → X d} (D : TypedDecomp B g X ex) :
    List (Σ d, PieceData σ X d) :=
  List.ofFn fun i => ⟨D.d i, D.p i⟩

/-- The list of dimension/piece-data pairs of a typed decomposition has positive dimensions
summing to `dim V`. -/
theorem TypedDecomp.toList_spec [FiniteDimensional F V] {B : V →ₗ[F] V →ₛₗ[σ] F}
    {g : V ≃ₗ[F] V} {ex : ∀ {d}, ((Fin d → F) →ₗ[F] V) → X d} (D : TypedDecomp B g X ex) :
    (∀ x ∈ D.toList, 0 < x.1) ∧ (D.toList.map Sigma.fst).sum = finrank F V := by
  constructor
  · intro x hx
    obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hx
    exact D.pos i
  · rw [← D.sum_d, TypedDecomp.toList, List.map_ofFn, List.sum_ofFn]
    rfl

/-- Two typed decompositions of the same type give an element of `Γ` conjugating `g` to `h`. -/
theorem TypedDecomp.exists_lift {B : V →ₗ[F] V →ₛₗ[σ] F} {g h : V ≃ₗ[F] V}
    {ex : ∀ {d}, ((Fin d → F) →ₗ[F] V) → X d} (Γ : Subgroup (V ≃ₗ[F] V))
    (hlift : ∀ P : V ≃ₗ[F] V, (∀ u v, B (P u) (P v) = B u v) → ∀ {s : ℕ} {d : Fin s → ℕ}
      (e e' : ∀ i, (Fin (d i) → F) →ₗ[F] V), DirectSum.IsInternal (fun i => LinearMap.range (e i)) →
      (∀ i x, P (e i x) = e' i x) → (∀ i, ex (e i) = ex (e' i)) → P ∈ Γ)
    (D : TypedDecomp B g X ex) (D' : TypedDecomp B h X ex) (hL : D.toList = D'.toList) :
    ∃ P ∈ Γ, ∀ u, P (g u) = h (P u) := by
  rcases D with ⟨s, d, pos, e, inj, int, orth, p, hg, hJ, hx⟩
  rcases D' with ⟨s', d', pos', e', inj', int', orth', p', hg', hJ', hx'⟩
  simp only [TypedDecomp.toList] at hL
  rw [List.ofFn_inj'] at hL
  obtain ⟨rfl, hL⟩ := Sigma.mk.inj_iff.1 hL
  have hL := eq_of_heq hL
  have hd : d = d' := funext fun i => (Sigma.mk.inj (congrFun hL i)).1
  subst hd
  have hp : p = p' := funext fun i => eq_of_heq (Sigma.mk.inj (congrFun hL i)).2
  subst hp
  obtain ⟨P, hP1, hP2, hP3⟩ := exists_isometry_of_charts B g h e e'
    (fun i => Matrix.mulVecLin ((p i).mat : Matrix (Fin (d i)) (Fin (d i)) F)) inj inj' int int' orth orth'
    hg hg' (fun i x y => by rw [hJ, hJ'])
  exact ⟨P, hlift P hP2 e e' int hP1 (fun i => by rw [hx, hx']), hP3⟩

end NikolovSegal.KeyThm.T1.ClassNum
