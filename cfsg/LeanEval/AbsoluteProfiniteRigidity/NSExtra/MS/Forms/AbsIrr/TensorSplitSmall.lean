module

public import LeanEval.AbsoluteProfiniteRigidity.NSExtra.MS.Forms.AbsIrr.TensorSplitAux

/-! # `tensor_split`: small group-theoretic lemmas (quasisimplicity, `SL` vs `GL`)

Node 9 of `BLUEPRINT-AbsIrr.md`.  Small lemmas used in `tensor_split_aux` (`TensorSplit.lean`):

* invariance of simplicity and quasisimplicity under group isomorphisms and injective homomorphisms
  (`isSimpleGroup_of_mulEquiv`, `quasisimple_map_iff`, `isQuasisimpleSub_map_iff`);
* `SL_n(F)` is trivial for `n ≤ 1`, so a quasisimple subgroup of `SL_n(F)` has `n ≥ 2`
  (`subsingleton_sl_of_le_one`, `two_le_of_isQuasisimpleSL`);
* `SpanTop ⊥` forces the index type to be a subsingleton (`subsingleton_of_spanTop_bot`);
* a quasisimple absolutely irreducible `A₀ ≤ GL_a(F)` lies in `SL_a(F)` since it is perfect
  (`exists_sl_of_quasisimple`).
-/

@[expose] public section

namespace NikolovSegal.MS.Forms.AbsIrr

open Matrix RandomGeneration RandomGeneration.ClassS RandomGeneration.AschLinS

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  {F : Type} [Field F]

/-- General group theory: a group isomorphic to a simple group is simple. -/
theorem isSimpleGroup_of_mulEquiv {G G' : Type*} [Group G] [Group G'] (e : G ≃* G')
    [IsSimpleGroup G] : IsSimpleGroup G' := by
  haveI : Nontrivial G' := e.symm.toEquiv.nontrivial
  refine ⟨fun N hN => ?_⟩
  haveI : (N.comap (e : G →* G')).Normal := hN.comap _
  have hsurj : Function.Surjective (e : G →* G') := e.surjective
  rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal (N.comap (e : G →* G')) with h | h
  · left
    rw [← Subgroup.map_comap_eq_self_of_surjective hsurj N, h, Subgroup.map_bot]
  · right
    rw [← Subgroup.map_comap_eq_self_of_surjective hsurj N, h, Subgroup.map_top,
      MonoidHom.range_eq_top.2 hsurj]

/-- Quasisimplicity of a subgroup is invariant under injective homomorphisms. -/
theorem quasisimple_map_iff {G G' : Type*} [Group G] [Group G'] {f : G →* G'}
    (hf : Function.Injective f) (H : Subgroup G) :
    (⁅H.map f, H.map f⁆ = H.map f ∧ IsSimpleGroup ((H.map f) ⧸ Subgroup.center (H.map f))) ↔
      (⁅H, H⁆ = H ∧ IsSimpleGroup (H ⧸ Subgroup.center H)) := by
  have e1 : ⁅H.map f, H.map f⁆ = H.map f ↔ ⁅H, H⁆ = H := by
    rw [← Subgroup.map_commutator, (Subgroup.map_injective hf).eq_iff]
  let e : H ≃* H.map f := Subgroup.equivMapOfInjective H f hf
  let q : (H ⧸ Subgroup.center H) ≃* ((H.map f) ⧸ Subgroup.center (H.map f)) :=
    QuotientGroup.congr _ _ e (Subgroup.map_center_eq e)
  rw [e1]
  refine and_congr_right fun _ => ⟨fun h => ?_, fun h => ?_⟩
  · haveI := h
    exact isSimpleGroup_of_mulEquiv q.symm
  · haveI := h
    exact isSimpleGroup_of_mulEquiv q

/-- Quasisimplicity of a subgroup of `GL κ F` is preserved and reflected by an injective homomorphism `GL κ F →* GL ι F`. -/
theorem isQuasisimpleSub_map_iff {f : GL κ F →* GL ι F} (hf : Function.Injective f)
    (H : Subgroup (GL κ F)) : IsQuasisimpleSub (H.map f) ↔ IsQuasisimpleSub H :=
  quasisimple_map_iff hf H

/-- `SL_n(F)` has at most one element when `n ≤ 1`. -/
instance subsingleton_sl_of_le_one {n : ℕ} [Fact (n ≤ 1)] :
    Subsingleton (Matrix.SpecialLinearGroup (Fin n) F) := by
  have hn : n ≤ 1 := Fact.out
  refine ⟨fun g h => ?_⟩
  apply Matrix.SpecialLinearGroup.ext
  intro i j
  have hi : n = 1 := by
    have := i.2; omega
  subst hi
  have hij : i = j := Subsingleton.elim _ _
  have h0 : i = 0 := Subsingleton.elim _ _
  subst hij; subst h0
  have hg := g.2
  have hh := h.2
  rw [Matrix.det_unique] at hg hh
  simp only [Fin.default_eq_zero] at hg hh
  rw [hg, hh]

/-- A quasisimple subgroup of `SL_n(F)` has `n ≥ 2`. -/
theorem two_le_of_isQuasisimpleSL {n : ℕ} {T : Subgroup (Matrix.SpecialLinearGroup (Fin n) F)}
    (h : IsQuasisimpleSL T) : 2 ≤ n := by
  by_contra hn
  have hn' : n ≤ 1 := by omega
  haveI : Fact (n ≤ 1) := ⟨hn'⟩
  obtain ⟨hperf, hsimp⟩ := h
  obtain ⟨x, y, hxy⟩ := hsimp.exists_pair_ne
  apply hxy
  obtain ⟨x', rfl⟩ := QuotientGroup.mk_surjective x
  obtain ⟨y', rfl⟩ := QuotientGroup.mk_surjective y
  congr 1
  exact Subsingleton.elim _ _

/-- `SpanTop ⊥` forces `ι` to be a subsingleton. -/
theorem subsingleton_of_spanTop_bot [Nonempty ι] (h : SpanTop (⊥ : Subgroup (GL ι F))) :
    Subsingleton ι := by
  by_contra hns
  rw [not_subsingleton_iff_nontrivial] at hns
  obtain ⟨i, j, hij⟩ := exists_pair_ne ι
  have hsub : Set.range (fun h : (⊥ : Subgroup (GL ι F)) => ((h : GL ι F) : Matrix ι ι F)) ⊆
      ({1} : Set (Matrix ι ι F)) := by
    rintro _ ⟨x, rfl⟩
    have : (x : GL ι F) = 1 := Subgroup.mem_bot.1 x.2
    simp [this]
  have hmem : (Matrix.single i i (1 : F)) ∈ Submodule.span F
      (Set.range (fun h : (⊥ : Subgroup (GL ι F)) => ((h : GL ι F) : Matrix ι ι F))) := by
    rw [show Submodule.span F _ = ⊤ from h]; trivial
  have := Submodule.span_mono hsub hmem
  rw [Submodule.mem_span_singleton] at this
  obtain ⟨c, hc⟩ := this
  have h1 := congrFun (congrFun hc i) i
  have h2 := congrFun (congrFun hc j) j
  simp [Matrix.single_apply, hij.symm] at h1 h2
  rw [h1] at h2
  rw [if_neg hij] at h2
  exact one_ne_zero h2

/-- A quasisimple abs. irreducible subgroup `A₀ ≤ GL_a(F)` lies in `SL_a(F)` (it is perfect),
and `a ≥ 2`. -/
theorem exists_sl_of_quasisimple {a : ℕ} (A₀ : Subgroup (GL (Fin a) F))
    (hq : IsQuasisimpleSub A₀) (hs : SpanTop A₀) :
    ∃ Q0 : Subgroup (Matrix.SpecialLinearGroup (Fin a) F),
      Q0.map Matrix.SpecialLinearGroup.toGL = A₀ ∧ Q0 ∈ QS F a ∧ 2 ≤ a := by
  have hker : A₀ ≤ (Matrix.GeneralLinearGroup.det : GL (Fin a) F →* Fˣ).ker := by
    rw [← hq.1]
    refine Subgroup.commutator_le.2 fun g₁ _ g₂ _ => ?_
    rw [MonoidHom.mem_ker, map_commutatorElement, commutatorElement_eq_one_iff_mul_comm]
    exact mul_comm _ _
  have hrange : A₀ ≤ (Matrix.SpecialLinearGroup.toGL : Matrix.SpecialLinearGroup (Fin a) F →*
      GL (Fin a) F).range := by
    rw [Matrix.SpecialLinearGroup.range_toGL_eq_ker_det]; exact hker
  set Q0 := A₀.comap (Matrix.SpecialLinearGroup.toGL : Matrix.SpecialLinearGroup (Fin a) F →*
      GL (Fin a) F) with hQ0
  have hmap : Q0.map Matrix.SpecialLinearGroup.toGL = A₀ :=
    Subgroup.map_comap_eq_self hrange
  have hQq : IsQuasisimpleSL Q0 := by
    have := (quasisimple_map_iff (Matrix.SpecialLinearGroup.toGL_injective (n := Fin a) (R := F)) Q0).1
      (by rw [hmap]; exact hq)
    exact this
  refine ⟨Q0, hmap, ⟨hQq, ?_⟩, two_le_of_isQuasisimpleSL hQq⟩
  unfold AbsIrrSL
  have hset : (((↑) : Matrix.SpecialLinearGroup (Fin a) F → Matrix (Fin a) (Fin a) F) ''
      (Q0 : Set (Matrix.SpecialLinearGroup (Fin a) F))) =
      Set.range (fun h : A₀ => ((h : GL (Fin a) F) : Matrix (Fin a) (Fin a) F)) := by
    ext M
    constructor
    · rintro ⟨s, hs, rfl⟩
      exact ⟨⟨_, hs⟩, rfl⟩
    · rintro ⟨⟨y, hy⟩, rfl⟩
      obtain ⟨s, rfl⟩ := hrange hy
      exact ⟨s, hy, rfl⟩
  rw [hset]; exact hs

end NikolovSegal.MS.Forms.AbsIrr
