module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.ProjectiveGeometry.Corr
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.ProjectiveGeometry.ZariskiLines

set_option maxSynthPendingDepth 3

/-!
# Local version of the intersection engine

For an injective map `φ : ℙ(V₁) → ℙ(V₂)` sending the lines of a set `L` onto lines, the lines in
`L` behave as in a collineation: the intersection engine, line parametrization and independence of
images hold for configurations all of whose lines are good (`GoodPair L`).
-/

@[expose] public noncomputable section

universe u u' v v'

namespace KLOS

open Projectivization

variable {k₁ : Type u} {k₂ : Type u'} {V₁ : Type v} {V₂ : Type v'} [Field k₁] [Field k₂]
  [AddCommGroup V₁] [Module k₁ V₁] [AddCommGroup V₂] [Module k₂ V₂]

/-- The hypotheses of the definable fundamental theorem. -/
structure LineData (φ : Projectivization k₁ V₁ → Projectivization k₂ V₂)
    (L : Set (Submodule k₁ V₁)) : Prop where
  inj : Function.Injective φ
  line : ∀ l ∈ L, ∃ l' : Submodule k₂ V₂, Module.finrank k₂ l' = 2 ∧
    φ '' projPoints l = projPoints l'

lemma mem_projPoints_mk {k : Type*} {V : Type*} [Field k] [AddCommGroup V] [Module k V]
    {x : V} (hx : x ≠ 0) {T : Submodule k V} :
    mk k x hx ∈ projPoints T ↔ x ∈ T := by
  simp [projPoints, submodule_mk, Submodule.span_singleton_le_iff_mem]

variable {φ : Projectivization k₁ V₁ → Projectivization k₂ V₂} {L : Set (Submodule k₁ V₁)}

lemma Corr.li2_of_inj (hφ : Function.Injective φ) {p q : V₁} {p' q' : V₂} (hp : Corr φ p p')
    (hq : Corr φ q q') (h : LI2 k₁ p q) : LI2 k₂ p' q' := by
  obtain ⟨hp0, hp'0, hp⟩ := hp
  obtain ⟨hq0, hq'0, hq⟩ := hq
  rw [li2_iff_ne hp'0 hq'0, ← hp, ← hq]
  intro heq
  exact (li2_iff_ne hp0 hq0).1 h (hφ heq)

/-- Two distinct lines meet in at most one point (vector version). -/
lemma span_inter_unique {K : Type*} {V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {q1 q2 q3 q4 y z : V} (l12 : LI2 K q1 q2) (l34 : LI2 K q3 q4)
    (hn : ¬ (q3 ∈ Submodule.span K {q1, q2} ∧ q4 ∈ Submodule.span K {q1, q2})) (hy : y ≠ 0)
    (hz : z ≠ 0) (hy1 : y ∈ Submodule.span K {q1, q2}) (hy2 : y ∈ Submodule.span K {q3, q4})
    (hz1 : z ∈ Submodule.span K {q1, q2}) (hz2 : z ∈ Submodule.span K {q3, q4}) :
    ∃ c : K, c ≠ 0 ∧ y = c • z := by
  have h1 := l12.ne_zero_left
  have h2 := l12.ne_zero_right
  have h3 := l34.ne_zero_left
  have h4 := l34.ne_zero_right
  have hpq : Projectivization.mk K q1 h1 ≠ Projectivization.mk K q2 h2 := (li2_iff_ne h1 h2).1 l12
  have hrs : Projectivization.mk K q3 h3 ≠ Projectivization.mk K q4 h4 := (li2_iff_ne h3 h4).1 l34
  have key := col_unique hpq hrs
    (by
      rintro ⟨c3, c4⟩
      rw [projCollinear_iff_mk h1 h2 h3 l12] at c3
      rw [projCollinear_iff_mk h1 h2 h4 l12] at c4
      exact hn ⟨mem_span_pair_iff.2 c3, mem_span_pair_iff.2 c4⟩)
    ((projCollinear_iff_mk h1 h2 hy l12).2 (mem_span_pair_iff.1 hy1))
    ((projCollinear_iff_mk h3 h4 hy l34).2 (mem_span_pair_iff.1 hy2))
    ((projCollinear_iff_mk h1 h2 hz l12).2 (mem_span_pair_iff.1 hz1))
    ((projCollinear_iff_mk h3 h4 hz l34).2 (mem_span_pair_iff.1 hz2))
  rw [mk_eq_mk_iff' K] at key
  obtain ⟨c, hc⟩ := key
  refine ⟨c, ?_, hc.symm⟩
  rintro rfl
  exact hy (by simpa using hc.symm)

namespace LineData

variable (D : LineData φ L) {p q : V₁} {p' q' : V₂}
include D

/-- The image of a good line is the line through the images. -/
lemma image (g : GoodPair L p q) (hp : Corr φ p p') (hq : Corr φ q q') :
    φ '' projPoints (Submodule.span k₁ {p, q}) = projPoints (Submodule.span k₂ {p', q'}) := by
  have hli' : LI2 k₂ p' q' := hp.li2_of_inj D.inj hq g.1
  obtain ⟨l', hl'2, hl'⟩ := D.line _ g.2
  have hp' : p' ∈ l' := by
    obtain ⟨hp0, hp'0, hpe⟩ := hp
    have : Projectivization.mk k₂ p' hp'0 ∈ projPoints l' := by
      rw [← hl']
      exact ⟨Projectivization.mk k₁ p hp0, (mem_projPoints_mk hp0).2 (Submodule.subset_span (by simp)), hpe⟩
    exact (mem_projPoints_mk hp'0).1 this
  have hq' : q' ∈ l' := by
    obtain ⟨hq0, hq'0, hqe⟩ := hq
    have : Projectivization.mk k₂ q' hq'0 ∈ projPoints l' := by
      rw [← hl']
      exact ⟨Projectivization.mk k₁ q hq0, (mem_projPoints_mk hq0).2 (Submodule.subset_span (by simp)), hqe⟩
    exact (mem_projPoints_mk hq'0).1 this
  have hle : Submodule.span k₂ {p', q'} ≤ l' := by
    apply Submodule.span_le.2
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl <;> assumption
  haveI : FiniteDimensional k₂ l' := Module.finite_of_finrank_pos (by omega)
  have heq : Submodule.span k₂ {p', q'} = l' :=
    Submodule.eq_of_le_of_finrank_eq hle (by rw [finrank_span_pair hli', hl'2])
  rw [heq, hl']

lemma forward (g : GoodPair L p q) (hp : Corr φ p p') (hq : Corr φ q q') {x : V₁} (hx : x ≠ 0)
    (hxm : x ∈ Submodule.span k₁ {p, q}) :
    ∃ y, Corr φ x y ∧ y ∈ Submodule.span k₂ {p', q'} := by
  have hmem : Projectivization.mk k₁ x hx ∈ projPoints (Submodule.span k₁ {p, q}) := (mem_projPoints_mk hx).2 hxm
  have := (D.image g hp hq).subset ⟨_, hmem, rfl⟩
  refine ⟨(φ (Projectivization.mk k₁ x hx)).rep, ⟨hx, rep_nonzero _, (mk_rep _).symm⟩, ?_⟩
  have h2 : Projectivization.mk k₂ (φ (Projectivization.mk k₁ x hx)).rep (rep_nonzero _) ∈ projPoints (Submodule.span k₂ {p', q'}) := by
    rw [mk_rep]; exact this
  exact (mem_projPoints_mk _).1 h2

lemma backward (g : GoodPair L p q) (hp : Corr φ p p') (hq : Corr φ q q') {y : V₂} (hy : y ≠ 0)
    (hym : y ∈ Submodule.span k₂ {p', q'}) :
    ∃ x, Corr φ x y ∧ x ∈ Submodule.span k₁ {p, q} := by
  have hmem : Projectivization.mk k₂ y hy ∈ projPoints (Submodule.span k₂ {p', q'}) := (mem_projPoints_mk hy).2 hym
  rw [← D.image g hp hq] at hmem
  obtain ⟨P, hP, hPe⟩ := hmem
  induction P using Projectivization.ind with
  | h x hx => exact ⟨x, ⟨hx, hy, hPe⟩, (mem_projPoints_mk hx).1 hP⟩

lemma back_mem (g : GoodPair L p q) (hp : Corr φ p p') (hq : Corr φ q q') {x : V₁} {y : V₂}
    (hxy : Corr φ x y) (hym : y ∈ Submodule.span k₂ {p', q'}) :
    x ∈ Submodule.span k₁ {p, q} := by
  obtain ⟨x2, h2, hx2⟩ := D.backward g hp hq hxy.ne_right hym
  obtain ⟨c, hc, rfl⟩ := hxy.eq_smul'_of_inj D.inj h2
  exact Submodule.smul_mem _ _ hx2

/-- The intersection engine, local version. -/
theorem engine {p1 p2 p3 p4 x : V₁} {q1 q2 q3 q4 x' : V₂}
    (h1 : Corr φ p1 q1) (h2 : Corr φ p2 q2) (h3 : Corr φ p3 q3) (h4 : Corr φ p4 q4)
    (g12 : GoodPair L p1 p2) (g34 : GoodPair L p3 p4) (hx : x ≠ 0) (hx' : x' ≠ 0)
    {a b c d : k₁} (e12 : x = a • p1 + b • p2) (e34 : x = c • p3 + d • p4)
    {a' b' c' d' : k₂} (e12' : x' = a' • q1 + b' • q2) (e34' : x' = c' • q3 + d' • q4)
    (hnc : LI3 k₁ p1 p2 p3 ∨ LI3 k₁ p1 p2 p4) : Corr φ x x' := by
  have l12' : LI2 k₂ q1 q2 := h1.li2_of_inj D.inj h2 g12.1
  have l34' : LI2 k₂ q3 q4 := h3.li2_of_inj D.inj h4 g34.1
  obtain ⟨y, hxy, hy12⟩ := D.forward g12 h1 h2 hx (mem_span_pair_iff.2 ⟨a, b, e12⟩)
  obtain ⟨y2, hxy2, hy34⟩ := D.forward g34 h3 h4 hx (mem_span_pair_iff.2 ⟨c, d, e34⟩)
  obtain ⟨t, ht, hty⟩ := hxy.eq_smul hxy2
  have hy34' : y ∈ Submodule.span k₂ {q3, q4} := by
    rw [hty]; exact Submodule.smul_mem _ _ hy34
  have hn : ¬ (q3 ∈ Submodule.span k₂ {q1, q2} ∧ q4 ∈ Submodule.span k₂ {q1, q2}) := by
    rintro ⟨c3, c4⟩
    have b3 := D.back_mem g12 h1 h2 h3 c3
    have b4 := D.back_mem g12 h1 h2 h4 c4
    rcases hnc with hn | hn
    · exact hn.not_mem (mem_span_pair_iff.1 b3)
    · exact hn.not_mem (mem_span_pair_iff.1 b4)
  obtain ⟨s, hs, hsy⟩ := span_inter_unique l12' l34' hn hxy.ne_right hx' hy12 hy34'
    (mem_span_pair_iff.2 ⟨a', b', e12'⟩) (mem_span_pair_iff.2 ⟨c', d', e34'⟩)
  have := hxy.smul_right (inv_ne_zero hs)
  rwa [hsy, smul_smul, inv_mul_cancel₀ hs, one_smul] at this

/-- Parametrization of the image of a point of a good line. -/
theorem linePar {x : V₁} (g : GoodPair L p q) (hp : Corr φ p p') (hq : Corr φ q q')
    (hx : x ≠ 0) {a b : k₁} (e : x = a • p + b • q) :
    ∃ α β : k₂, Corr φ x (α • p' + β • q') ∧ (a ≠ 0 → α ≠ 0) ∧ (b ≠ 0 → β ≠ 0) := by
  obtain ⟨y, hxy, hy⟩ := D.forward g hp hq hx (mem_span_pair_iff.2 ⟨a, b, e⟩)
  obtain ⟨α, β, hyab⟩ := mem_span_pair_iff.1 hy
  subst hyab
  refine ⟨α, β, hxy, ?_, ?_⟩
  · intro ha hα
    subst hα
    have hy0 := hxy.ne_right
    simp only [zero_smul, zero_add] at hxy hy0
    have hβ : β ≠ 0 := by rintro rfl; simp at hy0
    obtain ⟨c, -, hc⟩ := hxy.eq_smul'_of_inj D.inj (hq.smul_right hβ)
    have := g.1 a (b - c) (by
      calc a • p + (b - c) • q = (a • p + b • q) - c • q := by module
        _ = x - x := by rw [← e, ← hc]
        _ = 0 := sub_self _)
    exact ha this.1
  · intro hb hβ
    subst hβ
    have hy0 := hxy.ne_right
    simp only [zero_smul, add_zero] at hxy hy0
    have hα : α ≠ 0 := by rintro rfl; simp at hy0
    obtain ⟨c, -, hc⟩ := hxy.eq_smul'_of_inj D.inj (hp.smul_right hα)
    have := g.1 (a - c) b (by
      calc (a - c) • p + b • q = (a • p + b • q) - c • p := by module
        _ = x - x := by rw [← e, ← hc]
        _ = 0 := sub_self _)
    exact hb this.2

/-- Independent triples with a good line are mapped to independent triples. -/
theorem li3 {r : V₁} {r' : V₂} (g : GoodPair L p q) (hp : Corr φ p p') (hq : Corr φ q q')
    (hr : Corr φ r r') (h : LI3 k₁ p q r) : LI3 k₂ p' q' r' := by
  have hpq' : LI2 k₂ p' q' := hp.li2_of_inj D.inj hq h.li2_left
  intro a b c habc
  by_cases hc : c = 0
  · subst hc
    obtain ⟨h1, h2⟩ := hpq' a b (by simpa using habc)
    exact ⟨h1, h2, rfl⟩
  · exfalso
    have hmem : r' ∈ Submodule.span k₂ {p', q'} := by
      rw [mem_span_pair_iff]
      refine ⟨-(c⁻¹ * a), -(c⁻¹ * b), ?_⟩
      have : c • r' = -(a • p' + b • q') := eq_neg_of_add_eq_zero_right habc
      calc r' = c⁻¹ • (c • r') := by rw [smul_smul, inv_mul_cancel₀ hc, one_smul]
        _ = _ := by rw [this]; module
    have := D.back_mem g hp hq hr hmem
    obtain ⟨s, t, hst⟩ := mem_span_pair_iff.1 this
    have := h s t (-1) (by rw [hst]; module)
    simp at this

end LineData

end KLOS

end
