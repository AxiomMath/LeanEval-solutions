module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.ProjectiveGeometry.Engine

set_option maxSynthPendingDepth 3

/-!
# Correspondence of vectors under a collineation, and the intersection engine

For a bijection `f : ℙ(V) ≃ ℙ(W)` we write `Corr f v w` when `f [v] = [w]`.
-/

@[expose] public noncomputable section

universe u v u' v'

namespace KLOS

open Projectivization

variable {K : Type u} {L : Type u'} {V : Type v} {W : Type v'} [Field K] [Field L]
  [AddCommGroup V] [Module K V] [AddCommGroup W] [Module L W]

/-- `f [v] = [w]`. -/
def Corr (f : Projectivization K V → Projectivization L W) (v : V) (w : W) : Prop :=
  ∃ (hv : v ≠ 0) (hw : w ≠ 0), f (mk K v hv) = mk L w hw

namespace Corr

variable {f : Projectivization K V → Projectivization L W} {v v' : V} {w w' : W}

lemma ne_left (h : Corr f v w) : v ≠ 0 := h.1

lemma ne_right (h : Corr f v w) : w ≠ 0 := h.2.1

lemma smul_left (h : Corr f v w) {c : K} (hc : c ≠ 0) : Corr f (c • v) w := by
  obtain ⟨hv, hw, h⟩ := h
  refine ⟨smul_ne_zero hc hv, hw, ?_⟩
  rw [← h]
  congr 1
  rw [mk_eq_mk_iff' K]
  exact ⟨c, rfl⟩

lemma smul_right (h : Corr f v w) {c : L} (hc : c ≠ 0) : Corr f v (c • w) := by
  obtain ⟨hv, hw, h⟩ := h
  refine ⟨hv, smul_ne_zero hc hw, ?_⟩
  rw [h, mk_eq_mk_iff' L]
  exact ⟨c⁻¹, by rw [smul_smul, inv_mul_cancel₀ hc, one_smul]⟩

/-- Same point image: the vectors are proportional. -/
lemma eq_smul (h : Corr f v w) (h' : Corr f v w') : ∃ c : L, c ≠ 0 ∧ w = c • w' := by
  obtain ⟨hv, hw, h⟩ := h
  obtain ⟨_, hw', h'⟩ := h'
  rw [h, mk_eq_mk_iff' L] at h'
  obtain ⟨c, hc⟩ := h'
  refine ⟨c, ?_, hc.symm⟩
  rintro rfl
  exact hw (by simpa using hc.symm)

/-- Injectivity: the preimage vectors are proportional. -/
lemma eq_smul'_of_inj (hf : Function.Injective f) (h : Corr f v w) (h' : Corr f v' w) :
    ∃ c : K, c ≠ 0 ∧ v = c • v' := by
  obtain ⟨hv, hw, h⟩ := h
  obtain ⟨hv', _, h'⟩ := h'
  have := hf (h.trans h'.symm)
  rw [mk_eq_mk_iff' K] at this
  obtain ⟨c, hc⟩ := this
  refine ⟨c, ?_, hc.symm⟩
  rintro rfl
  exact hv (by simpa using hc.symm)

/-- Injectivity: the preimage vectors are proportional. -/
lemma eq_smul' {f : Projectivization K V ≃ Projectivization L W} (h : Corr f v w)
    (h' : Corr f v' w) : ∃ c : K, c ≠ 0 ∧ v = c • v' :=
  eq_smul'_of_inj f.injective h h'

end Corr

variable (f : Projectivization K V ≃ Projectivization L W)

lemma corr_exists {v : V} (hv : v ≠ 0) : ∃ w, Corr f v w :=
  ⟨(f (mk K v hv)).rep, hv, (f (mk K v hv)).rep_nonzero, (mk_rep _).symm⟩

variable {f}

/-- A frame of independent vectors is mapped to a frame of independent vectors. -/
lemma Corr.li2 {p q : V} {p' q' : W} (hp : Corr f p p') (hq : Corr f q q') (h : LI2 K p q) :
    LI2 L p' q' := by
  obtain ⟨hp0, hp'0, hp⟩ := hp
  obtain ⟨hq0, hq'0, hq⟩ := hq
  rw [li2_iff_ne hp'0 hq'0, ← hp, ← hq]
  intro heq
  exact (li2_iff_ne hp0 hq0).1 h (f.injective heq)

variable (hf : ∀ p q r, ProjCollinear p q r ↔ ProjCollinear (f p) (f q) (f r))
include hf

/-- The intersection engine: if `x` lies on the lines `p₁p₂` and `p₃p₄` (distinct lines) and `x'`
lies on the image lines, then `x ↦ x'`. -/
theorem Corr.engine {p1 p2 p3 p4 x : V} {q1 q2 q3 q4 x' : W}
    (h1 : Corr f p1 q1) (h2 : Corr f p2 q2) (h3 : Corr f p3 q3) (h4 : Corr f p4 q4)
    (l12 : LI2 K p1 p2) (l34 : LI2 K p3 p4) (hx : x ≠ 0) (hx' : x' ≠ 0)
    {a b c d : K} (e12 : x = a • p1 + b • p2) (e34 : x = c • p3 + d • p4)
    {a' b' c' d' : L} (e12' : x' = a' • q1 + b' • q2) (e34' : x' = c' • q3 + d' • q4)
    (hnc : LI3 K p1 p2 p3 ∨ LI3 K p1 p2 p4) :
    Corr f x x' := by
  have l12' : LI2 L q1 q2 := h1.li2 h2 l12
  have l34' : LI2 L q3 q4 := h3.li2 h4 l34
  obtain ⟨hp1, hq1, H1⟩ := h1
  obtain ⟨hp2, hq2, H2⟩ := h2
  obtain ⟨hp3, hq3, H3⟩ := h3
  obtain ⟨hp4, hq4, H4⟩ := h4
  have hP12 : mk K p1 hp1 ≠ mk K p2 hp2 := (li2_iff_ne hp1 hp2).1 l12
  have hQ12 : mk L q1 hq1 ≠ mk L q2 hq2 := (li2_iff_ne hq1 hq2).1 l12'
  have hQ34 : mk L q3 hq3 ≠ mk L q4 hq4 := (li2_iff_ne hq3 hq4).1 l34'
  have cx12 : ProjCollinear (mk K p1 hp1) (mk K p2 hp2) (mk K x hx) :=
    (projCollinear_iff_mk hp1 hp2 hx l12).2 ⟨a, b, e12⟩
  have cx34 : ProjCollinear (mk K p3 hp3) (mk K p4 hp4) (mk K x hx) :=
    (projCollinear_iff_mk hp3 hp4 hx l34).2 ⟨c, d, e34⟩
  have fx12 := (hf _ _ _).1 cx12
  have fx34 := (hf _ _ _).1 cx34
  rw [H1, H2] at fx12
  rw [H3, H4] at fx34
  have cx'12 : ProjCollinear (mk L q1 hq1) (mk L q2 hq2) (mk L x' hx') :=
    (projCollinear_iff_mk hq1 hq2 hx' l12').2 ⟨a', b', e12'⟩
  have cx'34 : ProjCollinear (mk L q3 hq3) (mk L q4 hq4) (mk L x' hx') :=
    (projCollinear_iff_mk hq3 hq4 hx' l34').2 ⟨c', d', e34'⟩
  have hn : ¬ (ProjCollinear (mk L q1 hq1) (mk L q2 hq2) (mk L q3 hq3) ∧
      ProjCollinear (mk L q1 hq1) (mk L q2 hq2) (mk L q4 hq4)) := by
    rintro ⟨c3, c4⟩
    rw [← H1, ← H2, ← H3] at c3
    rw [← H1, ← H2, ← H4] at c4
    have c3' := (hf _ _ _).2 c3
    have c4' := (hf _ _ _).2 c4
    rw [projCollinear_iff_mk hp1 hp2 hp3 l12] at c3'
    rw [projCollinear_iff_mk hp1 hp2 hp4 l12] at c4'
    rcases hnc with hn | hn
    · exact hn.not_mem c3'
    · exact hn.not_mem c4'
  have hu := col_unique hQ12 hQ34 hn fx12 fx34 cx'12 cx'34
  exact ⟨hx, hx', hu⟩

/-- The image of a point on the line `pq` lies on the line `p'q'`. -/
theorem Corr.linePar {p q x : V} {p' q' : W} (hp : Corr f p p') (hq : Corr f q q')
    (hpq : LI2 K p q) (hx : x ≠ 0) {a b : K} (e : x = a • p + b • q) :
    ∃ α β : L, Corr f x (α • p' + β • q') ∧ (a ≠ 0 → α ≠ 0) ∧ (b ≠ 0 → β ≠ 0) := by
  have hpq' : LI2 L p' q' := hp.li2 hq hpq
  obtain ⟨hp0, hp'0, Hp⟩ := hp
  obtain ⟨hq0, hq'0, Hq⟩ := hq
  have hcol : ProjCollinear (mk K p hp0) (mk K q hq0) (mk K x hx) :=
    (projCollinear_iff_mk hp0 hq0 hx hpq).2 ⟨a, b, e⟩
  have hcol' := (hf _ _ _).1 hcol
  rw [Hp, Hq, ← mk_rep (f (mk K x hx))] at hcol'
  obtain ⟨α, β, hy⟩ := (projCollinear_iff_mk hp'0 hq'0 (rep_nonzero _) hpq').1 hcol'
  have hy0 := rep_nonzero (f (mk K x hx))
  have hy0' : α • p' + β • q' ≠ 0 := by rw [← hy]; exact hy0
  have hcorr : Corr f x (α • p' + β • q') := by
    refine ⟨hx, hy0', ?_⟩
    rw [← mk_rep (f (mk K x hx))]
    congr 1
  have hcp : Corr f p p' := ⟨hp0, hp'0, Hp⟩
  have hcq : Corr f q q' := ⟨hq0, hq'0, Hq⟩
  refine ⟨α, β, hcorr, ?_, ?_⟩
  · intro ha hα
    subst hα
    simp only [zero_smul, zero_add] at hcorr hy0'
    have hβ : β ≠ 0 := by rintro rfl; simp at hy0'
    obtain ⟨c, -, hc⟩ := hcorr.eq_smul' (hcq.smul_right hβ)
    have := hpq a (b - c) (by
      calc a • p + (b - c) • q = (a • p + b • q) - c • q := by module
        _ = x - x := by rw [← e, ← hc]
        _ = 0 := sub_self _)
    exact ha this.1
  · intro hb hβ
    subst hβ
    simp only [zero_smul, add_zero] at hcorr hy0'
    have hα : α ≠ 0 := by rintro rfl; simp at hy0'
    obtain ⟨c, -, hc⟩ := hcorr.eq_smul' (hcp.smul_right hα)
    have := hpq (a - c) b (by
      calc (a - c) • p + b • q = (a • p + b • q) - c • p := by module
        _ = x - x := by rw [← e, ← hc]
        _ = 0 := sub_self _)
    exact hb this.2

/-- Independent triples are mapped to independent triples. -/
theorem Corr.li3 {p q r : V} {p' q' r' : W} (hp : Corr f p p') (hq : Corr f q q')
    (hr : Corr f r r') (h : LI3 K p q r) : LI3 L p' q' r' := by
  have hpq' : LI2 L p' q' := hp.li2 hq h.li2_left
  intro a b c habc
  by_cases hc : c = 0
  · subst hc
    obtain ⟨h1, h2⟩ := hpq' a b (by simpa using habc)
    exact ⟨h1, h2, rfl⟩
  · exfalso
    obtain ⟨hp0, hp'0, Hp⟩ := hp
    obtain ⟨hq0, hq'0, Hq⟩ := hq
    obtain ⟨hr0, hr'0, Hr⟩ := hr
    have hcol : ProjCollinear (mk L p' hp'0) (mk L q' hq'0) (mk L r' hr'0) :=
      (projCollinear_iff_mk hp'0 hq'0 hr'0 hpq').2
        ⟨-(c⁻¹ * a), -(c⁻¹ * b), by
          have : c • r' = -(a • p' + b • q') := eq_neg_of_add_eq_zero_right habc
          calc r' = c⁻¹ • (c • r') := by rw [smul_smul, inv_mul_cancel₀ hc, one_smul]
            _ = _ := by rw [this]; module⟩
    rw [← Hp, ← Hq, ← Hr] at hcol
    have := (projCollinear_iff_mk hp0 hq0 hr0 h.li2_left).1 ((hf _ _ _).2 hcol)
    obtain ⟨s, t, hst⟩ := this
    have := h s t (-1) (by rw [hst]; module)
    simp at this

end KLOS

end
