module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.ProjectiveGeometry.Corr

set_option maxSynthPendingDepth 3

/-!
# The coordinate map on a line is a ring homomorphism

Given a frame `u, v, w` of three independent vectors with images `u', v', w'`, such that the six
vectors `u, v, w, u+v, u+w, v+w` go to `u', v', w', u'+v', u'+w', v'+w'`, the function `σ`
defined by `f [a u + w] = [σ a u' + w']` is a ring homomorphism. The proof uses the
intersection engine with Desargues-type constructions of the sum and the product.
-/

@[expose] public noncomputable section

universe u v u' v'

namespace KLOS

open Projectivization

variable {K : Type u} {L : Type u'} {V : Type v} {W : Type v'} [Field K] [Field L]
  [AddCommGroup V] [Module K V] [AddCommGroup W] [Module L W]

/-- A frame of three vectors with prescribed images. -/
structure Frame3 (f : Projectivization K V ≃ Projectivization L W) (u v w : V) (u' v' w' : W) :
    Prop where
  li : LI3 K u v w
  cu : Corr f u u'
  cv : Corr f v v'
  cw : Corr f w w'
  cuv : Corr f (u + v) (u' + v')
  cuw : Corr f (u + w) (u' + w')
  cvw : Corr f (v + w) (v' + w')

variable {f : Projectivization K V ≃ Projectivization L W}

lemma Corr.unique_pair {f : Projectivization K V → Projectivization L W} {p q : V} {p' q' : W}
    {x : V} {s t : L}
    (hli : LI2 L p' q') (h1 : Corr f x (s • p' + q')) (h2 : Corr f x (t • p' + q')) : s = t := by
  obtain ⟨c, hc, e⟩ := h1.eq_smul h2
  have := hli (s - c * t) (1 - c) (by
    calc (s - c * t) • p' + (1 - c) • q' = (s • p' + q') - c • (t • p' + q') := by module
      _ = 0 := by rw [e]; exact sub_self _)
  have hc1 : c = 1 := by linear_combination -this.2
  have := this.1
  rw [hc1] at this
  linear_combination this

section
variable (hf : ∀ p q r, ProjCollinear p q r ↔ ProjCollinear (f p) (f q) (f r))
include hf

lemma Frame3.li' {u v w : V} {u' v' w' : W} (F : Frame3 f u v w u' v' w') : LI3 L u' v' w' :=
  F.cu.li3 hf F.cv F.cw F.li

variable {u v w : V} {u' v' w' : W} (F : Frame3 f u v w u' v' w') {σ : K → L}
  (hσ : ∀ a : K, Corr f (a • u + w) (σ a • u' + w'))
include F hσ

lemma Frame3.sigma_one : σ 1 = 1 := by
  have h1 := hσ 1
  rw [one_smul] at h1
  exact Corr.unique_pair (p := u) (q := w) (F.li' hf).li2_outer h1 (by simpa using F.cuw)

lemma Frame3.sigma_S (b : K) : Corr f (b • u + v + w) (σ b • u' + v' + w') := by
  have li := F.li
  have li' := F.li' hf
  refine Corr.engine hf (p1 := v + w) (p2 := u) (p3 := v) (p4 := b • u + w)
    (q1 := v' + w') (q2 := u') (q3 := v') (q4 := σ b • u' + w') F.cvw F.cu F.cv (hσ b)
    (li.li2_of 0 1 1 1 0 0 (by module) (by module) (by norm_num))
    (li.li2_of 0 1 0 b 0 1 (by module) (by module) (by norm_num))
    (li.ne_of b 1 1 (by module) (by norm_num))
    (li'.ne_of (σ b) 1 1 (by module) (by norm_num))
    (a := 1) (b := b) (c := 1) (d := 1) (by module) (by module)
    (a' := 1) (b' := σ b) (c' := 1) (d' := 1) (by module) (by module)
    (Or.inl (li.li3_of 0 1 1 1 0 0 0 1 0 (by module) (by module) (by module) (by norm_num)))

lemma Frame3.sigma_M (a : K) : Corr f (v - a • u) (v' - σ a • u') := by
  have li := F.li
  have li' := F.li' hf
  refine Corr.engine hf (p1 := v + w) (p2 := a • u + w) (p3 := u) (p4 := v)
    (q1 := v' + w') (q2 := σ a • u' + w') (q3 := u') (q4 := v') F.cvw (hσ a) F.cu F.cv
    (li.li2_of 0 1 1 a 0 1 (by module) (by module) (by norm_num))
    (li.li2_of 1 0 0 0 1 0 (by module) (by module) (by norm_num))
    (li.ne_of (-a) 1 0 (by module) (by norm_num))
    (li'.ne_of (-σ a) 1 0 (by module) (by norm_num))
    (a := 1) (b := -1) (c := -a) (d := 1) (by module) (by module)
    (a' := 1) (b' := -1) (c' := -σ a) (d' := 1) (by module) (by module)
    (Or.inl (li.li3_of 0 1 1 a 0 1 1 0 0 (by module) (by module) (by module) (by norm_num)))

lemma Frame3.sigma_add (a b : K) : σ (a + b) = σ a + σ b := by
  have li := F.li
  have li' := F.li' hf
  have hT : Corr f ((a + b) • u + w) ((σ a + σ b) • u' + w') := by
    refine Corr.engine hf (p1 := b • u + v + w) (p2 := v - a • u) (p3 := u) (p4 := w)
      (q1 := σ b • u' + v' + w') (q2 := v' - σ a • u') (q3 := u') (q4 := w')
      (F.sigma_S hf hσ b) (F.sigma_M hf hσ a) F.cu F.cw
      (li.li2_of b 1 1 (-a) 1 0 (by module) (by module) (by norm_num))
      (li.li2_of 1 0 0 0 0 1 (by module) (by module) (by norm_num))
      (li.ne_of (a + b) 0 1 (by module) (by norm_num))
      (li'.ne_of (σ a + σ b) 0 1 (by module) (by norm_num))
      (a := 1) (b := -1) (c := a + b) (d := 1) (by module) (by module)
      (a' := 1) (b' := -1) (c' := σ a + σ b) (d' := 1) (by module) (by module)
      (Or.inl (li.li3_of b 1 1 (-a) 1 0 1 0 0 (by module) (by module) (by module) (by norm_num)))
  exact Corr.unique_pair (p := u) (q := w) li'.li2_outer (hσ (a + b)) hT

lemma Frame3.sigma_mul (a b : K) : σ (a * b) = σ a * σ b := by
  have li := F.li
  have li' := F.li' hf
  have h1 := F.sigma_one hf hσ
  have hS : Corr f (u + v + w) (u' + v' + w') := by
    have := F.sigma_S hf hσ 1
    rwa [h1, one_smul, one_smul] at this
  have hM : Corr f (a • v + (a - 1) • w) (σ a • v' + (σ a - 1) • w') := by
    by_cases ha : a = 1
    · subst ha
      have e1 : (1 : K) • v + (1 - 1 : K) • w = v := by simp
      have e2 : σ 1 • v' + (σ 1 - 1) • w' = v' := by rw [h1]; simp
      rw [e1, e2]; exact F.cv
    · have hne : a ≠ 0 ∨ a - 1 ≠ 0 := by
        by_cases ha0 : a = 0
        · right; simp [ha0]
        · left; exact ha0
      have hne' : σ a ≠ 0 ∨ σ a - 1 ≠ 0 := by
        by_cases ha0 : σ a = 0
        · right; simp [ha0]
        · left; exact ha0
      refine Corr.engine hf (p1 := u + v + w) (p2 := a • u + w) (p3 := v) (p4 := w)
        (q1 := u' + v' + w') (q2 := σ a • u' + w') (q3 := v') (q4 := w') hS (hσ a) F.cv F.cw
        (li.li2_of 1 1 1 a 0 1 (by module) (by module) (by norm_num))
        (li.li2_of 0 1 0 0 0 1 (by module) (by module) (by norm_num))
        (li.ne_of 0 a (a - 1) (by module)
          (by rcases hne with h | h; exacts [Or.inr (Or.inl h), Or.inr (Or.inr h)]))
        (li'.ne_of 0 (σ a) (σ a - 1) (by module)
          (by rcases hne' with h | h; exacts [Or.inr (Or.inl h), Or.inr (Or.inr h)]))
        (a := a) (b := -1) (c := a) (d := a - 1) (by module) (by module)
        (a' := σ a) (b' := -1) (c' := σ a) (d' := σ a - 1) (by module) (by module)
        (Or.inl (li.li3_of 1 1 1 a 0 1 0 1 0 (by module) (by module) (by module)
          (by intro h; apply ha; linear_combination h)))
  have hT : Corr f ((a * b) • u + w) ((σ a * σ b) • u' + w') := by
    refine Corr.engine hf (p1 := b • u + v + w) (p2 := a • v + (a - 1) • w) (p3 := u) (p4 := w)
      (q1 := σ b • u' + v' + w') (q2 := σ a • v' + (σ a - 1) • w') (q3 := u') (q4 := w')
      (F.sigma_S hf hσ b) hM F.cu F.cw
      (li.li2_of b 1 1 0 a (a - 1) (by module) (by module) (by ring_nf; simp))
      (li.li2_of 1 0 0 0 0 1 (by module) (by module) (by norm_num))
      (li.ne_of (a * b) 0 1 (by module) (by norm_num))
      (li'.ne_of (σ a * σ b) 0 1 (by module) (by norm_num))
      (a := a) (b := -1) (c := a * b) (d := 1) (by module) (by module)
      (a' := σ a) (b' := -1) (c' := σ a * σ b) (d' := 1) (by module) (by module)
      (Or.inl (li.li3_of b 1 1 0 a (a - 1) 1 0 0 (by module) (by module) (by module)
        (by ring_nf; simp)))
  exact Corr.unique_pair (p := u) (q := w) li'.li2_outer (hσ (a * b)) hT

/-- The coordinate function is a ring homomorphism. -/
lemma Frame3.exists_ringHom : ∃ φ : K →+* L, ∀ a, φ a = σ a :=
  ⟨{ toFun := σ
     map_one' := F.sigma_one hf hσ
     map_mul' := F.sigma_mul hf hσ
     map_zero' := by
       have := F.sigma_add hf hσ 0 0
       simpa using this
     map_add' := F.sigma_add hf hσ }, fun _ => rfl⟩

end

end KLOS

end
