module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.ProjectiveGeometry.Ring

set_option maxSynthPendingDepth 3

/-!
# Transfer of the coordinate map between coordinate lines
-/

@[expose] public noncomputable section

universe u v u' v'

namespace KLOS

open Projectivization

variable {K : Type u} {L : Type u'} {V : Type v} {W : Type v'} [Field K] [Field L]
  [AddCommGroup V] [Module K V] [AddCommGroup W] [Module L W]
  {f : Projectivization K V ≃ Projectivization L W}

section
variable (hf : ∀ p q r, ProjCollinear p q r ↔ ProjCollinear (f p) (f q) (f r))
include hf

lemma Frame3.corr_sub {u v w : V} {u' v' w' : W} (F : Frame3 f u v w u' v' w') :
    Corr f (v - w) (v' - w') := by
  have li := F.li
  have li' := F.li' hf
  refine Corr.engine hf (p1 := u + v) (p2 := u + w) (p3 := v) (p4 := w)
    (q1 := u' + v') (q2 := u' + w') (q3 := v') (q4 := w') F.cuv F.cuw F.cv F.cw
    (li.li2_of 1 1 0 1 0 1 (by module) (by module) (by norm_num))
    (li.li2_of 0 1 0 0 0 1 (by module) (by module) (by norm_num))
    (li.ne_of 0 1 (-1) (by module) (by norm_num))
    (li'.ne_of 0 1 (-1) (by module) (by norm_num))
    (a := 1) (b := -1) (c := 1) (d := -1) (by module) (by module)
    (a' := 1) (b' := -1) (c' := 1) (d' := -1) (by module) (by module)
    (Or.inl (li.li3_of 1 1 0 1 0 1 0 1 0 (by module) (by module) (by module) (by norm_num)))

/-- Transfer of the coordinate map from the line `(u, w)` to the line `(u, v)`. -/
lemma Frame3.transfer {u v w : V} {u' v' w' : W} (F : Frame3 f u v w u' v' w') {σ : K → L}
    (hσ : ∀ a : K, Corr f (a • u + w) (σ a • u' + w')) (a : K) :
    Corr f (a • u + v) (σ a • u' + v') := by
  have li := F.li
  have li' := F.li' hf
  refine Corr.engine hf (p1 := a • u + w) (p2 := v - w) (p3 := u) (p4 := v)
    (q1 := σ a • u' + w') (q2 := v' - w') (q3 := u') (q4 := v') (hσ a) (F.corr_sub hf) F.cu F.cv
    (li.li2_of a 0 1 0 1 (-1) (by module) (by module) (by norm_num))
    (li.li2_of 1 0 0 0 1 0 (by module) (by module) (by norm_num))
    (li.ne_of a 1 0 (by module) (by norm_num))
    (li'.ne_of (σ a) 1 0 (by module) (by norm_num))
    (a := 1) (b := 1) (c := a) (d := 1) (by module) (by module)
    (a' := 1) (b' := 1) (c' := σ a) (d' := 1) (by module) (by module)
    (Or.inl (li.li3_of a 0 1 0 1 (-1) 1 0 0 (by module) (by module) (by module) (by norm_num)))

end

/-- Swapping the roles of the two vectors on a line. -/
lemma Corr.swap_coord {f : Projectivization K V → Projectivization L W} {u v : V} {u' v' : W}
    (hu : Corr f u u') (φ : K →+* L)
    (h : ∀ a : K, Corr f (a • u + v) (φ a • u' + v')) (a : K) :
    Corr f (a • v + u) (φ a • v' + u') := by
  by_cases ha : a = 0
  · subst ha
    simpa using hu
  · have h1 := (h a⁻¹).smul_left ha
    have hφ : φ a ≠ 0 := (map_ne_zero φ).2 ha
    have h2 := h1.smul_right hφ
    have e1 : a • (a⁻¹ • u + v) = a • v + u := by
      rw [smul_add, smul_smul, mul_inv_cancel₀ ha, one_smul, add_comm]
    have e2 : φ a • (φ a⁻¹ • u' + v') = φ a • v' + u' := by
      rw [smul_add, smul_smul, ← map_mul, mul_inv_cancel₀ ha, map_one, one_smul, add_comm]
    rwa [e1, e2] at h2

end KLOS

end
