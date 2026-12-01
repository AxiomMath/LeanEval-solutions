module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.ProjectiveGeometry.LocalCorr
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.ProjectiveGeometry.Ring

set_option maxSynthPendingDepth 3

/-!
# Local version of the ring homomorphism lemmas

Frames for a map `φ` that is only controlled on the lines of `L`: every use of the intersection
engine is accompanied by the hypothesis that the two lines involved are good.
-/

@[expose] public noncomputable section

universe u u' v v'

namespace KLOS

open Projectivization

variable {k₁ : Type u} {k₂ : Type u'} {V₁ : Type v} {V₂ : Type v'} [Field k₁] [Field k₂]
  [AddCommGroup V₁] [Module k₁ V₁] [AddCommGroup V₂] [Module k₂ V₂]
  {φ : Projectivization k₁ V₁ → Projectivization k₂ V₂} {L : Set (Submodule k₁ V₁)}

/-- A frame of three vectors with prescribed images, for a partially controlled map. -/
structure LFrame (φ : Projectivization k₁ V₁ → Projectivization k₂ V₂) (u v w : V₁)
    (u' v' w' : V₂) : Prop where
  li : LI3 k₁ u v w
  li' : LI3 k₂ u' v' w'
  cu : Corr φ u u'
  cv : Corr φ v v'
  cw : Corr φ w w'
  cuv : Corr φ (u + v) (u' + v')
  cuw : Corr φ (u + w) (u' + w')
  cvw : Corr φ (v + w) (v' + w')

namespace LFrame

variable (D : LineData φ L) {u v w : V₁} {u' v' w' : V₂} (F : LFrame φ u v w u' v' w')
include D F

lemma corr_sub (gA : GoodPair L (u + v) (u + w)) (gB : GoodPair L v w) :
    Corr φ (v - w) (v' - w') := by
  have li := F.li
  have li' := F.li'
  refine D.engine F.cuv F.cuw F.cv F.cw gA gB
    (li.ne_of 0 1 (-1) (by module) (by norm_num))
    (li'.ne_of 0 1 (-1) (by module) (by norm_num))
    (a := 1) (b := -1) (c := 1) (d := -1) (by module) (by module)
    (a' := 1) (b' := -1) (c' := 1) (d' := -1) (by module) (by module)
    (Or.inl (li.li3_of 1 1 0 1 0 1 0 1 0 (by module) (by module) (by module) (by norm_num)))

/-- Transfer of the coordinate map from the line `(u, w)` to the line `(u, v)`. -/
lemma transfer {σ : k₁ → k₂} (hσ : ∀ a : k₁, Corr φ (a • u + w) (σ a • u' + w')) (a : k₁)
    (gA : GoodPair L (u + v) (u + w)) (gB : GoodPair L v w)
    (gC : GoodPair L (a • u + w) (v - w)) (gD : GoodPair L u v) :
    Corr φ (a • u + v) (σ a • u' + v') := by
  have li := F.li
  have li' := F.li'
  refine D.engine (hσ a) (F.corr_sub D gA gB) F.cu F.cv gC gD
    (li.ne_of a 1 0 (by module) (by norm_num))
    (li'.ne_of (σ a) 1 0 (by module) (by norm_num))
    (a := 1) (b := 1) (c := a) (d := 1) (by module) (by module)
    (a' := 1) (b' := 1) (c' := σ a) (d' := 1) (by module) (by module)
    (Or.inl (li.li3_of a 0 1 0 1 (-1) 1 0 0 (by module) (by module) (by module) (by norm_num)))

variable {σ : k₁ → k₂} (hσ : ∀ a : k₁, Corr φ (a • u + w) (σ a • u' + w'))
include hσ

lemma sigma_one : σ 1 = 1 := by
  have h1 := hσ 1
  rw [one_smul] at h1
  exact Corr.unique_pair (p := u) (q := w) F.li'.li2_outer h1 (by simpa using F.cuw)

lemma sigma_S (b : k₁) (g1 : GoodPair L (v + w) u) (g2 : GoodPair L v (b • u + w)) :
    Corr φ (b • u + v + w) (σ b • u' + v' + w') := by
  have li := F.li
  have li' := F.li'
  refine D.engine F.cvw F.cu F.cv (hσ b) g1 g2
    (li.ne_of b 1 1 (by module) (by norm_num))
    (li'.ne_of (σ b) 1 1 (by module) (by norm_num))
    (a := 1) (b := b) (c := 1) (d := 1) (by module) (by module)
    (a' := 1) (b' := σ b) (c' := 1) (d' := 1) (by module) (by module)
    (Or.inl (li.li3_of 0 1 1 1 0 0 0 1 0 (by module) (by module) (by module) (by norm_num)))

lemma sigma_M (a : k₁) (g1 : GoodPair L (v + w) (a • u + w)) (g2 : GoodPair L u v) :
    Corr φ (v - a • u) (v' - σ a • u') := by
  have li := F.li
  have li' := F.li'
  refine D.engine F.cvw (hσ a) F.cu F.cv g1 g2
    (li.ne_of (-a) 1 0 (by module) (by norm_num))
    (li'.ne_of (-σ a) 1 0 (by module) (by norm_num))
    (a := 1) (b := -1) (c := -a) (d := 1) (by module) (by module)
    (a' := 1) (b' := -1) (c' := -σ a) (d' := 1) (by module) (by module)
    (Or.inl (li.li3_of 0 1 1 a 0 1 1 0 0 (by module) (by module) (by module) (by norm_num)))

lemma sigma_add (a b : k₁) (g1 : GoodPair L (v + w) u) (g2 : GoodPair L v (b • u + w))
    (g3 : GoodPair L (v + w) (a • u + w)) (g4 : GoodPair L u v)
    (g5 : GoodPair L (b • u + v + w) (v - a • u)) (g6 : GoodPair L u w) :
    σ (a + b) = σ a + σ b := by
  have li := F.li
  have li' := F.li'
  have hT : Corr φ ((a + b) • u + w) ((σ a + σ b) • u' + w') := by
    refine D.engine (F.sigma_S D hσ b g1 g2) (F.sigma_M D hσ a g3 g4) F.cu F.cw g5 g6
      (li.ne_of (a + b) 0 1 (by module) (by norm_num))
      (li'.ne_of (σ a + σ b) 0 1 (by module) (by norm_num))
      (a := 1) (b := -1) (c := a + b) (d := 1) (by module) (by module)
      (a' := 1) (b' := -1) (c' := σ a + σ b) (d' := 1) (by module) (by module)
      (Or.inl (li.li3_of b 1 1 (-a) 1 0 1 0 0 (by module) (by module) (by module) (by norm_num)))
  exact Corr.unique_pair (p := u) (q := w) li'.li2_outer (hσ (a + b)) hT

lemma sigma_mul (a b : k₁) (g1 : GoodPair L (v + w) u) (g2 : GoodPair L v (b • u + w))
    (gM : a ≠ 1 → GoodPair L (v + w) u ∧ GoodPair L v ((1 : k₁) • u + w) ∧
      GoodPair L (u + v + w) (a • u + w) ∧ GoodPair L v w)
    (g5 : GoodPair L (b • u + v + w) (a • v + (a - 1) • w)) (g6 : GoodPair L u w) :
    σ (a * b) = σ a * σ b := by
  have li := F.li
  have li' := F.li'
  have h1 := F.sigma_one D hσ
  have hM : Corr φ (a • v + (a - 1) • w) (σ a • v' + (σ a - 1) • w') := by
    by_cases ha : a = 1
    · subst ha
      have e1 : (1 : k₁) • v + (1 - 1 : k₁) • w = v := by simp
      have e2 : σ 1 • v' + (σ 1 - 1) • w' = v' := by rw [h1]; simp
      rw [e1, e2]; exact F.cv
    · obtain ⟨gm1, gm2, gm3, gm4⟩ := gM ha
      have hS : Corr φ (u + v + w) (u' + v' + w') := by
        have := F.sigma_S D hσ 1 gm1 gm2
        rwa [h1, one_smul, one_smul] at this
      have hne : a ≠ 0 ∨ a - 1 ≠ 0 := by
        by_cases ha0 : a = 0
        · right; simp [ha0]
        · left; exact ha0
      have hne' : σ a ≠ 0 ∨ σ a - 1 ≠ 0 := by
        by_cases ha0 : σ a = 0
        · right; simp [ha0]
        · left; exact ha0
      refine D.engine hS (hσ a) F.cv F.cw gm3 gm4
        (li.ne_of 0 a (a - 1) (by module)
          (by rcases hne with h | h; exacts [Or.inr (Or.inl h), Or.inr (Or.inr h)]))
        (li'.ne_of 0 (σ a) (σ a - 1) (by module)
          (by rcases hne' with h | h; exacts [Or.inr (Or.inl h), Or.inr (Or.inr h)]))
        (a := a) (b := -1) (c := a) (d := a - 1) (by module) (by module)
        (a' := σ a) (b' := -1) (c' := σ a) (d' := σ a - 1) (by module) (by module)
        (Or.inl (li.li3_of 1 1 1 a 0 1 0 1 0 (by module) (by module) (by module)
          (by intro h; apply ha; linear_combination h)))
  have hT : Corr φ ((a * b) • u + w) ((σ a * σ b) • u' + w') := by
    refine D.engine (F.sigma_S D hσ b g1 g2) hM F.cu F.cw g5 g6
      (li.ne_of (a * b) 0 1 (by module) (by norm_num))
      (li'.ne_of (σ a * σ b) 0 1 (by module) (by norm_num))
      (a := a) (b := -1) (c := a * b) (d := 1) (by module) (by module)
      (a' := σ a) (b' := -1) (c' := σ a * σ b) (d' := 1) (by module) (by module)
      (Or.inl (li.li3_of b 1 1 0 a (a - 1) 1 0 0 (by module) (by module) (by module)
        (by ring_nf; simp)))
  exact Corr.unique_pair (p := u) (q := w) li'.li2_outer (hσ (a * b)) hT

end LFrame

/-- Given a hub vector `u` and good pair `(u, v)`, the image of `v` can be normalised. -/
lemma LineData.exists_hub_image (D : LineData φ L) {u v : V₁} {u' : V₂} (hu : Corr φ u u')
    (gUV : GoodPair L u v) : ∃ v', Corr φ v v' ∧ Corr φ (u + v) (u' + v') := by
  have hv0 : v ≠ 0 := gUV.1.ne_zero_right
  obtain ⟨v'', hv''⟩ : ∃ v'', Corr φ v v'' :=
    ⟨(φ (Projectivization.mk k₁ v hv0)).rep, hv0, rep_nonzero _, (mk_rep _).symm⟩
  have hx : u + v ≠ 0 := fun h => by
    have := gUV.1 1 1 (by simpa using h); simp at this
  obtain ⟨α, β, hc, hα, hβ⟩ := D.linePar (x := u + v) gUV hu hv'' hx
    (a := 1) (b := 1) (by module)
  have hα' := hα one_ne_zero
  have hβ' := hβ one_ne_zero
  refine ⟨(α⁻¹ * β) • v'', hv''.smul_right (mul_ne_zero (inv_ne_zero hα') hβ'), ?_⟩
  have := hc.smul_right (inv_ne_zero hα')
  rwa [smul_add, smul_smul, smul_smul, inv_mul_cancel₀ hα', one_smul] at this

lemma LFrame.of_hub (D : LineData φ L) {u v w : V₁} {u' v' w' : V₂} (hu : Corr φ u u')
    (hv : Corr φ v v') (hw : Corr φ w w') (huv : Corr φ (u + v) (u' + v'))
    (huw : Corr φ (u + w) (u' + w')) (li : LI3 k₁ u v w) (gUW : GoodPair L u w)
    (g1 : GoodPair L (u + v) w) (g2 : GoodPair L (u + w) v)
    (g3 : GoodPair L (u + v + w) u) (g4 : GoodPair L v w) : LFrame φ u v w u' v' w' := by
  have li' : LI3 k₂ u' v' w' := (D.li3 gUW hu hw hv li.swap23).swap23
  have hT : Corr φ (u + v + w) (u' + v' + w') := by
    refine D.engine huv hw huw hv g1 g2
      (li.ne_of 1 1 1 (by module) (by norm_num))
      (li'.ne_of 1 1 1 (by module) (by norm_num))
      (a := 1) (b := 1) (c := 1) (d := 1) (by module) (by module)
      (a' := 1) (b' := 1) (c' := 1) (d' := 1) (by module) (by module)
      (Or.inl (li.li3_of 1 1 0 0 0 1 1 0 1 (by module) (by module) (by module) (by norm_num)))
  have hvw : Corr φ (v + w) (v' + w') := by
    refine D.engine hT hu hv hw g3 g4
      (li.ne_of 0 1 1 (by module) (by norm_num))
      (li'.ne_of 0 1 1 (by module) (by norm_num))
      (a := 1) (b := -1) (c := 1) (d := 1) (by module) (by module)
      (a' := 1) (b' := -1) (c' := 1) (d' := 1) (by module) (by module)
      (Or.inl (li.li3_of 1 1 1 1 0 0 0 1 0 (by module) (by module) (by module) (by norm_num)))
  exact ⟨li, li', hu, hv, hw, huv, huw, hvw⟩

lemma LFrame.exists_of_hub (D : LineData φ L) {u v w : V₁} {u' w' : V₂} (hu : Corr φ u u')
    (hw : Corr φ w w')
    (huw : Corr φ (u + w) (u' + w')) (li : LI3 k₁ u v w) (gUW : GoodPair L u w)
    (gUV : GoodPair L u v) (g1 : GoodPair L (u + v) w) (g2 : GoodPair L (u + w) v)
    (g3 : GoodPair L (u + v + w) u) (g4 : GoodPair L v w) :
    ∃ v', LFrame φ u v w u' v' w' := by
  obtain ⟨v', hv', huv⟩ := D.exists_hub_image hu gUV
  exact ⟨v', LFrame.of_hub D hu hv' hw huv huw li gUW g1 g2 g3 g4⟩
