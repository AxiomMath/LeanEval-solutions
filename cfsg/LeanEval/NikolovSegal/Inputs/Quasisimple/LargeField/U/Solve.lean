module

public import Mathlib
public import LeanEval.NikolovSegal.Inputs.Quasisimple.LargeField.U.Terms

/-!
# Solving `S = ∑ₖ (λₖ² · twM(Tₖ) − Tₖ)` coordinatewise (node `lfU-solve`)
-/

public section

namespace NikolovSegal.Quasisimple.LargeField.U

open NikolovSegal.Quasisimple.Width.SU CFSG.ClassicalGroups.Unitary
open Matrix hiding J

variable {F : Type*} [Field F] {σ : F ≃+* F} {m : ℕ}

theorem skewOff_congr (y y' : Fin m → Fin m → F) (h : ∀ a b, a < b → y a b = y' a b) :
    skewOff σ y = skewOff σ y' := by
  ext p q
  rw [skewOff_apply, skewOff_apply]
  rcases lt_trichotomy p q with hlt | heq | hgt
  · simp [hlt, h p q hlt]
  · subst heq; simp
  · simp [hgt, not_lt.mpr hgt.le, h q p hgt]

theorem smul_skewOff (c : F) (hc : σ c = c) (y : Fin m → Fin m → F) :
    c • skewOff σ y = skewOff σ (fun a b => c * y a b) := by
  ext p q
  simp only [Matrix.smul_apply, skewOff_apply, smul_eq_mul]
  rcases lt_trichotomy p q with hlt | heq | hgt
  · simp [hlt]
  · subst heq; simp
  · simp [hgt, not_lt.mpr hgt.le, hc]

theorem skewOff_sub (y y' : Fin m → Fin m → F) :
    skewOff σ (y - y') = skewOff σ y - skewOff σ y' := by
  ext p q
  simp only [skewOff_apply, Pi.sub_apply, Matrix.sub_apply, map_sub]
  split_ifs <;> ring

theorem off_solve (hσ : ∀ x, σ (σ x) = x) {L : ℕ} (d : Fin L → Fin m → F) (φ : Fin L → F ≃+* F)
    (hφ : ∀ k x, φ k (σ x) = σ (φ k x)) (lam : Fin L → F) (hlam : ∀ k, σ (lam k) = lam k)
    (H : ∀ a b : Fin m, a < b → ∀ y : F, ∃ t : Fin L → F,
      y = ∑ k, (d k a * σ (d k b) * lam k ^ 2 * φ k (t k) - t k))
    (y : Fin m → Fin m → F) :
    ∃ t : Fin L → Fin m → Fin m → F,
      ∑ k, (lam k ^ 2 • twM σ (d k) (φ k) (skewOff σ (t k)) - skewOff σ (t k)) =
        skewOff σ y := by
  choose tt htt using H
  refine ⟨fun k a b => if h : a < b then tt a b h (y a b) k else 0, ?_⟩
  have hk : ∀ k, lam k ^ 2 • twM σ (d k) (φ k) (skewOff σ (fun a b =>
      if h : a < b then tt a b h (y a b) k else 0)) - skewOff σ (fun a b =>
      if h : a < b then tt a b h (y a b) k else 0) =
      skewOff σ (fun a b => lam k ^ 2 * (d k a * σ (d k b) * φ k
          (if h : a < b then tt a b h (y a b) k
        else 0)) - (if h : a < b then tt a b h (y a b) k else 0)) := by
    intro k
    rw [twM_skewOff hσ (d k) (φ k) (hφ k), smul_skewOff _ (by rw [map_pow, hlam k])]
    rw [← skewOff_sub]
    rfl
  simp only [hk]
  rw [← skewOff_sum]
  apply skewOff_congr
  intro a b hab
  rw [Finset.sum_apply]
  simp only [Finset.sum_apply]
  simp only [dif_pos hab]
  calc _ = ∑ k, (d k a * σ (d k b) * lam k ^ 2 * φ k (tt a b hab (y a b) k) - tt a b hab (y a b) k)
      := by
        apply Finset.sum_congr rfl; intro k _; ring
    _ = y a b := (htt a b hab (y a b)).symm

theorem diag_solve {L : ℕ} (d : Fin L → Fin m → F) (φ : Fin L → F ≃+* F) (lam : Fin L → F)
    (H : ∀ a : Fin m, ∀ z : F, σ z = - z → ∃ t : Fin L → F, (∀ k, σ (t k) = - t k) ∧
      z = ∑ k, (d k a * σ (d k a) * lam k ^ 2 * φ k (t k) - t k))
    (z : Fin m → F) (hz : ∀ a, σ (z a) = - z a) :
    ∃ t : Fin L → Fin m → F, (∀ k a, σ (t k a) = - t k a) ∧
      ∑ k, (lam k ^ 2 • twM σ (d k) (φ k) (skewDiag (t k)) - skewDiag (t k)) = skewDiag z := by
  choose tt htt1 htt2 using H
  refine ⟨fun k a => tt a (z a) (hz a) k, fun k a => htt1 a (z a) (hz a) k, ?_⟩
  have hk : ∀ k, lam k ^ 2 • twM σ (d k) (φ k) (skewDiag (fun a => tt a (z a) (hz a) k)) -
      skewDiag (fun a => tt a (z a) (hz a) k) =
      skewDiag (fun a => lam k ^ 2 * (d k a * σ (d k a) * φ k (tt a (z a) (hz a) k)) -
        tt a (z a) (hz a) k) := by
    intro k
    rw [twM_skewDiag]
    ext p q
    simp only [skewDiag, Matrix.smul_apply, Matrix.sub_apply, Matrix.diagonal_apply]
    by_cases h : p = q
    · subst h; simp
    · simp [h]
  simp only [hk]
  rw [← skewDiag_sum]
  congr 1
  funext a
  rw [Finset.sum_apply]
  calc _ = ∑ k, (d k a * σ (d k a) * lam k ^ 2 * φ k (tt a (z a) (hz a) k) - tt a (z a) (hz a) k) :=
      by
        apply Finset.sum_congr rfl; intro k _; ring
    _ = z a := (htt2 a (z a) (hz a)).symm

end NikolovSegal.Quasisimple.LargeField.U
