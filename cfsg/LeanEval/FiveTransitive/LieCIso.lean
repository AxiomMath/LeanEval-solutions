module

public import LeanEval.FiveTransitive.Lie2AIsoBound
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.Algebra.CharP.Lemmas

public section

namespace CFSG.Applications.LeanEval.FiveTransitive.SpGeo

open CFSG.Applications.LeanEval.FiveTransitive

theorem iso_bound {K : Type} [Field K] [Finite K] (h2 : (2 : K) ≠ 0)
    {W : Type} [AddCommGroup W] [Module K W] [Finite W] (b : W →ₗ[K] W →ₗ[K] K)
    (halt : ∀ u, b u u = 0) (hnd : ∀ u, u ≠ 0 → ∃ v, b u v ≠ 0)
    (D : AddSubgroup K) (hD : D ≠ ⊤) (A : AddSubgroup W)
    (hA : ∀ u ∈ A, ∀ v ∈ A, 2 * b u v ∈ D) :
    Nat.card A ^ 2 ≤ Nat.card W := by
  classical
  obtain ⟨p, hp⟩ : ∃ p, CharP K p := ⟨ringChar K, ringChar.charP K⟩
  haveI : Fact p.Prime := ⟨CharP.char_is_prime K p⟩
  haveI := hp
  letI : Algebra (ZMod p) K := (ZMod.castHom (dvd_refl p) K).toAlgebra
  letI : Module (ZMod p) W := Module.compHom W (algebraMap (ZMod p) K)
  have hsm : ∀ (c : ZMod p) (w : W), c • w = (algebraMap (ZMod p) K c) • w := fun _ _ => rfl
  -- the functional
  have hlt : AddSubgroup.toZModSubmodule p D < ⊤ := by
    rw [lt_top_iff_ne_top]
    intro h
    apply hD
    ext x
    simp only [AddSubgroup.mem_top, iff_true]
    have : x ∈ AddSubgroup.toZModSubmodule p D := by rw [h]; trivial
    exact this
  obtain ⟨f, hf0, hf⟩ := Submodule.exists_le_ker_of_lt_top _ hlt
  have hfD : ∀ x ∈ D, f x = 0 := fun x hx => hf (show x ∈ AddSubgroup.toZModSubmodule p D from hx)
  obtain ⟨x0, hx0⟩ : ∃ x, f x ≠ 0 := by
    by_contra h; push Not at h; exact hf0 (LinearMap.ext h)
  let β : W →+ W →+ ZMod p :=
    AddMonoidHom.mk' (fun v => AddMonoidHom.mk' (fun w => f (2 * b v w)) (by
      intro a c; simp [mul_add])) (by
      intro a c; ext w; simp [mul_add, add_mul])
  have hβ : ∀ v w, β v w = f (2 * b v w) := fun _ _ => rfl
  refine (iso_card_bound β ?_ ?_ A ?_).trans_eq' (by ring) |>.trans_eq (by rfl)
  · intro v hv
    by_contra hv0
    obtain ⟨u, hu⟩ := hnd v hv0
    have h2c : (2 : K) * b v u ≠ 0 := mul_ne_zero h2 hu
    have := hv ((x0 / (2 * b v u)) • u)
    rw [hβ] at this
    have e : (2 : K) * b v ((x0 / (2 * b v u)) • u) = x0 := by
      rw [map_smul, smul_eq_mul]; field_simp
    rw [e] at this
    exact hx0 this
  · intro v w h
    rw [hβ] at h ⊢
    have : b w v = - b v w := by
      have := halt (v + w)
      simp only [map_add, LinearMap.add_apply, halt] at this
      linear_combination this
    have e : (2 : K) * b w v = -((2 : K) * b v w) := by rw [this]; ring
    rw [e, map_neg, h, neg_zero]
  · intro s hs s' hs'
    rw [hβ]
    exact hfD _ (hA s hs s' hs')

end CFSG.Applications.LeanEval.FiveTransitive.SpGeo
