module

public import Mathlib
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.LargeField.U.Odd.Vpart
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.LargeField.U.Sur

/-!
# Covering the vector part of the Heisenberg radicals (node `lfUO-vcover`)
-/

public section

namespace NikolovSegal.Quasisimple.LargeField.UO

open NikolovSegal.Quasisimple.Width.SU CFSG.ClassicalGroups.Unitary
  NikolovSegal.Quasisimple.LargeField.A NikolovSegal.Quasisimple.LargeField.U
open Matrix hiding J

variable {F : Type*} [Field F] {σ : F ≃+* F} {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- scalar choices for the vector part: `y = ∑ (d_k⁻¹ λ_k^ε φ_k(t_k) - t_k)`. -/
theorem vsolve : ∃ K₀ L : ℕ, ∀ (F : Type) [Field F] [Finite F] (σ : F ≃+* F),
    IsUnitaryInvolution σ → K₀ < Nat.card F → ∀ (ε : ℤ), (ε = 1 ∨ ε = -1) →
    ∀ (d : Fin (1 * L) → Fˣ) (φ : Fin (1 * L) → (F ≃+* F)),
    ∃ lam : Fin (1 * L) → Fˣ, (∀ k, σ (lam k : F) = lam k) ∧ ∀ y : F, ∃ t : Fin (1 * L) → F,
      y = ∑ k, ((d k : F)⁻¹ * (lam k : F) ^ ε * φ k (t k) - t k) := by
  obtain ⟨K₁, L₀, h⟩ := sur_classes_b 1 1
  refine ⟨K₁ ^ 2, L₀, fun F _ _ σ hσ hK ε hε d φ => ?_⟩
  have hF := natCard_eq_sq hσ
  have hKb : K₁ < Nat.card (fixSub σ) := by
    by_contra hle
    rw [not_lt] at hle
    have : Nat.card F ≤ K₁ ^ 2 := by rw [hF]; exact Nat.pow_le_pow_left hle 2
    omega
  obtain ⟨lam, hlam, hsol⟩ := h F (fixSub σ) (finrank_fixSub hσ) hKb φ
    (fun k _ => (d k : F)⁻¹) (fun k b => inv_ne_zero (d k).ne_zero)
    (fun _ _ => ε) (fun _ _ => by
      rcases hε with rfl | rfl <;> simp)
  refine ⟨fun k => Units.mk0 (lam k) (hlam k).2, fun k => (mem_fixSub.mp (hlam k).1), fun y => ?_⟩
  obtain ⟨t, ht⟩ := hsol 0 y
  exact ⟨t, by simpa using ht⟩


theorem hasV_twComm (hσ : IsUnitaryInvolution σ) (lam : Fˣ) (hlam : σ (lam : F) = lam)
    (π : StdParO σ) {x : UO σ ι} {w : ι → F} (h : HasV hσ.invol x w) :
    HasV hσ.invol (twComm (MulAut.conj (dgUO ι lam hlam) * stdAutO hσ.invol π : MulAut (UO σ ι)) x)
      (-w + fun i => (lam : F) * (π.d : F)⁻¹ * π.φ (w i)) := by
  obtain ⟨S, hS, rfl⟩ := h
  unfold twComm
  rw [conjStd_uU hσ]
  exact (HasV.inv hσ.invol ⟨S, hS, rfl⟩).mul hσ.invol ⟨_, _, rfl⟩

theorem hasW_twComm (hσ : IsUnitaryInvolution σ) (lam : Fˣ) (hlam : σ (lam : F) = lam)
    (π : StdParO σ) {x : UO σ ι} {w : ι → F} (h : HasW hσ.invol x w) :
    HasW hσ.invol (twComm (MulAut.conj (dgUO ι lam hlam) * stdAutO hσ.invol π : MulAut (UO σ ι)) x)
      (-w + fun i => (lam : F)⁻¹ * (π.d : F)⁻¹ * π.φ (w i)) := by
  obtain ⟨S, hS, rfl⟩ := h
  unfold twComm
  rw [conjStd_lU hσ]
  have := HasW.inv hσ.invol (⟨S, hS, rfl⟩ : HasW hσ.invol (lU hσ.invol w S hS) w)
  exact this.mul hσ.invol ⟨_, _, rfl⟩

theorem vblock_plus (hσ : IsUnitaryInvolution σ) [LinearOrder ι] {L : ℕ} (lam : Fin L → Fˣ)
    (hlam : ∀ k, σ (lam k : F) = lam k) (π : Fin L → StdParO σ)
    (H : ∀ y : F, ∃ t : Fin L → F, y = ∑ k, (((π k).d : F)⁻¹ * (lam k : F) * (π k).φ (t k) - t k))
    (v : ι → F) : ∃ x : Fin L → UO σ ι, HasV hσ.invol (prodFin fun k =>
      twComm (MulAut.conj (dgUO ι (lam k) (hlam k)) * stdAutO hσ.invol (π k) : MulAut (UO σ ι)) (x k)) v := by
  choose t ht using fun i => H (v i)
  have hex : ∀ k, ∃ (S : Matrix ι ι F) (h : S + cj σ S + vvs σ (fun i => t i k) = 0),
      True := fun k => by
    obtain ⟨S, hS⟩ := exists_T hσ (fun i => t i k)
    exact ⟨S, hS, trivial⟩
  choose S hS _ using hex
  refine ⟨fun k => uU hσ.invol (fun i => t i k) (S k) (hS k), ?_⟩
  have := hasV_prodFin hσ.invol (fun k => twComm (MulAut.conj (dgUO ι (lam k) (hlam k)) *
      stdAutO hσ.invol (π k) : MulAut (UO σ ι)) (uU hσ.invol (fun i => t i k) (S k) (hS k)))
    (fun k => (-(fun i => t i k) + fun i => (lam k : F) * ((π k).d : F)⁻¹ * (π k).φ (t i k)))
    (fun k => hasV_twComm hσ (lam k) (hlam k) (π k) ⟨S k, hS k, rfl⟩)
  convert this using 1
  ext i
  simp only [Finset.sum_apply, Pi.add_apply, Pi.neg_apply]
  rw [ht i]
  apply Finset.sum_congr rfl
  intro k _
  ring

theorem vblock_minus (hσ : IsUnitaryInvolution σ) [LinearOrder ι] {L : ℕ} (lam : Fin L → Fˣ)
    (hlam : ∀ k, σ (lam k : F) = lam k) (π : Fin L → StdParO σ)
    (H : ∀ y : F, ∃ t : Fin L → F, y = ∑ k, (((π k).d : F)⁻¹ * (lam k : F)⁻¹ * (π k).φ (t k) - t k))
    (v : ι → F) : ∃ x : Fin L → UO σ ι, HasW hσ.invol (prodFin fun k =>
      twComm (MulAut.conj (dgUO ι (lam k) (hlam k)) * stdAutO hσ.invol (π k) : MulAut (UO σ ι)) (x k)) v := by
  choose t ht using fun i => H (v i)
  have hex : ∀ k, ∃ (S : Matrix ι ι F) (h : S + cj σ S + vvs σ (fun i => t i k) = 0),
      True := fun k => by
    obtain ⟨S, hS⟩ := exists_T hσ (fun i => t i k)
    exact ⟨S, hS, trivial⟩
  choose S hS _ using hex
  refine ⟨fun k => lU hσ.invol (fun i => t i k) (S k) (hS k), ?_⟩
  have := hasW_prodFin hσ.invol (fun k => twComm (MulAut.conj (dgUO ι (lam k) (hlam k)) *
      stdAutO hσ.invol (π k) : MulAut (UO σ ι)) (lU hσ.invol (fun i => t i k) (S k) (hS k)))
    (fun k => (-(fun i => t i k) + fun i => (lam k : F)⁻¹ * ((π k).d : F)⁻¹ * (π k).φ (t i k)))
    (fun k => hasW_twComm hσ (lam k) (hlam k) (π k) ⟨S k, hS k, rfl⟩)
  convert this using 1
  ext i
  simp only [Finset.sum_apply, Pi.add_apply, Pi.neg_apply]
  rw [ht i]
  apply Finset.sum_congr rfl
  intro k _
  ring

end NikolovSegal.Quasisimple.LargeField.UO
