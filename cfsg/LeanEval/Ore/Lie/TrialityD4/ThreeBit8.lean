module

public import LeanEval.Ore.Lie.TrialityD4.ThreeBit7

/-!
# ³D₄(3) bit route, P4c: the pivot at the short node, and the bit-good big cell
-/

public noncomputable section

namespace CFSG.LeanEval.Ore.TrialityD4Core

open CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley CFSG.LieType.Steinberg CFSG.LieType.CurtisTits
  CFSG.LieType.Steinberg.TwistedD4 CFSG.LieType.RootSystem CFSG.LieType.Universal
  CFSG.LieType.SpecialLinear CFSG.ClassicalInvolution.G2D4Models

variable {K : Type} [Field K] [Finite K] {σ : K →+* K} (hσ : ∀ c, σ (σ (σ c)) = c)

theorem coe_neg_one_unit : (((-1 : (fixedField σ)ˣ) : fixedField σ) : K) = -1 := by simp

theorem Sα_mul (a : (fixedField σ)ˣ) (l w : Kˣ) :
    Sα σ a (l * w) = Sα σ a w * (Nm σ l)⁻¹ := by
  have : ((l * w : Kˣ) : K) * σ ((l * w : Kˣ) : K) * σ (σ ((l * w : Kˣ) : K)) =
      (((l : K) * σ l * σ (σ l)) * ((w : K) * σ w * σ (σ w))) := by
    simp only [Units.val_mul, map_mul]; ring
  simp only [Sα, this, mul_inv, Nm]; ring

theorem Sα_bad (hFr : ∀ c, σ c = c ^ 3) (hcard : Nat.card K = 27) (hq3 : Nat.card (fixedField σ) = 3)
    {a : (fixedField σ)ˣ} (ha : a = -1) (w : Kˣ) : Sα σ a w = 1 ∨ Sα σ a w = -1 := by
  have h2 : (((a : fixedField σ) : K)) ^ 2 = 1 := by
    rw [ha, coe_neg_one_unit]; ring
  have hs : Sα σ a w = (Nm σ w)⁻¹ := by
    simp only [Sα, h2, one_mul]; rfl
  rw [hs]
  rcases Nm_pm hFr hcard w with h | h
  · left; rw [h]; simp
  · right; rw [h]; simp

end CFSG.LeanEval.Ore.TrialityD4Core
