module

public import LeanEval.FiveTransitive.E6TwRad5

public section

namespace CFSG.Applications.LeanEval.FiveTransitive

open CFSG.Blueprint CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley

attribute [local instance] commutatorElement

namespace E6Tw

section Coord

variable {K : Type} [Field K] [Fintype K] (σ : K →+* K)

instance finite_ModGL : Finite (ModGL TwistTag.E6.tag K) := by
  haveI : Finite (Module.End K (RootModule TwistTag.E6.tag K)) := Module.finite_of_finite K
  infer_instance

theorem big_card : Fintype.card K * ∏ _i : Fin 20, Nat.card K ≤ Nat.card (big K).E :=
  (big K).card_E_ge (big_nd K)

/-- coordinates of an element of the big radical. -/
noncomputable def fC (g : ModGL TwistTag.E6.tag K) : Fin 20 → K := (big K).f (big_card (K := K)) g

theorem X_memE (i : Fin 20) (c : K) : X i c ∈ (big K).E := (big K).X_mem_E i c

theorem fC_X (i : Fin 20) (c : K) : fC (X i c) = Pi.single i c := (big K).f_X _ i c

theorem fC_mul {g h : ModGL TwistTag.E6.tag K} (hg : g ∈ (big K).E) (hh : h ∈ (big K).E) :
    fC (g * h) = fC g + fC h := (big K).f_mul _ hg hh

theorem Y_memE (r : Fin 20) (c : K) : Y σ r c ∈ (big K).E :=
  mul_mem (X_memE _ _) (X_memE _ _)

theorem fC_Y (r : Fin 20) (c : K) :
    fC (Y σ r c) = Pi.single r c + Pi.single (rho r) (eps K (rad r) * σ c) := by
  unfold Y
  rw [fC_mul (X_memE _ _) (X_memE _ _), fC_X, fC_X]

theorem comm_fC {g h : ModGL TwistTag.E6.tag K} (hg : g ∈ (big K).E) (hh : h ∈ (big K).E) :
    ⁅g, h⁆ = pinnedX TwistTag.E6.tag K theta ((big K).B (fC g) (fC h)) :=
  (big K).comm_formula _ hg hh

theorem B_eq (v w : Fin 20 → K) :
    (big K).B v w = ∑ k : Fin 20, (cstE k : K) * (v k * w (par k)) := by
  rfl

theorem B_single_single (k l : Fin 20) (x z : K) :
    (big K).B (Pi.single k x) (Pi.single l z) = if l = par k then (cstE k : K) * (x * z) else 0 := by
  rw [B_eq, Finset.sum_eq_single k]
  · by_cases h : l = par k
    · simp [h]
    · simp [h, Pi.single_apply]
  · intro m _ hm
    simp [Pi.single_apply, hm]
  · intro h; exact absurd (Finset.mem_univ k) h

/-- the pairing of the orbit of `a` with the orbit of `par a`. -/
@[expose] noncomputable def Sg (a : Fin 20) (c d : K) : K :=
  (cstE a : K) * (c * d) +
    (cstE (rho a) : K) * ((eps K (rad a) * σ c) * (eps K (rad (par a)) * σ d))

theorem comm_Y_Y {a : Fin 20} (hb : par a ≠ rho (par a)) (ha : rho a ≠ a)
    (c d : K) :
    ⁅Y σ a c, Y σ (par a) d⁆ = pinnedX TwistTag.E6.tag K theta (Sg σ a c d) := by
  rw [comm_fC (Y_memE σ a c) (Y_memE σ (par a) d), fC_Y, fC_Y]
  congr 1
  have hpp : par (rho a) = rho (par a) := (rho_par a).symm
  have h2 : ¬ (rho (par a) = par a) := fun h => hb h.symm
  have h3 : ¬ (par a = par (rho a)) := fun h => by
    rw [hpp] at h; exact hb h
  rw [(big K).B_add_left, (big K).B_add_right, (big K).B_add_right,
    B_single_single, B_single_single, B_single_single, B_single_single]
  simp only [if_true, h2, h3, hb, hpp, if_false, add_zero, zero_add]
  rw [Sg]

end Coord

end E6Tw

end CFSG.Applications.LeanEval.FiveTransitive
