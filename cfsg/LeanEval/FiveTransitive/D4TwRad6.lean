module

public import LeanEval.FiveTransitive.D4TwRad5

public section

namespace CFSG.Applications.LeanEval.FiveTransitive

open CFSG.Blueprint CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley

attribute [local instance] commutatorElement

namespace D4Tw

section Coord

variable {K : Type} [Field K] [Fintype K] (σ : K →+* K)

instance finite_ModGL : Finite (ModGL TwistTag.D4.tag K) := by
  haveI : Finite (Module.End K (RootModule TwistTag.D4.tag K)) := Module.finite_of_finite K
  infer_instance

theorem big_card : Fintype.card K * ∏ _i : Fin 8, Nat.card K ≤ Nat.card (big K).E :=
  (big K).card_E_ge (big_nd K)

/-- coordinates of an element of the big radical. -/
noncomputable def fC (g : ModGL TwistTag.D4.tag K) : Fin 8 → K := (big K).f (big_card (K := K)) g

theorem X_memE (i : Fin 8) (c : K) : X i c ∈ (big K).E := (big K).X_mem_E i c

theorem fC_X (i : Fin 8) (c : K) : fC (X i c) = Pi.single i c := (big K).f_X _ i c

theorem fC_mul {g h : ModGL TwistTag.D4.tag K} (hg : g ∈ (big K).E) (hh : h ∈ (big K).E) :
    fC (g * h) = fC g + fC h := (big K).f_mul _ hg hh

theorem Y_memE (m : Fin 8) (c : K) : Y σ m c ∈ (big K).E :=
  mul_mem (mul_mem (X_memE _ _) (X_memE _ _)) (X_memE _ _)

theorem fC_Y (m : Fin 8) (c : K) :
    fC (Y σ m c) = Pi.single m c + Pi.single (rho m) (a1 K m * σ c) +
      Pi.single (rho (rho m)) (a2 K m * σ (σ c)) := by
  unfold Y
  rw [fC_mul (mul_mem (X_memE _ _) (X_memE _ _)) (X_memE _ _), fC_mul (X_memE _ _) (X_memE _ _),
    fC_X, fC_X, fC_X]

theorem comm_fC {g h : ModGL TwistTag.D4.tag K} (hg : g ∈ (big K).E) (hh : h ∈ (big K).E) :
    ⁅g, h⁆ = pinnedX TwistTag.D4.tag K theta ((big K).B (fC g) (fC h)) :=
  (big K).comm_formula _ hg hh

theorem B_eq (v w : Fin 8 → K) :
    (big K).B v w = ∑ k : Fin 8, (cst k : K) * (v k * w (par k)) := by
  rfl

theorem Sab_formula (c d : K) :
    (big K).B (fC (Y σ 2 c)) (fC (Y σ 5 d)) =
      (cst 2 : K) * (c * (a1 K 5 * σ d)) + (cst 3 : K) * ((a1 K 2 * σ c) * (a2 K 5 * σ (σ d))) +
        (cst 4 : K) * ((a2 K 2 * σ (σ c)) * d) := by
  rw [B_eq, fC_Y, fC_Y]
  simp [Fin.sum_univ_eight, Pi.single_apply, rho, par]

end Coord

end D4Tw

end CFSG.Applications.LeanEval.FiveTransitive
