module

public import LeanEval.Ore.Lie.ExcResidue.AdInst
public import LeanEval.Ore.Lie.ExcResidue.RealityTwo
public import LeanEval.Ore.Lie.ExcSmall.RadicalFpfGen

/-!
# Fixed-point-freeness of `π S` on the radicals for E7(2), E8(2)

Closes `fpf_E7`, `fpf_E8` of `TwoPending.lean` (statements identical, here as `fpf_E7'`, `fpf_E8'`).
-/

public noncomputable section

namespace CFSG.LeanEval.Ore.ExcResidue.TwoData

open CFSG.Blueprint CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley CFSG.LeanEval.Ore.ExcSmall
  CFSG.LeanEval.Ore.ExcResidue

variable {τ : Tag} {m : ℕ} {node : Fin m → Fin τ.rank}

theorem pi_twProd {ε : Fin (m + 1) → Fin (m + 1) → ℤ}
    {π : Matrix.SpecialLinearGroup (Fin (m + 1)) (ZMod 2) →* ModGL τ (ZMod 2)}
    (hπ : PathHomSpec node ε π) (SE : List (Fin (m + 1) × Fin (m + 1)))
    (hne : ∀ p ∈ SE, p.1 ≠ p.2) :
    π (twProd (ZMod 2) m SE) =
      pinnedWord τ (ZMod 2) (SE.map fun p => pathRoot node p.1 p.2) := by
  induction SE with
  | nil => simp [twProd, pinnedWord]
  | cons p SE ih =>
    have h1 : π (tv (ZMod 2) m p.1 p.2) = pinnedX τ (ZMod 2) (pathRoot node p.1 p.2) 1 := by
      have hp : p.1 ≠ p.2 := hne p (List.mem_cons_self ..)
      unfold tv
      rw [dif_neg hp, hπ.2 p.1 p.2 hp 1, cast_eq_one_of_sign (hπ.1 p.1 p.2), one_mul]
    have h2 := ih (fun q hq => hne q (List.mem_cons_of_mem _ hq))
    have : twProd (ZMod 2) m (p :: SE) = tv (ZMod 2) m p.1 p.2 * twProd (ZMod 2) m SE := by
      simp [twProd, List.map_cons, List.prod_cons]
    rw [this, map_mul, h1, h2]
    simp [pinnedWord, List.map_cons, List.prod_cons]

theorem fpf_E7' {ε : Fin 7 → Fin 7 → ℤ}
    {π : Matrix.SpecialLinearGroup (Fin 7) (ZMod 2) →* ModGL Tag.E7 (ZMod 2)}
    (hπ : PathHomSpec nodeE7 ε π) :
    (∀ y ∈ parabolicRadical Tag.E7 (ZMod 2) (pathSet nodeE7),
      π (twProd (ZMod 2) 6 SE7) * y = y * π (twProd (ZMod 2) 6 SE7) → y = 1) ∧
    (∀ y ∈ oppRadical Tag.E7 (ZMod 2) (pathSet nodeE7),
      π (twProd (ZMod 2) 6 SE7) * y = y * π (twProd (ZMod 2) 6 SE7) → y = 1) := by
  have hJ : pathSet nodeE7 = routePJ Tag.E7 := (routePJ_eq_pathSet (by decide)).symm
  have hne : ∀ p ∈ SE7, p.1 ≠ p.2 := fun p hp => (dsE7_nd p hp).1
  have hc : π (twProd (ZMod 2) 6 SE7) ∈ parabolicLevi Tag.E7 (ZMod 2) (routePJ Tag.E7) := by
    rw [← hJ]; exact path_hom_mem_levi isPath_E7 hπ _
  have hπS := pi_twProd hπ SE7 hne
  have hdsE : (SE7.map fun p => pathRoot nodeE7 p.1 p.2) = dsE7 := rfl
  rw [hdsE] at hπS
  rw [hJ]
  refine ⟨radical_fpf_of_graded (routePJ Tag.E7) (routePm Tag.E7) (routePm_spec Tag.E7) _ hc
    (fun d hd1 hd2 A hA hcomm => ?_), oppRadical_fpf_of_graded (routePJ Tag.E7) (routePm Tag.E7)
    (routePm_spec Tag.E7) _ hc (fun d hd1 hd2 A hA hcomm => ?_)⟩
  · rw [hπS] at hcomm
    have hd2' : d ≤ 2 := hd2
    exact hgrW_E7 d (by omega) A hA hcomm
  · rw [hπS] at hcomm
    have hd2' : d ≤ 2 := hd2
    exact hgrW_E7 (-d) (by omega) A hA hcomm

theorem fpf_E8' {ε : Fin 8 → Fin 8 → ℤ}
    {π : Matrix.SpecialLinearGroup (Fin 8) (ZMod 2) →* ModGL Tag.E8 (ZMod 2)}
    (hπ : PathHomSpec nodeE8 ε π) :
    (∀ y ∈ parabolicRadical Tag.E8 (ZMod 2) (pathSet nodeE8),
      π (twProd (ZMod 2) 7 SE8) * y = y * π (twProd (ZMod 2) 7 SE8) → y = 1) ∧
    (∀ y ∈ oppRadical Tag.E8 (ZMod 2) (pathSet nodeE8),
      π (twProd (ZMod 2) 7 SE8) * y = y * π (twProd (ZMod 2) 7 SE8) → y = 1) := by
  have hJ : pathSet nodeE8 = routePJ Tag.E8 := (routePJ_eq_pathSet (by decide)).symm
  have hne : ∀ p ∈ SE8, p.1 ≠ p.2 := fun p hp => (dsE8_nd p hp).1
  have hc : π (twProd (ZMod 2) 7 SE8) ∈ parabolicLevi Tag.E8 (ZMod 2) (routePJ Tag.E8) := by
    rw [← hJ]; exact path_hom_mem_levi isPath_E8 hπ _
  have hπS := pi_twProd hπ SE8 hne
  have hdsE : (SE8.map fun p => pathRoot nodeE8 p.1 p.2) = dsE8 := rfl
  rw [hdsE] at hπS
  rw [hJ]
  refine ⟨radical_fpf_of_graded (routePJ Tag.E8) (routePm Tag.E8) (routePm_spec Tag.E8) _ hc
    (fun d hd1 hd2 A hA hcomm => ?_), oppRadical_fpf_of_graded (routePJ Tag.E8) (routePm Tag.E8)
    (routePm_spec Tag.E8) _ hc (fun d hd1 hd2 A hA hcomm => ?_)⟩
  · rw [hπS] at hcomm
    have hd2' : d ≤ 3 := hd2
    exact hgrW_E8 d (by omega) A hA hcomm
  · rw [hπS] at hcomm
    have hd2' : d ≤ 3 := hd2
    exact hgrW_E8 (-d) (by omega) A hA hcomm

end CFSG.LeanEval.Ore.ExcResidue.TwoData
