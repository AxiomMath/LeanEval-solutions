module

public import LeanEval.FiveTransitive.F4K

public section

namespace CFSG.Applications.LeanEval.FiveTransitive

open CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley CFSG.LieType.Chevalley.RootOps
  CFSG.LieType.Chevalley.ExceptionalCover
open scoped commutatorElement

namespace F4C

variable {F : Type} [Field F] [CharP F 2]

/-- Torus element scaling the central root group `x_{1232}` by `lam`. -/
noncomputable def kT1 (lam : Fˣ) : adjointGroup Tag.F4 F := torK (Pi.mulSingle (sidx 3) lam)

theorem rootChar_Z1 (lam : Fˣ) : (rootChar F (rp 44) (Pi.mulSingle (sidx 3) lam) : F) = lam := by
  rw [rootChar_single, cartan_Z1]
  simp

theorem kT1_mem_Dgrp [Fintype F] (lam : Fˣ) : kT1 (F := F) lam ∈ (f4D1 F).Dgrp := by
  refine (f4D1 F).mem_Dgrp_of _ (fun i c => ?_) (fun c => ?_)
  · have h := torK_conj (F := F) (Pi.mulSingle (sidx 3) lam)
      (rp_root_pos (pos1_bounds i).1 (pos1_bounds i).2).1 c
    change torK (Pi.mulSingle (sidx 3) lam) * pinF F (rp (pos1 i)) (Multiplicative.ofAdd c) *
      (torK (Pi.mulSingle (sidx 3) lam))⁻¹ ∈ _
    rw [h]
    exact (f4D1 F).X_mem_E i _
  · have h := torK_conj (F := F) (Pi.mulSingle (sidx 3) lam)
      (rp_root_pos (by norm_num : 24 ≤ 44) (by norm_num)).1 c
    change torK (Pi.mulSingle (sidx 3) lam) * pinF F (rp 44) (Multiplicative.ofAdd c) *
      (torK (Pi.mulSingle (sidx 3) lam))⁻¹ ∈ _
    rw [h]
    exact (f4D1 F).Zc_mem_Z _

theorem hlam1 [Fintype F] (lam : Fˣ) : ∃ k ∈ (f4D1 F).Dgrp, ∀ c : F,
    k * (f4D1 F).Zc c * k⁻¹ = (f4D1 F).Zc ((lam : F) * c) := by
  refine ⟨kT1 lam, kT1_mem_Dgrp lam, fun c => ?_⟩
  have h := torK_conj (F := F) (Pi.mulSingle (sidx 3) lam)
    (rp_root_pos (by norm_num : 24 ≤ 44) (by norm_num)).1 c
  rw [rootChar_Z1] at h
  exact h

theorem Bf_eq [Fintype F] (v w : Fin 14 → F) : (f4D1 F).B v w = Bf v w := by
  simp [HRc.B, Fin.sum_univ_succ, f4D1, mkD, par1, Bf]
  ring

end F4C

end CFSG.Applications.LeanEval.FiveTransitive
