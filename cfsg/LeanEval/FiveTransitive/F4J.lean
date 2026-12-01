module

public import LeanEval.FiveTransitive.F4I

public section

namespace CFSG.Applications.LeanEval.FiveTransitive

open CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley CFSG.LieType.Chevalley.RootOps
  CFSG.LieType.Chevalley.ExceptionalCover
open scoped commutatorElement

namespace F4C

variable {F : Type} [Field F] [CharP F 2]

/-- The permutations of the radical roots induced by the Levi simple reflections. -/
@[expose] def sg : Fin 3 → Fin 14 → Fin 14 :=
  ![![0, 1, 4, 5, 2, 3, 6, 7, 9, 8, 10, 11, 13, 12], ![0, 2, 1, 3, 4, 6, 5, 7, 8, 10, 9, 12, 11, 13],
    ![1, 0, 3, 2, 5, 4, 7, 6, 8, 9, 11, 10, 12, 13]]

/-- The coordinate permutation attached to a simple Levi root. -/
@[expose] def sc : Fin 3 → Fin 14 → Fin 14 := ![s1, s2, s3]

theorem refl_pos : ∀ (k : Fin 3) (j : Fin 14),
    reflect Tag.F4 (sidx k.val) (rp (pos1 j)) = rp (pos1 (sg k j)) := by decide +kernel

theorem refl_44 : ∀ k : Fin 3, reflect Tag.F4 (sidx k.val) (rp 44) = rp 44 := by decide +kernel

theorem sg_half : ∀ (k : Fin 3) (j : Fin 14), j.val < 8 → sg k j = sc k j ∧ (sg k j).val < 8 := by
  decide

theorem sg_cent : ∀ (k : Fin 3) (j : Fin 14), 8 ≤ j.val → 8 ≤ (sg k j).val := by decide

theorem sg_par : ∀ (k : Fin 3) (i j : Fin 14), j.val < 8 →
    (sc k i = par1 j ↔ i = par1 (sg k j)) := by decide

theorem nW_X [Fintype F] (k : Fin 3) (j : Fin 14) (a : F) :
    nW F (sidx k.val) * (f4D1 F).X j a * (nW F (sidx k.val))⁻¹ = (f4D1 F).X (sg k j) a := by
  have := nW_conj (F := F) (sidx k.val) (rp_root_pos (pos1_bounds j).1 (pos1_bounds j).2).1 a
  rw [refl_pos] at this
  exact this

theorem nW_Zc [Fintype F] (k : Fin 3) (c : F) :
    nW F (sidx k.val) * (f4D1 F).Zc c * (nW F (sidx k.val))⁻¹ = (f4D1 F).Zc c := by
  have := nW_conj (F := F) (sidx k.val) (rp_root_pos (by norm_num : 24 ≤ 44) (by norm_num)).1 c
  rw [refl_44] at this
  exact this

/-- Coordinate permutation as an additive map. -/
@[expose] def Pperm (σ : Fin 14 → Fin 14) : (Fin 14 → F) →+ (Fin 14 → F) :=
  AddMonoidHom.mk' (fun v i => v (σ i)) (fun v w => rfl)

theorem weyl_conj [Fintype F] (k : Fin 3) :
    ∀ e ∈ (f4D1 F).E, nW F (sidx k.val) * e * (nW F (sidx k.val))⁻¹ ∈ (f4D1 F).E ∧
      (f4D1 F).f (nW F (sidx k.val) * e * (nW F (sidx k.val))⁻¹) = Pperm (sc k) ((f4D1 F).f e) := by
  refine (f4D1 F).conj_closure _ (Pperm (sc k)) (fun j a => ⟨?_, ?_⟩) (fun c => ⟨?_, ?_⟩)
  · rw [nW_X]; exact (f4D1 F).X_mem_E _ _
  · rw [nW_X, (f4D1 F).f_X_eq, (f4D1 F).f_X_eq]
    funext i
    by_cases hj : j.val < 8
    · have h1 := (sg_par k i j hj)
      simp only [Pperm, AddMonoidHom.mk'_apply, Pi.single_apply]
      have hε : (f4D1 F).ε j = 1 := by simp [f4D1, mkD, hj]
      have hε' : (f4D1 F).ε (sg k j) = 1 := by simp [f4D1, mkD, (sg_half k j hj).2]
      rw [hε, hε']
      show (if i = par1 (sg k j) then _ else _) = if sc k i = par1 j then _ else _
      by_cases hi : i = par1 (sg k j)
      · rw [if_pos hi, if_pos (h1.2 hi)]
      · rw [if_neg hi, if_neg (fun h => hi (h1.1 h))]
    · have hε : (f4D1 F).ε j = 0 := by simp [f4D1, mkD, hj]
      have hε' : (f4D1 F).ε (sg k j) = 0 := by
        have := sg_cent k j (by omega)
        simp [f4D1, mkD]; omega
      simp [Pperm, hε, hε']
  · rw [nW_Zc]; exact (f4D1 F).Zc_mem_E _
  · rw [nW_Zc]
    have h0 : (f4D1 F).f ((f4D1 F).Zc c) = 0 := funext ((f4D1 F).f_Zc c)
    rw [h0, map_zero]

end F4C

end CFSG.Applications.LeanEval.FiveTransitive
