module

public import LeanEval.FiveTransitive.F4R11

public section

namespace CFSG.Applications.LeanEval.FiveTransitive.F4Ree

open CFSG.Blueprint CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley CFSG.LieType.Chevalley.RootOps
open CFSG.LieType.Ree CFSG.LieType.Ree.ReeTag CFSG.LieType.Ree.LargeReeCover MulAction

variable {K : Type} [Field K] [CharP K 2] {a : ℕ} [Finite K]

theorem Gel_zero_d (u : K) : Gel (a := a) (0 : K × K × K × K) u = Zr (a := a) u := by
  unfold Gel
  simp [E1d_zero, E2d_zero, Cb_zero, Db_zero]

/-- **`²F₄(2^(2a+1))`: orbit bound `≥ 2 q⁴`.** -/
theorem reeF4_orbit_ge (hK : Nat.card K = 2 ^ (2 * a + 1)) {Ω : Type} [Finite Ω]
    [MulAction (F4.reeGamma K a) Ω]
    (hfaith : ∀ g : F4.reeGamma K a, (∀ y : Ω, g • y = y) → g = 1) :
    ∃ y : Ω, 2 * Nat.card K ^ 4 ≤ (orbit (F4.reeGamma K a) y).ncard := by
  classical
  letI : Module (ZMod 2) K := AddCommGroup.zmodModule (n := 2) (G := K) (fun x => by
    rw [← Nat.cast_smul_eq_nsmul K, CharP.cast_eq_zero, zero_smul])
  letI : Module (ZMod 2) (K × K × K × K) :=
    AddCommGroup.zmodModule (n := 2) (G := K × K × K × K) (fun x => by
      obtain ⟨x1, x2, x3, x4⟩ := x
      have h2 : ∀ y : K, (2 : ℕ) • y = 0 := fun y => by
        rw [← Nat.cast_smul_eq_nsmul K, CharP.cast_eq_zero, zero_smul]
      simp [h2])
  have key := (reeData (a := a) hK).orbit_bound (Ω := Ω) ?_ ?_ hfaith
  · have hc : Nat.card (K × K × K × K) = Nat.card K ^ 4 := by
      simp only [Nat.card_prod]; ring
    rwa [hc] at key
  · intro u hu h
    have := congrArg Subtype.val h
    change Gel (a := a) (0 : K × K × K × K) u = 1 at this
    rw [Gel_zero_d] at this
    exact Zr_ne_one hu this
  · intro f hf g
    let g1 : K →+ ZMod 2 := AddMonoidHom.mk' (fun x => g (x, 0, 0, 0)) (fun x y => by
      rw [← map_add]; simp)
    let g2 : K →+ ZMod 2 := AddMonoidHom.mk' (fun x => g (0, x, 0, 0)) (fun x y => by
      rw [← map_add]; simp)
    let g3 : K →+ ZMod 2 := AddMonoidHom.mk' (fun x => g (0, 0, x, 0)) (fun x y => by
      rw [← map_add]; simp)
    let g4 : K →+ ZMod 2 := AddMonoidHom.mk' (fun x => g (0, 0, 0, x)) (fun x y => by
      rw [← map_add]; simp)
    obtain ⟨w1, hw1⟩ := AbelCore.field_dual_surj f hf g1
    obtain ⟨w2, hw2⟩ := AbelCore.field_dual_surj f hf g2
    obtain ⟨w3, hw3⟩ := AbelCore.field_dual_surj f hf g3
    obtain ⟨w4, hw4⟩ := AbelCore.field_dual_surj f hf g4
    refine ⟨(w2, w1, w4, w3), fun d => ?_⟩
    obtain ⟨d1, d2, d3, d4⟩ := d
    have hd : g (d1, d2, d3, d4) = g1 d1 + g2 d2 + g3 d3 + g4 d4 := by
      have : (d1, d2, d3, d4) = (d1, 0, 0, 0) + (0, d2, 0, 0) + (0, 0, d3, 0) + (0, 0, 0, d4) := by
        simp
      rw [this, map_add, map_add, map_add]; rfl
    rw [hd]
    show f (Bf (w2, w1, w4, w3) (d1, d2, d3, d4)) = _
    unfold Bf
    simp only [map_add]
    rw [hw1, hw2, hw3, hw4]
    abel

end CFSG.Applications.LeanEval.FiveTransitive.F4Ree
