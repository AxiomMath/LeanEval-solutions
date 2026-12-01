module

public import LeanEval.Ore.Sporadic.Fi23.Tau
public import LeanEval.Ore.Basic

/-!
# Fi23 on 31671 points: chain facts for `Gp`, generator tables, transfer to `J`
-/

public section

namespace CFSG.LeanEval.Ore.Fi23S

open Equiv CFSG.Sporadic.Fi23 CFSG.Sporadic.Th CFSG.Sporadic.Th.Native CFSG.Perm CFSG.Perm.Native
  CFSG.KD.Fi23K CFSG.KC.Fi23K CFSG.Sporadic.Fi23.Native CFSG.KS.PEnum

attribute [-instance] instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

/-- `x ∈ Gp` fixing the base `0,…,5` is trivial. -/
theorem gp_base (x : Perm (Fin 31671)) (hx : x ∈ Gp)
    (h : ∀ j (hj : j < 6), (x ⟨j, by omega⟩).val = j) : x = 1 := by
  obtain ⟨g, rfl⟩ := (mem_Gp_iff x).1 hx
  have : g = 1 := base_eq_one g fun j hj => by rw [← ρ_val g j (by omega)]; exact h j hj
  rw [this, map_one]

/-- `x ∈ Gp` fixing the base points `< i` sends `i` to a point of tree `i`. -/
theorem gp_orb (i : ℕ) (hi : i < 6) (x : Perm (Fin 31671)) (hx : x ∈ Gp)
    (h : ∀ j (hj : j < i), (x ⟨j, by omega⟩).val = j) :
    ∃ k < CNT i, r32 (PTSJ i) k = (x ⟨i, by omega⟩).val := by
  obtain ⟨g, rfl⟩ := (mem_Gp_iff x).1 hx
  obtain ⟨k, hk, hkp⟩ := orbit_mem' g i hi fun j hj => by
    rw [← ρ_val g j (by omega)]; exact h j hj
  exact ⟨k, hk, by rw [hkp, ρ_val]⟩

/-- The order of `Gp` is the product of the Schreier tree sizes `CNT i` over the six base levels. -/
theorem gp_card : Nat.card Gp = ∏ i ∈ Finset.range 6, CNT i := by
  rw [card_Gp]; decide +kernel

/-- The inverse of `ρ a` acts on points below `31671` via the kernel table `tb G 39`. -/
theorem rho_a_inv_tb (x : ℕ) (hx : x < 31671) : (((ρ a)⁻¹) ⟨x, hx⟩).val = tb G 39 x := by
  have : (ρ a)⁻¹ = ρ a := by rw [← map_inv, a_inv]
  rw [this]; exact rep_tb39 x hx

/-- The inverse of `ρ b` acts on points below `31671` via the kernel table `tb G 41`. -/
theorem rho_b_inv_tb (x : ℕ) (hx : x < 31671) : (((ρ b)⁻¹) ⟨x, hx⟩).val = tb G 41 x := by
  have hlt : tb G 41 x < 31671 := rng 41 (by norm_num) x hx
  have h2 : (ρ b) ⟨tb G 41 x, hlt⟩ = ⟨x, hx⟩ := by
    apply Fin.ext
    rw [rep_tb40 _ hlt]
    exact binv_right hx
  have : ((ρ b)⁻¹) ⟨x, hx⟩ = ⟨tb G 41 x, hlt⟩ := by
    rw [Perm.inv_def, Equiv.symm_apply_eq, h2]
  rw [this]

/-- Transfer: Ore for the permutation model gives Ore for the matrix group `J`. -/
theorem ore_J_of_Gp (h : commutatorSet Gp = Set.univ) : commutatorSet J = Set.univ :=
  commutatorSet_eq_univ_of_mulEquiv JequivGp h

end CFSG.LeanEval.Ore.Fi23S
