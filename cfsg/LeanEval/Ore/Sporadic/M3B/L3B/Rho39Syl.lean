module

public import Mathlib

/-!
# Sylow conjugacy of elements of prime order `p` when `p ∥ |G|`
-/

@[expose] public section

namespace CFSG.LeanEval.Ore.M3B

open Subgroup

/-- If `p ∥ |G|`, any two elements of order `p` generate conjugate subgroups. -/
theorem exists_conj_mem_zpowers {G : Type*} [Group G] [Finite G] {p m : ℕ} [hp : Fact p.Prime]
    (hcard : Nat.card G = p * m) (hm : ¬ p ∣ m) {x y : G} (hx : orderOf x = p)
    (hy : orderOf y = p) : ∃ g : G, g * y * g⁻¹ ∈ zpowers x := by
  have hP : ∀ P : Sylow p G, Nat.card P = p := by
    intro P
    rw [P.card_eq_multiplicity, Nat.factorization_def _ hp.out, hcard,
      padicValNat.mul hp.out.pos.ne' (by rintro rfl; simp at hcard; exact absurd hcard (Nat.card_pos).ne'),
      padicValNat_self, padicValNat.eq_zero_of_not_dvd hm]
    simp
  have hx' : Nat.card (zpowers x) = p ^ 1 := by rw [Nat.card_zpowers, hx]; simp
  have hy' : Nat.card (zpowers y) = p ^ 1 := by rw [Nat.card_zpowers, hy]; simp
  obtain ⟨Px, hPx⟩ := (IsPGroup.of_card hx').exists_le_sylow
  obtain ⟨Py, hPy⟩ := (IsPGroup.of_card hy').exists_le_sylow
  obtain ⟨g, hg⟩ := MulAction.exists_smul_eq G Py Px
  have hxeq : zpowers x = (Px : Subgroup G) :=
    Subgroup.eq_of_le_of_card_ge hPx (by rw [hx', hP Px]; simp)
  refine ⟨g, ?_⟩
  have hyP : y ∈ (Py : Subgroup G) := hPy (mem_zpowers y)
  have : g * y * g⁻¹ ∈ (g • Py : Sylow p G) := by
    show _ ∈ ((g • Py : Sylow p G) : Subgroup G)
    rw [Sylow.coe_subgroup_smul]
    exact (Subgroup.mem_smul_pointwise_iff_exists _ _ _).mpr ⟨y, hyP, by simp [MulAut.smul_def]⟩
  rw [hg] at this
  rw [hxeq]; exact this

end CFSG.LeanEval.Ore.M3B
