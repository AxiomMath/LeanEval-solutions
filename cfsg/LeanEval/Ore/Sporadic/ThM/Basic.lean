module

public import CFSG.Sporadic.Th.Max3.Quotient
public import CFSG.Sporadic.Th.Max3.Involutions
public import CFSG.Sporadic.Th.KernelCentralizer
public import Mathlib.GroupTheory.Perm.Centralizer
public import Mathlib.GroupTheory.Perm.Cycle.Concrete

/-!
# Th, Ore: centralisers inside `M = C(a) = 2^{1+8}.A9`

`|C_M(g)| ≤ |C_Q(g)| · |C_{A9}(ḡ)|` from the corpus quotient `M → A9` (kernel `Q`).
-/

public section

namespace CFSG.LeanEval.Ore.ThM

open CFSG.Sporadic.Th.Max3 CFSG.Sporadic.Th.Native

/-- restriction of a hom to a centraliser -/
theorem card_centralizer_le_of_hom {G H : Type*} [Group G] [Group H] [Finite G] [Finite H] (f : G →* H) (g : G) :
    Nat.card (Subgroup.centralizer {g} : Subgroup G) ≤
      Nat.card {n : G // f n = 1 ∧ n * g = g * n} * Nat.card (Subgroup.centralizer {f g} : Subgroup H) := by
  set C : Subgroup G := Subgroup.centralizer {g}
  let φ : C →* H := f.comp C.subtype
  have hker : Nat.card φ.ker ≤ Nat.card {n : G // f n = 1 ∧ n * g = g * n} := by
    refine Nat.card_le_card_of_injective (fun n => ⟨n.1.1, ?_, ?_⟩) ?_
    · exact MonoidHom.mem_ker.1 n.2
    · exact Subgroup.mem_centralizer_singleton_iff.1 n.1.2 |>.symm.symm ▸ (Subgroup.mem_centralizer_singleton_iff.1 n.1.2).symm
    · intro a b hab
      exact Subtype.ext (Subtype.ext (by simpa using hab))
  have hrange : Nat.card φ.range ≤ Nat.card (Subgroup.centralizer {f g} : Subgroup H) := by
    refine Subgroup.card_le_of_le ?_
    rintro _ ⟨c, rfl⟩
    rw [Subgroup.mem_centralizer_singleton_iff]
    have := Subgroup.mem_centralizer_singleton_iff.1 c.2
    simp only [φ, MonoidHom.comp_apply, Subgroup.coe_subtype]
    rw [← map_mul, ← map_mul, this]
  have h := Subgroup.card_eq_card_quotient_mul_card_subgroup φ.ker
  rw [Nat.card_congr (QuotientGroup.quotientKerEquivRange φ).toEquiv] at h
  calc Nat.card C = Nat.card φ.range * Nat.card φ.ker := h
    _ ≤ _ := Nat.mul_le_mul hrange hker
    _ = _ := mul_comm _ _

/-- same, keeping the range of the restricted hom -/
theorem card_centralizer_le_range {G H : Type*} [Group G] [Group H] [Finite G] [Finite H] (f : G →* H) (g : G) :
    Nat.card (Subgroup.centralizer {g} : Subgroup G) ≤
      Nat.card {n : G // f n = 1 ∧ n * g = g * n} *
        Nat.card ((f.comp (Subgroup.centralizer {g} : Subgroup G).subtype).range) := by
  set C : Subgroup G := Subgroup.centralizer {g}
  let φ : C →* H := f.comp C.subtype
  have hker : Nat.card φ.ker ≤ Nat.card {n : G // f n = 1 ∧ n * g = g * n} := by
    refine Nat.card_le_card_of_injective (fun n => ⟨n.1.1, ?_, ?_⟩) ?_
    · exact MonoidHom.mem_ker.1 n.2
    · exact Subgroup.mem_centralizer_singleton_iff.1 n.1.2 |>.symm.symm ▸ (Subgroup.mem_centralizer_singleton_iff.1 n.1.2).symm
    · intro a b hab
      exact Subtype.ext (Subtype.ext (by simpa using hab))
  have h := Subgroup.card_eq_card_quotient_mul_card_subgroup φ.ker
  rw [Nat.card_congr (QuotientGroup.quotientKerEquivRange φ).toEquiv] at h
  calc Nat.card C = Nat.card φ.range * Nat.card φ.ker := h
    _ ≤ Nat.card φ.range * Nat.card {n : G // f n = 1 ∧ n * g = g * n} := Nat.mul_le_mul_left _ hker
    _ = _ := mul_comm _ _

end CFSG.LeanEval.Ore.ThM
