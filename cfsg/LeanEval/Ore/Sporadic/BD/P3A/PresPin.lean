module

public import CFSG.Sporadic.Bridge.TwoGen
public import LeanEval.Ore.Sporadic.BD.P3A.PsiPin

/-!
# P3A: homomorphisms from a simple presented group into a group with an index-2 normal subgroup

`pres_equiv_normal`: if `P` is a finite simple presented group (2 generators), `f : P →* Q` has a
non-trivial image of the first generator, `N ⊴ Q` has index 2 and the order of `P`, then `f`
is an isomorphism onto `N`.
-/

public section

namespace CFSG.LeanEval.Ore.P3A

open CFSG.Sporadic.Bridge CFSG.Sporadic.Bridge.TwoGen TauCeti

theorem range_le_of_perfect {P Q : Type*} [Group P] [Group Q] [Finite Q]
    (hP : ⁅(⊤ : Subgroup P), (⊤ : Subgroup P)⁆ = ⊤) (f : P →* Q) (N : Subgroup Q) [N.Normal]
    (hindex : Nat.card Q = 2 * Nat.card N) : f.range ≤ N := by
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hq : Nat.card (Q ⧸ N) = 2 := by
    have h := Subgroup.card_eq_card_quotient_mul_card_subgroup N
    have hpos : 0 < Nat.card N := Nat.card_pos
    rw [hindex] at h
    nlinarith
  haveI : Fact (Nat.Prime (Nat.card (Q ⧸ N))) := ⟨by rw [hq]; exact Nat.prime_two⟩
  haveI : IsCyclic (Q ⧸ N) := isCyclic_of_prime_card rfl
  letI : CommGroup (Q ⧸ N) := IsCyclic.commGroup
  have hker : ⁅(⊤ : Subgroup P), (⊤ : Subgroup P)⁆ ≤ ((QuotientGroup.mk' N).comp f).ker := by
    rw [Subgroup.commutator_le]
    intro g₁ _ g₂ _
    rw [MonoidHom.mem_ker, commutatorElement_def]
    simp [mul_comm]
  rw [hP] at hker
  rintro _ ⟨p, rfl⟩
  have := hker (Subgroup.mem_top p)
  rwa [MonoidHom.mem_ker, MonoidHom.comp_apply, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff] at this

theorem pres_equiv_normal {P Q : Type*} [Group P] [Group Q] [Finite P] [Finite Q] [IsSimpleGroup P]
    (hP : ⁅(⊤ : Subgroup P), (⊤ : Subgroup P)⁆ = ⊤) (f : P →* Q) (p0 : P)
    (hp0 : f p0 ≠ 1) (N : Subgroup Q) [N.Normal] (hindex : Nat.card Q = 2 * Nat.card N)
    (hcard : Nat.card N = Nat.card P) :
    ∃ e : P ≃* N, ∀ p, ((e p : N) : Q) = f p := by
  have hle := range_le_of_perfect hP f N hindex
  have hinj : Function.Injective f := by
    rw [injective_iff_map_eq_one]
    intro p hp
    rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal f.ker with h | h
    · rw [← Subgroup.mem_bot, ← h]; exact hp
    · exfalso; apply hp0
      have : p0 ∈ f.ker := by rw [h]; exact Subgroup.mem_top _
      exact this
  let g : P →* N := f.codRestrict N (fun p => hle ⟨p, rfl⟩)
  have hginj : Function.Injective g := fun a b h => hinj (congrArg Subtype.val h)
  have hgbij : Function.Bijective g := hginj.bijective_of_nat_card_le hcard.le
  exact ⟨MulEquiv.ofBijective g hgbij, fun p => rfl⟩

end CFSG.LeanEval.Ore.P3A
