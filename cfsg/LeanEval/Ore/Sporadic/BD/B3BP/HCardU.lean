module

public import LeanEval.Ore.Sporadic.M3B.MainFinal
public import LeanEval.Ore.Sporadic.M3B.Conj2A
public import LeanEval.Ore.Sporadic.BD.B3BP.HCardUKer
public import LeanEval.Ore.Sporadic.BD.B3BP.HCardUImg

/-!
# B-3B: `|C_{H0}(uH0)| ≤ 2^14 · 3^13 · 5`

`H0 = C(tbw) ∩ tbL ≅ 3^{1+12}.2Suz` and `uH0 ∈ H0` is a 2A involution.  Its centraliser in `H0` has
order `|C_Q(u)| · |C_{2Suz}(ū)| = 3^9 · 2^14 · 3^4 · 5`; only the upper bound is needed.
See `BLUEPRINT-HCardU.md`.
-/

public section

attribute [-instance] instCommGroupOfIsSimpleGroupOfIsNilpotent
  instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

namespace CFSG.LeanEval.Ore.M3B

open CFSG.HardMathSupport.Timmesfeld.SporadicBalance.ThreeBNF CFSG.AGLEmbedding.Norton.MON5_7
  CFSG.Monster.Generated CFSG.Monster.Existence

/-- Abstract counting: `|C_H(u)| ≤ |C_Q(u)| · |C_{ρ H}(ρ u)|` when `ker ρ = Q ∩ H`. -/
theorem card_cent_le_mul {G R : Type*} [Group G] [Finite G] [Group R] [Finite R] (H Q : Subgroup G)
    (ρ : H →* R) (hker : ρ.ker = Q.subgroupOf H) (u : G) (hu : u ∈ H) {a b : ℕ}
    (ha : Nat.card ↥(Q ⊓ Subgroup.centralizer ({u} : Set G)) ≤ a)
    (hb : Nat.card ↥(Subgroup.centralizer ({ρ ⟨u, hu⟩} : Set R) ⊓ ρ.range) ≤ b) :
    Nat.card ↥(H ⊓ Subgroup.centralizer ({u} : Set G)) ≤ a * b := by
  set S := H ⊓ Subgroup.centralizer ({u} : Set G) with hS
  let φ : ↥S →* R := ρ.comp (Subgroup.inclusion (inf_le_left : S ≤ H))
  have h1 := Subgroup.card_ker_mul_card_range φ
  have hk : Nat.card φ.ker ≤ a := by
    refine le_trans (Nat.card_le_card_of_injective
      (fun g : φ.ker => (⟨g.1.1, ?_⟩ : ↥(Q ⊓ Subgroup.centralizer ({u} : Set G)))) ?_) ha
    · have hg : (Subgroup.inclusion (inf_le_left : S ≤ H) g.1) ∈ ρ.ker := g.2
      rw [hker] at hg
      exact Subgroup.mem_inf.2 ⟨hg, (Subgroup.mem_inf.1 g.1.2).2⟩
    · intro x y hxy
      have := congrArg Subtype.val hxy
      exact Subtype.ext (Subtype.ext this)
  have hr : Nat.card φ.range ≤ b := by
    have hle : φ.range ≤ Subgroup.centralizer ({ρ ⟨u, hu⟩} : Set R) ⊓ ρ.range := by
      rintro _ ⟨g, rfl⟩
      refine Subgroup.mem_inf.2 ⟨Subgroup.mem_centralizer_singleton_iff.2 ?_, ⟨_, rfl⟩⟩
      show ρ _ * ρ _ = ρ _ * ρ _
      rw [← map_mul, ← map_mul]
      congr 1
      apply Subtype.ext
      exact (Subgroup.mem_centralizer_singleton_iff.1 (Subgroup.mem_inf.1 g.2).2)
    exact le_trans (Subgroup.card_le_of_le hle) hb
  rw [← h1]
  exact Nat.mul_le_mul hk hr

/-- **`|C_{H0}(uH0)| ≤ 2^14·3^13·5`** from the kernel and image leaves
(`ker ρ = QQ ∩ H0`, hypothesis `hker`). -/
theorem card_H0_cent_uH0_le (hu0 : uH0 ∈ H0) (hker : rhoH0.ker = QQ.subgroupOf H0) :
    Nat.card ↥(H0 ⊓ Subgroup.centralizer ({uH0} : Set Gmat)) ≤ 2 ^ 14 * 3 ^ 13 * 5 := by
  have := card_cent_le_mul H0 QQ rhoH0 hker uH0 hu0 card_QQ_cent_uH0_le
    (card_cent_rho_uH0_le ⟨uH0, hu0⟩ rfl)
  exact this.trans (by norm_num)

end CFSG.LeanEval.Ore.M3B
