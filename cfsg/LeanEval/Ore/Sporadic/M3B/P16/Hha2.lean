module

public import LeanEval.Ore.Sporadic.M3B.P16.Hha1
public import LeanEval.Ore.Sporadic.M3B.P16.H5
public import CFSG.CGT.A8S.TopPerm

/-!
# P16 (3b): `|C_{H0}(aH0)| = 3^5 · |ρ(H0) ⊓ C(aR)|`

First isomorphism theorem for `ρ` restricted to `C_{H0}(aH0)`: kernel `Q ∩ C(aH0)` (`card_CQ_aH0`), image
`ρ(H0) ⊓ C(aR)` (`map_cent_eq`, as `ker ρ` is a `5'`-group).
-/

public section

attribute [-instance] instCommGroupOfIsSimpleGroupOfIsNilpotent
  instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

namespace CFSG.LeanEval.Ore.M3B

open CFSG.AGLEmbedding.Norton.MON5_7 CFSG.Monster.B.Pinned CFSG.Monster.Generated
  CFSG.HardMathSupport.Timmesfeld.SporadicBalance.ThreeBNF

theorem card_H0_cent_aH0 (hB : Bridge) (hN : ¬ 5 ∣ Nat.card rhoH0.ker)
    (hker : rhoH0.ker = QQ.subgroupOf H0) :
    Nat.card ↥(H0 ⊓ Subgroup.centralizer ({aH0} : Set Gmat)) =
      3 ^ 5 * Nat.card ↥(rhoH0.range ⊓ Subgroup.centralizer ({aR hB} : Set (GL (Fin 12) (ZMod 3)))) := by
  haveI : Finite Gmat := CFSG.Monster.Generated.finite_Gmat
  set z : H0 := AH0 hB with hz
  set Cz : Subgroup H0 := Subgroup.centralizer {z} with hCz
  have h1 : Nat.card Cz = Nat.card ↥(H0 ⊓ Subgroup.centralizer ({aH0} : Set Gmat)) :=
    CFSG.CGT.A8S.Perm8.card_centralizer_subtype H0 z
  let ψ : ↥Cz →* GL (Fin 12) (ZMod 3) := rhoH0.comp Cz.subtype
  have hrange : Nat.card ψ.range = Nat.card ↥(rhoH0.range ⊓ Subgroup.centralizer ({aR hB} : Set (GL (Fin 12) (ZMod 3)))) := by
    have hm := map_cent_eq rhoH0 hN (orderOf_AH0 hB)
    rw [show aR hB = rhoH0 (AH0 hB) from rfl, ← hm]
    have : ψ.range = Cz.map rhoH0 := by
      show (rhoH0.comp Cz.subtype).range = _
      rw [← MonoidHom.map_range, Subgroup.range_subtype]
    rw [this]
  have hkerc : Nat.card ψ.ker = 3 ^ 5 := by
    have hmap : ψ.ker.map (H0.subtype.comp Cz.subtype) =
        QQ ⊓ Subgroup.centralizer ({aH0} : Set Gmat) := by
      ext g
      constructor
      · rintro ⟨c, hc, rfl⟩
        have h0 : rhoH0 c.1 = 1 := hc
        have hq : c.1 ∈ rhoH0.ker := h0
        rw [hker] at hq
        refine Subgroup.mem_inf.2 ⟨Subgroup.mem_subgroupOf.1 hq, ?_⟩
        have := Subgroup.mem_centralizer_singleton_iff.mp c.2
        exact Subgroup.mem_centralizer_singleton_iff.2 (by
          have h := congrArg Subtype.val this
          exact h)
      · intro hg
        obtain ⟨hgQ, hgc⟩ := Subgroup.mem_inf.1 hg
        have hgH : g ∈ H0 := QQ_le_H0 hgQ
        refine ⟨⟨⟨g, hgH⟩, ?_⟩, ?_, rfl⟩
        · rw [hCz, Subgroup.mem_centralizer_singleton_iff]
          apply Subtype.ext
          have := Subgroup.mem_centralizer_singleton_iff.mp hgc
          simpa [hz, AH0] using this
        · show rhoH0 ⟨g, hgH⟩ = 1
          have : (⟨g, hgH⟩ : H0) ∈ rhoH0.ker := by
            rw [hker]; exact Subgroup.mem_subgroupOf.2 hgQ
          exact this
    have hinj : Function.Injective (H0.subtype.comp Cz.subtype) :=
      H0.subtype_injective.comp Cz.subtype_injective
    rw [← Subgroup.card_map_of_injective hinj, hmap]
    exact card_CQ_aH0 hB
  rw [← h1, Subgroup.card_eq_card_quotient_mul_card_subgroup ψ.ker,
    Nat.card_congr (QuotientGroup.quotientKerEquivRange ψ).toEquiv, hrange, hkerc, mul_comm]

end CFSG.LeanEval.Ore.M3B
