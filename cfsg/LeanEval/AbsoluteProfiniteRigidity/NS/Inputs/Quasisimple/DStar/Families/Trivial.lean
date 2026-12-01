module

public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.DStar.Families.Basic
public import CFSG.LieType.Steinberg.CentralExt.GriessAllModels
public import CFSG.LieType.Steinberg.CentralExt.GriessTable
public import CFSG.HardMathSupport.Solomon.Coordinator.LieOrderBridgeHolds
import CFSG.Assembly.InCatalogConverse

/-!
# `δ*`: families with trivial centre (node `qs-dstar-asm`)

For the Lie-type families whose Schur multiplier is trivial outside finitely many groups
(`G₂`, `F₄`, `E₈`, `³D₄`, `Sz`, `²G₂`, `²F₄`, Tits), the corpus Griess table
(`CFSG.LieType.Steinberg.CentralExt.Griess*`) gives `Z(S) = 1`; the finitely many exceptional groups
are absorbed in `N` (their order is `lieOrderFormula`).
-/

public section

namespace NikolovSegal.Quasisimple.DStarFam

universe u

open Subgroup NikolovSegal.KeyThm CFSG.Assembly.LowTwoRank CFSG.Blueprint.Multiplier
  CFSG.LieType.Steinberg.CentralExt

theorem center_eq_bot_of_row {S : Type u} [Group S] [Finite S] (hperf : commutator S = ⊤)
    {X : Type} [Group X] (e : S ⧸ center S ≃* X) {t : StatedLieTag} {n p f : ℕ}
    (hrow : Nonempty (CFSG.Open.griessHopfMultiplier X ≃* generic t n p f × exceptional t n p f))
    (hg : genericOrders t n p f = (1, 1)) (he : exceptionalOrders t n p f = (1, 1)) :
    center S = ⊥ := by
  have h1 := card_center_le_griess hperf e
  have h2 : Nat.card (CFSG.Open.griessHopfMultiplier X) = 1 := by
    rw [Nat.card_congr hrow.some.toEquiv]
    simp only [generic, exceptional, hg, he, Nat.card_prod]
    simp [Nat.card_congr Multiplicative.toAdd]
  rw [h2] at h1
  exact (Subgroup.card_le_one_iff_eq_bot _).1 h1

/-- Size of a group with an exceptional model: through `lieOrderFormula`. -/
theorem card_of_index {X : Type} [Group X] 
    (d : TauCeti.ValidLieTypeIndex) (e : X ≃* d.Group) :
    Nat.card X = CFSG.HardMathSupport.Solomon.Coordinator.I1420.lieOrderFormula d.1 := by
  rw [Nat.card_congr e.toEquiv]
  obtain ⟨hfin, hsimp⟩ := CFSG.Assembly.index_finite_simple (.lie d)
  haveI := hsimp
  haveI := hfin
  exact CFSG.HardMathSupport.Solomon.Coordinator.lieOrderBridge_holds d d.Group ⟨MulEquiv.refl _⟩

/-- Tags whose row is `(1,1) × (1,1)` for every model: no exceptions. -/
theorem tagLeaf_of_trivial (t : StatedLieTag)
    (hrow : ∀ (X : Type) [Group X] (n p f : ℕ), CFSG.Models.LieModel X t n p f →
      commutator X = ⊤ ∧
        Nonempty (CFSG.Open.griessHopfMultiplier X ≃* generic t n p f × exceptional t n p f))
    (hg : ∀ n p f, genericOrders t n p f = (1, 1))
    (he : ∀ n p f, exceptionalOrders t n p f = (1, 1)) : TagLeaf.{u} t := by
  refine ⟨0, 0, fun X _ n p f hm S _ _ hq e _ => ?_⟩
  exact centralCommGen_zero (center_eq_bot_of_row hq.1 e (hrow X n p f hm).2 (hg n p f) (he n p f))

theorem tagLeaf_E8 : TagLeaf.{u} .E8 :=
  tagLeaf_of_trivial _ (fun X _ n p f hm => GriessExceptional.e8_row hm)
    (by simp [genericOrders]) (by simp [exceptionalOrders])

theorem tagLeaf_trialityD4 : TagLeaf.{u} .trialityD4 :=
  tagLeaf_of_trivial _ (fun X _ n p f hm => GriessExceptional.trialityD4_row hm)
    (by simp [genericOrders]) (by simp [exceptionalOrders])

theorem tagLeaf_twistedG2 : TagLeaf.{u} .twistedG2 :=
  tagLeaf_of_trivial _ (fun X _ n p f hm => GriessExceptional.twistedG2_row hm)
    (by simp [genericOrders]) (by simp [exceptionalOrders])

theorem tagLeaf_twistedF4 : TagLeaf.{u} .twistedF4 :=
  tagLeaf_of_trivial _ (fun X _ n p f hm => GriessExceptional.twistedF4_row hm)
    (by simp [genericOrders]) (by simp [exceptionalOrders])

theorem tagLeaf_Tits : TagLeaf.{u} .Tits :=
  tagLeaf_of_trivial _ (fun X _ n p f hm => GriessExceptional.tits_row hm)
    (by simp [genericOrders]) (by simp [exceptionalOrders])

open CFSG.HardMathSupport.Solomon.Coordinator.I1420 in
theorem card_G2 {X : Type} [Group X] {n p f : ℕ} (hm : CFSG.Models.LieModel X .G2 n p f) :
    Nat.card X = CFSG.Open.orderG2 (p ^ f) := by
  obtain ⟨-, hcl | ⟨-, ⟨d, hv⟩, hd, ⟨e⟩⟩⟩ := hm
  · exact hcl.2.elim
  · cases d with
    | G2 q =>
      obtain ⟨rfl, rfl⟩ := hd
      rw [card_of_index ⟨_, hv⟩ e]
      simp [lieOrderFormula, TauCeti.PrimePower.card_def]
    | _ => simp [CFSG.Models.NamesTag] at hd

theorem card_F4 {X : Type} [Group X] {n p f : ℕ} (hm : CFSG.Models.LieModel X .F4 n p f) :
    Nat.card X = CFSG.Open.orderF4 (p ^ f) := by
  obtain ⟨-, hcl | ⟨-, ⟨d, hv⟩, hd, ⟨e⟩⟩⟩ := hm
  · exact hcl.2.elim
  · cases d with
    | F4 q =>
      obtain ⟨rfl, rfl⟩ := hd
      rw [card_of_index ⟨_, hv⟩ e]
      simp [CFSG.HardMathSupport.Solomon.Coordinator.I1420.lieOrderFormula,
        TauCeti.PrimePower.card_def]
    | _ => simp [CFSG.Models.NamesTag] at hd

theorem card_twistedB2 {X : Type} [Group X] {n f : ℕ} (hm : CFSG.Models.LieModel X .twistedB2 n 2 f) :
    Nat.card X = CFSG.Open.orderSuzuki (2 ^ f) := by
  obtain ⟨-, hcl | ⟨-, ⟨d, hv⟩, hd, ⟨e⟩⟩⟩ := hm
  · exact hcl.2.elim
  · cases d with
    | suzuki m =>
      obtain ⟨-, rfl⟩ := hd
      rw [card_of_index ⟨_, hv⟩ e]
      simp [CFSG.HardMathSupport.Solomon.Coordinator.I1420.lieOrderFormula]
    | _ => simp [CFSG.Models.NamesTag] at hd

theorem tagLeaf_G2 : TagLeaf.{u} .G2 := by
  refine ⟨0, CFSG.Open.orderG2 3 + CFSG.Open.orderG2 4, fun X _ n p f hm S _ _ hq e hN => ?_⟩
  by_cases h5 : 5 ≤ p ^ f
  · refine centralCommGen_zero (center_eq_bot_of_row hq.1 e (GriessExceptional.g2_row hm h5).2
      (by simp [genericOrders]) ?_)
    have hn : n = 0 := hm.1.2.2.1
    subst hn
    unfold exceptionalOrders
    split <;> simp_all
  · exfalso
    have hp : p.Prime := hm.1.1
    have hf : 1 ≤ f := hm.1.2.1
    have h3 : 3 ≤ p ^ f := hm.1.2.2.2
    rw [card_G2 hm] at hN
    rcases (show p ^ f = 3 ∨ p ^ f = 4 by omega) with h | h <;> rw [h] at hN <;> omega

theorem tagLeaf_F4 : TagLeaf.{u} .F4 := by
  refine ⟨0, CFSG.Open.orderF4 2, fun X _ n p f hm S _ _ hq e hN => ?_⟩
  have hp : p.Prime := hm.1.1
  have hf : 1 ≤ f := hm.1.2.1
  have hn : n = 0 := hm.1.2.2
  subst hn
  have h2 : 2 ≤ p ^ f := hp.two_le.trans (Nat.le_self_pow (by omega) p)
  by_cases h3 : 3 ≤ p ^ f
  · refine centralCommGen_zero (center_eq_bot_of_row hq.1 e (GriessExceptional.f4_row hm h3).2
      (by simp [genericOrders]) ?_)
    unfold exceptionalOrders
    split <;> simp_all
  · exfalso
    rw [card_F4 hm] at hN
    rw [show p ^ f = 2 by omega] at hN
    omega

theorem tagLeaf_twistedB2 : TagLeaf.{u} .twistedB2 := by
  refine ⟨0, CFSG.Open.orderSuzuki (2 ^ 3), fun X _ n p f hm S _ _ hq e hN => ?_⟩
  obtain ⟨hp, hf, hn, hp2, hodd, hf3⟩ := hm.1
  subst hn hp2
  by_cases h3 : f = 3
  · exfalso
    subst h3
    rw [card_twistedB2 hm] at hN
    omega
  · refine centralCommGen_zero (center_eq_bot_of_row hq.1 e
      (GriessExceptional.twistedB2_row hm).2 (by simp [genericOrders]) ?_)
    unfold exceptionalOrders
    split <;> simp_all

end NikolovSegal.Quasisimple.DStarFam
