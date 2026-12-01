module

public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.Defs
public import TauCeti.GroupTheory.SpecificGroups.CFSG.Classification
public import CFSG.Assembly.InCatalogConverse
public import CFSG.HardMathSupport.Solomon.Coordinator.LieOrderBridgeHolds
public import CFSG.LocalAnalysis.GLTheoremA.CatA.I107GChev
public import CFSG.RankThree.PartTwo.Sec4.Ronan148LOrder3
public import CFSG.LocalAnalysis.GLTheoremA.CatA.LieOrderGrid
public import Mathlib.GroupTheory.SpecificGroups.Alternating

/-!
# Case split from the classification (node `qs-cat`)

Corpus facts to use: `CFSG.Assembly.index_finite_simple` (every catalogue carrier is finite and
simple), `TauCeti.classificationStatement_iff`, `MulEquiv.ulift`, `Fintype TauCeti.SporadicName`.
-/

public section

namespace NikolovSegal.Quasisimple

universe u

/-- A finite simple group of non-prime order is non-commutative. -/
theorem not_comm_of_not_prime {G : Type*} [Group G] [IsSimpleGroup G]
    (h : ¬ (Nat.card G).Prime) : ¬ IsMulCommutative G := fun hc =>
  h ((@Group.is_simple_iff_prime_card G _ hc).1 inferInstance)

/-- Case split: an `≃*`-invariant property of groups in universe `u` holds for every finite
non-abelian simple group once it holds for (lifts of) the alternating groups of degree `≥ 5`, the
Lie-type carriers and the sporadic carriers. -/
theorem simple_cases (hCFSG : TauCeti.ClassificationStatement.{u})
    (P : ∀ (S : Type u) [Group S], Prop)
    (hiso : ∀ {S T : Type u} [Group S] [Group T], (S ≃* T) → P S → P T)
    (halt : ∀ n : ℕ, 5 ≤ n → P (ULift.{u} (alternatingGroup (Fin n))))
    (hlie : ∀ d : TauCeti.ValidLieTypeIndex, P (ULift.{u} d.Group))
    (hspor : ∀ s : TauCeti.SporadicName, P (ULift.{u} s.Group)) :
    ∀ (S : Type u) [Group S], IsNonabSimple S → P S := by
  intro S _ ⟨hfin, hsimp, hnc⟩
  haveI := hfin
  haveI := hsimp
  obtain ⟨i, ⟨e⟩⟩ := (TauCeti.classificationStatement_iff.1 hCFSG) S
  cases i with
  | cyclic p hp =>
    exact (hnc ⟨⟨fun a b => e.injective (by
      rw [map_mul, map_mul]; exact mul_comm (G := Multiplicative (ZMod p)) _ _)⟩⟩).elim
  | alternating n hn =>
    exact hiso (e.trans MulEquiv.ulift.symm).symm (halt n hn)
  | lie d => exact hiso (e.trans MulEquiv.ulift.symm).symm (hlie d)
  | sporadic s => exact hiso (e.trans MulEquiv.ulift.symm).symm (hspor s)

/-- The sporadic carriers have bounded order. -/
theorem exists_card_sporadic_le : ∃ B : ℕ, ∀ s : TauCeti.SporadicName, Nat.card s.Group ≤ B := by
  refine ⟨Finset.univ.sup fun s : TauCeti.SporadicName => Nat.card s.Group, fun s => ?_⟩
  exact Finset.le_sup (f := fun s : TauCeti.SporadicName => Nat.card s.Group) (Finset.mem_univ s)

open CFSG.HardMathSupport.Solomon.Coordinator in
/-- Lie-type carriers are finite non-abelian simple. -/
theorem lie_isNonabSimple (d : TauCeti.ValidLieTypeIndex) : IsNonabSimple d.Group := by
  obtain ⟨hfin, hsimp⟩ := CFSG.Assembly.index_finite_simple (.lie d)
  haveI := hsimp
  haveI := hfin
  refine ⟨hfin, hsimp, ?_⟩
  apply not_comm_of_not_prime
  have hcard : Nat.card d.Group = I1420.lieOrderFormula d.1 :=
    lieOrderBridge_holds d d.Group ⟨MulEquiv.refl _⟩
  rw [hcard]
  intro hp
  by_cases h2 : d.1.characteristic = 2
  · have h4 := CFSG.LocalAnalysis.GLTheoremA.four_dvd_lieOrderFormula d.2 h2
    rcases (Nat.dvd_prime hp).1 h4 with h | h
    · omega
    · rw [← h] at hp; norm_num at hp
  · have hsz : ∀ m, d.1 ≠ .suzuki m := by
      intro m hm; apply h2; rw [hm]; exact TauCeti.LieTypeIndex.characteristic_suzuki m
    have h3 := CFSG.RankThree.PartTwo.Sec4.Ronan148L.three_dvd_lieOrderFormula d.2 hsz
    have h3' : I1420.lieOrderFormula d.1 = 3 := by
      rcases (Nat.dvd_prime hp).1 h3 with h | h
      · exact absurd h (by norm_num)
      · exact h.symm
    exact CFSG.LocalAnalysis.GLTheoremA.LieGrid.lieOrderFormula_ne_of_grid [3] 3
      (by norm_num) (by norm_num) (by simp only [Nat.primeFactorsList_ofNat]; decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) d.2 h3'

/-- Alternating groups of degree `≥ 5` are finite non-abelian simple. -/
theorem alt_isNonabSimple {n : ℕ} (hn : 5 ≤ n) : IsNonabSimple (alternatingGroup (Fin n)) := by
  refine ⟨inferInstance, ?_, ?_⟩
  · exact alternatingGroup.isSimpleGroup (α := Fin n) (by simpa using hn)
  · rw [alternatingGroup.isMulCommutative_iff_card_le_three]
    simp; omega

end NikolovSegal.Quasisimple
