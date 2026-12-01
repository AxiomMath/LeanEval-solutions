module

public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.RelComm.Gens.LiftAbStep
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.RelComm.LiftNonab
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.KeyThm.Interface
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.RelComm.Gens.fpp.Parts

/-! # The fixed-point theorem (NS12 Theorem `fppThm`, §2)

If `G = G'⟨Y⟩ = G₀⟨Y⟩` (`|Y| = r`), then `Y` has the `ε/2`-fixed-space property on every
non-central abelian chief factor and the `ε`-fixed-group property on every non-abelian chief
factor inside `G₀`, `ε = min(1/(1+6δ), 1/r)`.  Stated here for minimal normal subgroups (apply it
in quotients for general chief factors), in cardinality form (`FspC`), and for the fixed-group
property on every `G`-invariant block system of the simple factors (the proof treats an arbitrary
primitive quotient of the factor set, NS12 "Reductions" + Remark (ii)).
Paper: `~/papers/NS12.tex` §2 (`fix`), Theorem `fppThm`, Prop `epsilon-prop`, Lemmas `comm`, `gss`.
Proof: `partA` and `partB` (`fpp/Parts.lean`); the plan and the open leaves are in `fpp/Plan.lean`. -/

@[expose] public section

namespace NikolovSegal.RelComm

universe u

theorem fppThm (hB : NikolovSegal.BoundedGenSimple.{u}) (hδ : KeyThm.QuasisimpleCommWidth.{u})
    (hO : NikolovSegal.OutDerivedBound.{u}) (r : ℕ) :
    ∃ R : ℕ, 1 ≤ R ∧ ∀ (G : Type u) [Group G] [Finite G] (y : Fin r → G),
      commutator G ⊔ Subgroup.closure (Set.range y) = ⊤ →
      finG0 G ⊔ Subgroup.closure (Set.range y) = ⊤ →
      ∀ (N : Subgroup G) [N.Normal], N ≠ ⊥ →
      (∀ M : Subgroup G, M.Normal → M ≤ N → M = ⊥ ∨ M = N) →
      (⁅N, N⁆ = ⊥ → ¬ N ≤ Subgroup.center G → ∃ i, FspC N (y i) R) ∧
      (¬ IsMulCommutative N → N ≤ finG0 G →
        ∀ (n : ℕ) (T : Fin n → Subgroup G),
        (∀ i, T i ≤ N) → (∀ i, IsSimpleGroup (T i)) → (∀ i, ¬ IsMulCommutative (T i)) →
        (∀ i j, i ≠ j → ∀ a ∈ T i, ∀ b ∈ T j, a * b = b * a) →
        (⨆ i, T i) = N → Nat.card N = ∏ i, Nat.card (T i) →
        (∀ (x : G) (i : Fin n), ∃ j, (T i).map (MulAut.conj x).toMonoidHom = T j) →
        ∀ (b : ℕ) (β : Fin n → Fin b), 2 ≤ b → Function.Surjective β → BlockInvariant T β →
          ∃ i, b ≤ R * movedBlocks T β (y i)) := by
  obtain ⟨RA, hA1, hA⟩ := partA.{u} hB hδ r
  obtain ⟨RB, hB1, hB⟩ := partB.{u} r
  refine ⟨max RA RB, le_trans hA1 (le_max_left _ _), ?_⟩
  intro G _ _ y h1 h2 N _ hN hmin
  have hy : FppHyp y := ⟨h1, h2⟩
  refine ⟨fun hab hnc => ?_, fun hnab hG0 n T hT hs hn hc hsup hcard hconj b β hb hsurj hinv => ?_⟩
  · obtain ⟨i, hi⟩ := hA G y hy N hN hmin hab hnc
    exact ⟨i, hi.mono (le_max_left _ _) hA1⟩
  · obtain ⟨i, hi⟩ := hB G y hy N hN hmin hnab hG0 n T hT hs hn hc hsup hcard hconj b β hb hsurj hinv
    exact ⟨i, hi.trans (Nat.mul_le_mul_right _ (le_max_right _ _))⟩

end NikolovSegal.RelComm
