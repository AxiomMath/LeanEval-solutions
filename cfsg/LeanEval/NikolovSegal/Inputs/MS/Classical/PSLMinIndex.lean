module

public import Mathlib.GroupTheory.GroupAction.Quotient
public import Mathlib.GroupTheory.Subgroup.Simple
public import Mathlib.Tactic.Linarith
public import Mathlib.GroupTheory.Index
public import CFSG.HardMathSupport.Meierfrankenfeld.LieOdd.LnOrbit
public import CFSG.LocalAnalysis.ComponentClassification.OutcomeLocalCTILinearSocleField
public import Mathlib.SetTheory.Cardinal.Finite

/-!
# Minimal index via a homogeneous abelian subgroup (Burnside counting)

**Lemma.**  Let `G` be a finite simple group, `φ : U →* G` an injective homomorphism from a
non-trivial finite group `U` all of whose non-trivial images are `G`-conjugate.  Then every proper
subgroup `H < G` has index `≥ |U|`.

Proof: `U` acts on `X = G/H`; all non-identity elements have the same number `f` of fixed points,
so Burnside gives `t + (|U|-1) f = N |U|` (`t = |X|`, `N` = number of orbits).  Since `G` is
simple, `U` does not act trivially, so `f < t`, whence `N > f` and `t ≥ |U|`.
-/

@[expose] public section

namespace NikolovSegal.MS.PSL.MinIndex

open MulAction

theorem arith_aux {t f N Q : ℕ} (hQ : 1 ≤ Q) (hf : f < t) (h : t + (Q - 1) * f = N * Q) :
    Q ≤ t := by
  obtain ⟨Q', rfl⟩ : ∃ Q', Q = Q' + 1 := ⟨Q - 1, by omega⟩
  simp only [Nat.add_sub_cancel] at h
  by_contra hlt
  push Not at hlt
  rcases Nat.lt_or_ge f N with hN | hN
  · have : (f + 1) * (Q' + 1) ≤ N * (Q' + 1) := Nat.mul_le_mul_right _ hN
    nlinarith
  · have : N * (Q' + 1) ≤ f * (Q' + 1) := Nat.mul_le_mul_right _ hN
    nlinarith

theorem card_le_index_of_conj {G U : Type*} [Group G] [Finite G] [IsSimpleGroup G]
    [Group U] [Fintype U] [Nontrivial U] (φ : U →* G) (hφ : Function.Injective φ)
    (hconj : ∀ u w : U, u ≠ 1 → w ≠ 1 → ∃ g : G, g * φ u * g⁻¹ = φ w)
    {H : Subgroup G} (hH : H ≠ ⊤) : Fintype.card U ≤ H.index := by
  classical
  haveI : Fintype G := Fintype.ofFinite G
  haveI : Fintype (G ⧸ H) := Fintype.ofFinite _
  letI : MulAction U (G ⧸ H) := MulAction.compHom (G ⧸ H) φ
  have hsmul : ∀ (u : U) (x : G ⧸ H), u • x = φ u • x := fun _ _ => rfl
  have hburn := MulAction.sum_card_fixedBy_eq_card_orbits_mul_card_group U (G ⧸ H)
  simp only [← Nat.card_eq_fintype_card] at hburn
  have hcore : H.normalCore = ⊥ := by
    rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal H.normalCore with h | h
    · exact h
    · exact absurd (eq_top_iff.2 (h ▸ H.normalCore_le)) hH
  -- a non-fixed point for every `u ≠ 1`
  have hmove : ∀ u : U, u ≠ 1 → ∃ x : G ⧸ H, u • x ≠ x := by
    intro u hu
    by_contra hc
    push Not at hc
    apply hu
    apply hφ
    rw [map_one]
    have : φ u ∈ H.normalCore := by
      intro b
      have := hc (b⁻¹ : G)
      rw [hsmul] at this
      have h2 : (((φ u * b⁻¹ : G)) : G ⧸ H) = ((b⁻¹ : G) : G ⧸ H) := this
      have := QuotientGroup.eq.1 h2.symm
      simpa [mul_assoc] using this
    rw [hcore] at this
    exact this
  obtain ⟨u0, hu0⟩ := exists_ne (1 : U)
  set f := Nat.card (fixedBy (G ⧸ H) u0) with hfdef
  have hfix : ∀ u : U, u ≠ 1 → Nat.card (fixedBy (G ⧸ H) u) = f := by
    intro u hu
    obtain ⟨g, hg⟩ := hconj u u0 hu hu0
    apply Nat.card_congr
    refine Equiv.subtypeEquiv (MulAction.toPerm g) (fun x => ?_)
    simp only [MulAction.mem_fixedBy, hsmul, MulAction.toPerm_apply]
    constructor
    · intro hx
      rw [← hg]
      simp only [mul_smul, inv_smul_smul, hx]
    · intro hx
      refine MulAction.injective g ?_
      show g • φ u • x = g • x
      rw [← hx, ← hg]
      simp only [mul_smul, inv_smul_smul]
  have hf0 : Nat.card (fixedBy (G ⧸ H) (1 : U)) = Nat.card (G ⧸ H) := by
    have : fixedBy (G ⧸ H) (1 : U) = Set.univ :=
      Set.eq_univ_of_forall fun x => by rw [MulAction.mem_fixedBy]; exact one_smul _ _
    rw [this]
    simp
  have hflt : f < Nat.card (G ⧸ H) := by
    obtain ⟨x, hx⟩ := hmove u0 hu0
    exact Finite.card_subtype_lt (p := fun y => y ∈ fixedBy (G ⧸ H) u0) (x := x) hx
  have hsum : ∑ u : U, Nat.card (fixedBy (G ⧸ H) u) =
      Nat.card (G ⧸ H) + (Fintype.card U - 1) * f := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (1 : U)), hf0]
    congr 1
    rw [Finset.sum_congr rfl (fun u hu => hfix u (Finset.ne_of_mem_erase hu)),
      Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
      smul_eq_mul]
  rw [hsum] at hburn
  have h2 : Nat.card (G ⧸ H) + (Fintype.card U - 1) * f =
      Nat.card (Quotient (orbitRel U (G ⧸ H))) * Fintype.card U := by
    rw [hburn, Nat.card_eq_fintype_card (α := U)]
  exact arith_aux Fintype.card_pos hflt h2

open CFSG.LocalAnalysis.ComponentInitial CFSG.HardMathSupport.Meierfrankenfeld.LieOdd in
/-- **Min index** of `PSL_{m+1}(K)`, `m ≥ 2`: every proper subgroup has index `≥ |K|^m`.
The column group `K^m` of transvections (`uHom`) has all non-identity elements conjugate under
`GL`-type Levi elements (`tHom`); apply `card_le_index_of_conj`. -/
theorem card_pow_le_index {m : ℕ} (hm : 2 ≤ m) {K : Type} [Field K] [Fintype K]
    (H : Subgroup (LinearFlag.projectiveSL (m + 1) K)) (hH : H ≠ ⊤) :
    Fintype.card K ^ m ≤ H.index := by
  classical
  haveI : IsSimpleGroup (LinearFlag.projectiveSL (m + 1) K) :=
    CFSG.ComponentClassification.OutcomeLocal.isSimpleGroup_projectiveSL (by omega)
  haveI : Nontrivial (Multiplicative (Fin m → K)) :=
    ⟨⟨Multiplicative.ofAdd (Pi.single ⟨0, by omega⟩ 1), 1, fun h => by
      have := congrFun (Multiplicative.ofAdd.injective h) ⟨0, by omega⟩
      simp at this⟩⟩
  have key := card_le_index_of_conj (uHom (K := K) (m := m)) uHom_injective ?_ hH
  · simpa [Fintype.card_multiplicative] using key
  · intro c d hc hd
    have hc' : c.toAdd ≠ 0 := fun h => hc (Multiplicative.toAdd.injective (by simpa using h))
    have hd' : d.toAdd ≠ 0 := fun h => hd (Multiplicative.toAdd.injective (by simpa using h))
    obtain ⟨A, hA⟩ := exists_SL_mulVec_eq hm hc' hd'
    refine ⟨tHom A, ?_⟩
    rw [tHom_conj_uHom, hA]
    rfl

end NikolovSegal.MS.PSL.MinIndex
