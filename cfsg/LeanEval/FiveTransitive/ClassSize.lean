module

public import Mathlib.GroupTheory.GroupAction.MultipleTransitivity
public import Mathlib.GroupTheory.Perm.Support
public import Mathlib.Data.Fintype.CardEmbedding

public section

namespace CFSG.Applications.LeanEval.FiveTransitive

open MulAction

/-- **Node CC** (class-size bound). In a 4-transitive group of degree `n`, an element `g` moving
`m ≥ 5` points has at least `n(n-1)(n-2)(n-3) / (m(m-1))` conjugates.
Proof: for every injective `(y₁,z₁,y₂,z₂)` the number of conjugates `h` of `g` with `h y₁ = z₁`,
`h y₂ = z₂` is the same (conjugate by `G`, which is transitive on injective 4-tuples); summing over
tuples counts, for each conjugate `h`, at most `m(m-1)` pairs `(y₁, y₂)` of distinct moved points,
and the common value is `≥ 1` because `g` itself has a valid tuple (`m ≥ 5`). -/
theorem descFactorial_four_le_card_conj {G X : Type*} [Group G] [Finite G] [Fintype X] [DecidableEq X]
    [MulAction G X] (h4 : IsMultiplyPretransitive G X 4) (g : G)
    (hm : 5 ≤ (Finset.univ.filter fun x : X => g • x ≠ x).card) :
    (Fintype.card X).descFactorial 4 ≤
      Nat.card {h : G // IsConj g h} *
        ((Finset.univ.filter fun x : X => g • x ≠ x).card *
          ((Finset.univ.filter fun x : X => g • x ≠ x).card - 1)) := by
  classical
  haveI : Fintype G := Fintype.ofFinite G
  set S : Finset X := Finset.univ.filter fun x : X => g • x ≠ x with hS
  have hpre : IsPretransitive G (Fin 4 ↪ X) := h4
  -- conjugates have moved sets of the same size
  have hmoved : ∀ h : G, IsConj g h →
      (Finset.univ.filter fun x : X => h • x ≠ x).card = S.card := by
    intro h hh
    obtain ⟨c, hc⟩ := isConj_iff.mp hh
    symm
    refine Finset.card_equiv (MulAction.toPerm c) ?_
    intro x
    simp only [hS, Finset.mem_filter, Finset.mem_univ, true_and, MulAction.toPerm_apply]
    rw [← hc, mul_smul, mul_smul, inv_smul_smul]
    exact (smul_left_cancel_iff c).symm.not
  -- a tuple realised by `g`
  obtain ⟨y1, hy1⟩ : S.Nonempty := Finset.card_pos.mp (by omega)
  have hcard : 0 < (S \ {y1, g • y1, g⁻¹ • y1}).card := by
    have h3 : ({y1, g • y1, g⁻¹ • y1} : Finset X).card ≤ 3 := by
      refine (Finset.card_insert_le _ _).trans ?_
      have := Finset.card_insert_le (g • y1) {g⁻¹ • y1}
      simp at this ⊢; omega
    have := Finset.le_card_sdiff ({y1, g • y1, g⁻¹ • y1} : Finset X) S
    omega
  obtain ⟨y2, hy2⟩ := Finset.card_pos.mp hcard
  simp only [hS, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.mem_insert, Finset.mem_singleton, not_or] at hy1 hy2
  obtain ⟨hy2m, hn1, hn2, hn3⟩ := hy2
  have hg3 : g • y2 ≠ y1 := fun h => hn3 (by rw [← h]; simp)
  have hg4 : g • y2 ≠ g • y1 := fun h => hn1 (smul_left_cancel g h)
  have hinj : Function.Injective (![y1, g • y1, y2, g • y2] : Fin 4 → X) := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [eq_comm]
  let t0 : Fin 4 ↪ X := ⟨_, hinj⟩
  -- every tuple is realised by some conjugate
  have hreal : ∀ t : Fin 4 ↪ X, ∃ h : G, IsConj g h ∧ h • t 0 = t 1 ∧ h • t 2 = t 3 := by
    intro t
    obtain ⟨γ, hγ⟩ := hpre.exists_smul_eq t0 t
    refine ⟨γ * g * γ⁻¹, ?_, ?_, ?_⟩
    · exact (isConj_iff.mpr ⟨γ, rfl⟩)
    · have h0 := DFunLike.congr_fun hγ 0
      have h1 := DFunLike.congr_fun hγ 1
      simp [t0] at h0 h1
      rw [← h0, ← h1, mul_smul, mul_smul, inv_smul_smul]
    · have h0 := DFunLike.congr_fun hγ 2
      have h1 := DFunLike.congr_fun hγ 3
      simp [t0] at h0 h1
      rw [← h0, ← h1, mul_smul, mul_smul, inv_smul_smul]
  set Cs : Finset G := Finset.univ.filter (IsConj g) with hCs
  have hNat : Nat.card {h : G // IsConj g h} = Cs.card := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  -- each conjugate realises few tuples
  have hfew : ∀ h ∈ Cs, (Finset.univ.filter fun t : Fin 4 ↪ X =>
      h • t 0 = t 1 ∧ h • t 2 = t 3).card ≤ S.card * (S.card - 1) := by
    intro h hh
    have hh' : IsConj g h := by simpa [hCs] using hh
    set Sh : Finset X := Finset.univ.filter fun x : X => h • x ≠ x with hSh
    have := hmoved h hh'
    calc _ ≤ Sh.offDiag.card := by
          refine Finset.card_le_card_of_injOn (fun t => (t 0, t 2)) ?_ ?_
          · intro t ht
            simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at ht
            obtain ⟨e1, e2⟩ := ht
            simp only [Finset.coe_offDiag, Set.mem_prod, Finset.mem_coe, Set.mem_offDiag, hSh,
              Finset.mem_filter, Finset.mem_univ, true_and]
            refine ⟨?_, ?_, ?_⟩
            · rw [e1]; exact fun h => by simpa using t.injective h
            · rw [e2]; exact fun h => by simpa using t.injective h
            · exact fun h => by simpa using t.injective h
          · intro t ht t' ht' htt
            simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at ht ht'
            simp only [Prod.mk.injEq] at htt
            ext i
            fin_cases i
            · exact htt.1
            · simp [← ht.1, ← ht'.1, htt.1]
            · exact htt.2
            · simp [← ht.2, ← ht'.2, htt.2]
      _ = S.card * (S.card - 1) := by
          rw [Finset.offDiag_card, this]; simp [Nat.mul_sub]
  have hsum : Fintype.card (Fin 4 ↪ X) ≤ Cs.card * (S.card * (S.card - 1)) := by
    calc Fintype.card (Fin 4 ↪ X) = ∑ _t : Fin 4 ↪ X, 1 := by simp
      _ ≤ ∑ t : Fin 4 ↪ X, (Cs.filter fun h => h • t 0 = t 1 ∧ h • t 2 = t 3).card := by
          apply Finset.sum_le_sum
          intro t _
          obtain ⟨h, hh, h1, h2⟩ := hreal t
          exact Finset.card_pos.mpr ⟨h, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hh⟩, h1, h2⟩⟩
      _ = ∑ h ∈ Cs, (Finset.univ.filter fun t : Fin 4 ↪ X =>
            h • t 0 = t 1 ∧ h • t 2 = t 3).card := by
          simp only [Finset.card_filter]
          exact Finset.sum_comm' (by intro t h; simp)
      _ ≤ ∑ _h ∈ Cs, S.card * (S.card - 1) := Finset.sum_le_sum hfew
      _ = _ := by simp
  rw [hNat]
  simpa [Fintype.card_embedding_eq] using hsum

end CFSG.Applications.LeanEval.FiveTransitive
