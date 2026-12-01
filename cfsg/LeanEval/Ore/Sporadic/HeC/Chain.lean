module

public import LeanEval.Ore.Sporadic.CertKitBig.Trees
public import LeanEval.Ore.Sporadic.HeC.ChainChk
public import LeanEval.Ore.Sporadic.HeC.Model

/-!
# He: facts about the chain tables

Letters are group elements, the trees give transversals, the chain decomposes `Gp`, and the
orbital labelling is `Gp`-invariant.
-/

public section

namespace CFSG.LeanEval.Ore.HeC

open Equiv CFSG.LeanEval.Ore.CertKitBig CFSG.Sporadic.He

attribute [-instance] instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

theorem HD_nl : HD.nl = NL := rfl

theorem chk_all {l : ℕ} (hl : l < NL) {f : ℕ → ℕ → Bool}
    (h : (List.range NL).all (fun l => (List.range 2058).all fun p => f l p) = true) :
    ∀ p < 2058, f l p = true := by
  intro p hp
  rw [List.all_eq_true] at h
  have := h l (List.mem_range.2 hl)
  rw [List.all_eq_true] at this
  exact this p (List.mem_range.2 hp)

/-- a letter table pair describes a group element -/
@[expose] def Spec (l : ℕ) (σ : P 2058) : Prop :=
  σ ∈ Gp ∧ (∀ p < 2058, HD.Lt l p = app σ p) ∧ (∀ p < 2058, HD.Li l p = app σ⁻¹ p)

theorem word_spec : ∀ w : List (ℕ × Bool), (∀ us ∈ w, ∃ σ, Spec us.1 σ) →
    ∃ σ ∈ Gp, (∀ p < 2058, evalW w p = app σ p) ∧ (∀ p < 2058, evalWi w p = app σ⁻¹ p)
  | [], _ => ⟨1, Gp.one_mem, fun p _ => by simp [evalW, app_one], fun p _ => by simp [evalWi, app_one]⟩
  | (u, s) :: w, h => by
    obtain ⟨σ', hσ', e1, e2⟩ := word_spec w (fun us hus => h us (List.mem_cons_of_mem _ hus))
    obtain ⟨σu, hσu, f1, f2⟩ := h (u, s) (List.mem_cons_self ..)
    cases s
    · refine ⟨σu * σ', Gp.mul_mem hσu hσ', fun p hp => ?_, fun p hp => ?_⟩
      · simp only [evalW, Bool.false_eq_true, if_false]
        rw [e1 p hp, f1 _ (app_lt _ hp), app_mul]
      · simp only [evalWi, Bool.false_eq_true, if_false]
        rw [f2 p hp, e2 _ (app_lt _ hp), mul_inv_rev, app_mul]
    · refine ⟨σu⁻¹ * σ', Gp.mul_mem (Gp.inv_mem hσu) hσ', fun p hp => ?_, fun p hp => ?_⟩
      · simp only [evalW, if_true]
        rw [e1 p hp, f2 _ (app_lt _ hp), app_mul]
      · simp only [evalWi, if_true]
        rw [f1 p hp, e2 _ (app_lt _ hp), mul_inv_rev, inv_inv, app_mul]

theorem letter_exists : ∀ l, l < NL → ∃ σ, Spec l σ := by
  intro l
  induction l using Nat.strong_induction_on with
  | _ l ih =>
    intro hl
    have hlet := chk_all (f := fun l p => decide (HD.Li l p < 2058) && (HD.Lt l (HD.Li l p) == p)) hl letOK_true
    -- letters 0 and 1 are the images of the generators
    have key : ∀ (σ : P 2058), σ ∈ Gp → (∀ p < 2058, HD.Lt l p = app σ p) → Spec l σ := by
      intro σ hσ hL
      refine ⟨hσ, hL, fun p hp => ?_⟩
      have h1 := hlet p hp
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h1
      obtain ⟨hlt, hinv⟩ := h1
      have : app σ (HD.Li l p) = p := by rw [← hL _ hlt]; exact hinv
      calc HD.Li l p = app σ⁻¹ (app σ (HD.Li l p)) := (app_inv_app σ _).symm
        _ = app σ⁻¹ p := by rw [this]
    by_cases h0 : l = 0
    · subst h0
      refine ⟨ρ a, key _ (ρ_mem_Gp a) fun p hp => ?_⟩
      have := l01OK_true
      unfold l01OK at this
      rw [List.all_eq_true] at this
      have h2 := this p (List.mem_range.2 hp)
      simp only [Bool.and_eq_true, beq_iff_eq] at h2
      rw [h2.1]
      unfold app; rw [dif_pos hp]
      exact (ρ_a ⟨p, hp⟩).symm
    by_cases h1 : l = 1
    · subst h1
      refine ⟨ρ b, key _ (ρ_mem_Gp b) fun p hp => ?_⟩
      have := l01OK_true
      unfold l01OK at this
      rw [List.all_eq_true] at this
      have h2 := this p (List.mem_range.2 hp)
      simp only [Bool.and_eq_true, beq_iff_eq] at h2
      rw [h2.2]
      unfold app; rw [dif_pos hp]
      exact (ρ_b ⟨p, hp⟩).symm
    · -- the others are words in the earlier letters
      have hj : l - 2 < NL - 2 := by omega
      have hslp := slpOK_true
      unfold slpOK at hslp
      rw [List.all_eq_true] at hslp
      have hs := hslp (l - 2) (List.mem_range.2 hj)
      simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hs
      obtain ⟨hw, hp⟩ := hs
      have hl2 : l - 2 + 2 = l := by omega
      obtain ⟨σ, hσ, e1, e2⟩ := word_spec (LWs.getD (l - 2) []) (fun us hus => by
        have := hw us hus
        exact ih us.1 (by omega) (by omega))
      refine ⟨σ, hσ, fun p hq => ?_, fun p hq => ?_⟩
      · have := (hp p (List.mem_range.2 hq))
        simp only [Bool.and_eq_true, beq_iff_eq, hl2] at this
        rw [this.1, e1 p hq]
      · have := (hp p (List.mem_range.2 hq))
        simp only [Bool.and_eq_true, beq_iff_eq, hl2] at this
        rw [this.2, e2 p hq]

theorem HD_facts : TreeFacts Gp 5 HD where
  letters := fun l hl => by
    obtain ⟨σ, h1, h2, h3⟩ := letter_exists l hl
    exact ⟨σ, h1, h2, h3⟩
  shape := fun i hi k hk hk0 => by
    have := shapeOK_true
    unfold shapeOK at this
    rw [List.all_eq_true] at this
    have h2 := this i (List.mem_range.2 hi)
    rw [List.all_eq_true] at h2
    have h3 := h2 k (List.mem_range.2 hk)
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h3
    rcases h3 with h | h
    · omega
    · exact h

theorem fixC : ∀ i < 5, ∀ k < HD.cnt i, ∀ j < i, HD.tev i k j = j := by
  intro i hi k hk j hj
  have := fixOK_true
  unfold fixOK at this
  rw [List.all_eq_true] at this
  have h2 := this i (List.mem_range.2 hi)
  rw [List.all_eq_true] at h2
  have h3 := h2 k (List.mem_range.2 hk)
  rw [List.all_eq_true] at h3
  simpa using h3 j (List.mem_range.2 hj)

theorem posC : ∀ i < 5, ∀ k < HD.cnt i, posH i (HD.tev i k i) = k := by
  intro i hi k hk
  have := posOK_true
  unfold posOK at this
  rw [List.all_eq_true] at this
  have h2 := this i (List.mem_range.2 hi)
  rw [List.all_eq_true] at h2
  simpa using h2 k (List.mem_range.2 hk)

theorem hle : Nat.card Gp ≤ prodC HD.cnt 0 5 := by
  rw [card_Gp]
  have := cardOK_true
  unfold cardOK at this
  simp only [decide_eq_true_eq] at this
  exact this.symm.le

theorem chain :
    (∀ i < 5, ∀ x ∈ Gp, (∀ j < i, app x j = j) →
      ∃ k < HD.cnt i, (∀ j < i, app (HD.tau Gp i k) j = j) ∧ app (HD.tau Gp i k) i = app x i) ∧
    (∀ x ∈ Gp, (∀ j < 5, app x j = j) → x = 1) ∧ Nat.card Gp = prodC HD.cnt 0 5 :=
  trees_chain HD HD_facts (by norm_num) fixC posH posC hle

theorem base_Gp : ∀ x ∈ Gp, (∀ j < 5, app x j = j) → x = 1 := chain.2.1

theorem cover_Gp : ∀ i < 5, ∀ x ∈ Gp, (∀ j < i, app x j = j) →
    ∃ k < HD.cnt i, (∀ j < i, app (HD.tau Gp i k) j = j) ∧ app (HD.tau Gp i k) i = app x i :=
  fun i hi x hx hf => by
    obtain ⟨k, hk, h1, h2⟩ := chain.1 i hi x hx hf
    exact ⟨k, hk, h1, h2⟩

end CFSG.LeanEval.Ore.HeC
