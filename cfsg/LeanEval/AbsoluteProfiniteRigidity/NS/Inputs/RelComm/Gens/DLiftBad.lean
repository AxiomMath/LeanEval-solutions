module

public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.RelComm.Gens.FppThm
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.RelComm.Gens.Chain
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.RelComm.Gens.Blocks
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.RelComm.G0

/-! # GENS: D-lifting, the structure of a bad minimal normal subgroup and the swapping `y_i`

A bad (`¬ NonabBig`) non-abelian minimal normal subgroup `M ≤ G₀` of `Q` is `T0 × T1` with `T0, T1`
non-abelian simple, permuted by `Q`; and by `fppThm` (block system of two blocks) some `y_i`
swaps `T0` and `T1`. -/

@[expose] public section

namespace NikolovSegal.RelComm

universe u

section

variable {Q : Type u} [Group Q]

theorem cj_inv_eq {x : Q} {A B : Subgroup Q} (h : cjSub x A = B) : cjSub x⁻¹ B = A := by
  rw [← h, cj_cj, inv_mul_cancel, cj_one]

theorem cj_injective {x : Q} {A B : Subgroup Q} (h : cjSub x A = cjSub x B) : A = B := by
  have := congrArg (cjSub x⁻¹) h
  rwa [cj_cj, cj_cj, inv_mul_cancel, cj_one, cj_one] at this

theorem mem_of_cj_eq {x : Q} {A B : Subgroup Q} (h : cjSub x A = B) {s : Q} (hs : s ∈ A) :
    x * s * x⁻¹ ∈ B := by
  rw [← h]
  exact ⟨s, hs, rfl⟩

theorem dich2 (T : Fin 2 → Subgroup Q) (hinj : Function.Injective T) (x : Q)
    (hconj : ∀ i, ∃ j, cjSub x (T i) = T j) :
    (cjSub x (T 0) = T 0 ∧ cjSub x (T 1) = T 1) ∨ (cjSub x (T 0) = T 1 ∧ cjSub x (T 1) = T 0) := by
  have h01 : T 0 ≠ T 1 := fun h => absurd (hinj h) (by decide)
  obtain ⟨j0, h0⟩ := hconj 0
  obtain ⟨j1, h1⟩ := hconj 1
  fin_cases j0 <;> fin_cases j1
  · exact absurd (cj_injective (h0.trans h1.symm)) h01
  · exact Or.inl ⟨h0, h1⟩
  · exact Or.inr ⟨h0, h1⟩
  · exact absurd (cj_injective (h0.trans h1.symm)) h01

/-- Conjugating a swapping element by anything keeps it swapping. -/
theorem swap_conj {T0 T1 : Subgroup Q} {x g : Q}
    (hx : (cjSub x T0 = T0 ∧ cjSub x T1 = T1) ∨ (cjSub x T0 = T1 ∧ cjSub x T1 = T0))
    (hg : cjSub g T0 = T1 ∧ cjSub g T1 = T0) :
    cjSub (x⁻¹ * g * x) T0 = T1 ∧ cjSub (x⁻¹ * g * x) T1 = T0 := by
  have e : ∀ T, cjSub (x⁻¹ * g * x) T = cjSub x⁻¹ (cjSub g (cjSub x T)) := fun T => by
    rw [cj_cj, cj_cj, mul_assoc]
  rcases hx with ⟨h0, h1⟩ | ⟨h0, h1⟩
  · rw [e, e, h0, h1, hg.1, hg.2]
    exact ⟨cj_inv_eq h1, cj_inv_eq h0⟩
  · rw [e, e, h0, h1, hg.1, hg.2]
    exact ⟨cj_inv_eq h1, cj_inv_eq h0⟩

theorem isMulCommutative_of_commutator_le_bot {N : Subgroup Q} (h : ⁅N, N⁆ ≤ ⊥) :
    IsMulCommutative N := by
  refine ⟨⟨fun a b => ?_⟩⟩
  have := Subgroup.commutator_le.1 h a.1 a.2 b.1 b.2
  rw [Subgroup.mem_bot, commutatorElement_def] at this
  apply Subtype.ext
  calc (a * b : N).1 = (a.1 * b.1 * a.1⁻¹ * b.1⁻¹) * (b.1 * a.1) := by simp [mul_assoc]
    _ = (b * a : N).1 := by rw [this, one_mul]; rfl

end

variable {Q : Type u} [Group Q] [Finite Q]

theorem bad_swap (hB : NikolovSegal.BoundedGenSimple.{u}) (hδ : KeyThm.QuasisimpleCommWidth.{u})
    (hO : NikolovSegal.OutDerivedBound.{u}) (r : ℕ) (y : Fin r → Q)
    (h1 : commutator Q ⊔ Subgroup.closure (Set.range y) = ⊤)
    (h2 : finG0 Q ⊔ Subgroup.closure (Set.range y) = ⊤)
    (M : Subgroup Q) [hMn : M.Normal] (hM0 : M ≠ ⊥)
    (hmin : ∀ P : Subgroup Q, P.Normal → P ≤ M → P = ⊥ ∨ P = M)
    (hnab : ¬ IsMulCommutative M) (hbad : ¬ NonabBig M) (hG0 : M ≤ finG0 Q) :
    ∃ T0 T1 : Subgroup Q, IsSimpleGroup T0 ∧ IsSimpleGroup T1 ∧ ¬ IsMulCommutative T0 ∧
      ¬ IsMulCommutative T1 ∧ (∀ a ∈ T0, ∀ b ∈ T1, a * b = b * a) ∧ T0 ⊔ T1 = M ∧
      (∀ x : Q, (cjSub x T0 = T0 ∧ cjSub x T1 = T1) ∨ (cjSub x T0 = T1 ∧ cjSub x T1 = T0)) ∧
      ∃ i, cjSub (y i) T0 = T1 ∧ cjSub (y i) T1 = T0 := by
  obtain ⟨R, hR1, hR⟩ := fppThm hB hδ hO r
  unfold NonabBig at hbad
  push Not at hbad
  obtain ⟨n, T, hTle, hTs, hTn, hTc, hsup, hcard, hconj, hn3⟩ := hbad
  have hn : n = 0 ∨ n = 1 ∨ n = 2 := by omega
  rcases hn with rfl | rfl | rfl
  · exfalso
    apply hM0
    rw [← hsup]
    exact iSup_of_empty T
  · exfalso
    have hTM : T 0 = M := by
      rw [← hsup]
      exact le_antisymm (le_iSup T 0) (iSup_le fun i => by rw [Subsingleton.elim i 0])
    obtain ⟨M', hM'l, hM'u, hinv⟩ := not_simple_of_le_finG0 (A := M) (B := ⊥) hMn
      Subgroup.normal_bot (bot_lt_iff_ne_bot.2 hM0) hG0 (fun P hP _ hPM => hmin P hP hPM)
      (fun h => hnab (isMulCommutative_of_commutator_le_bot h))
    haveI : IsSimpleGroup (T 0) := hTs 0
    haveI : (M'.subgroupOf (T 0)).Normal := by
      refine ⟨fun n hn g => ?_⟩
      rw [Subgroup.mem_subgroupOf] at hn ⊢
      have := hinv g.1 (hTM ▸ g.2) n.1 hn
      simpa [mul_assoc] using this
    rcases (inferInstance : (M'.subgroupOf (T 0)).Normal).eq_bot_or_eq_top with h | h
    · apply hM'l.ne'
      rw [eq_bot_iff]
      intro z hz
      have hzM : z ∈ T 0 := hTM ▸ hM'u.le hz
      have : (⟨z, hzM⟩ : T 0) ∈ M'.subgroupOf (T 0) := hz
      rw [h, Subgroup.mem_bot] at this
      simpa using congrArg Subtype.val this
    · apply hM'u.ne
      apply le_antisymm hM'u.le
      rw [← hTM]
      intro z hz
      have : (⟨z, hz⟩ : T 0) ∈ M'.subgroupOf (T 0) := by rw [h]; trivial
      exact this
  · -- two factors
    have hinj : Function.Injective T := by
      intro i j hij
      by_contra hne
      have hc : ∀ a ∈ T i, ∀ b ∈ T i, a * b = b * a := fun a ha b hb =>
        hTc i j hne a ha b (hij ▸ hb)
      apply hTn i
      exact ⟨⟨fun a b => Subtype.ext (hc a.1 a.2 b.1 b.2)⟩⟩
    have hsup2 : T 0 ⊔ T 1 = M := by
      rw [← hsup]
      refine le_antisymm (sup_le (le_iSup T 0) (le_iSup T 1)) (iSup_le fun i => ?_)
      fin_cases i
      · exact le_sup_left
      · exact le_sup_right
    have hdich : ∀ x : Q, (cjSub x (T 0) = T 0 ∧ cjSub x (T 1) = T 1) ∨
        (cjSub x (T 0) = T 1 ∧ cjSub x (T 1) = T 0) := fun x => dich2 T hinj x (hconj x)
    refine ⟨T 0, T 1, hTs 0, hTs 1, hTn 0, hTn 1,
      fun a ha b hb => hTc 0 1 (by decide) a ha b hb, hsup2, hdich, ?_⟩
    have hbl : BlockInvariant T (id : Fin 2 → Fin 2) := by
      intro x i i' j j' hii hj hj'
      have : i = i' := hii
      subst this
      exact hinj (hj.symm.trans hj')
    obtain ⟨i, hi⟩ := (hR Q y h1 h2 M hM0 hmin).2 hnab hG0 2 T hTle hTs hTn hTc hsup hcard hconj
      2 id le_rfl Function.surjective_id hbl
    have hne : movedBlocks T (id : Fin 2 → Fin 2) (y i) ≠ 0 := by
      intro h0
      rw [h0, Nat.mul_zero] at hi
      omega
    have hne' : Nonempty {c : Fin 2 // ∃ i' j, (id : Fin 2 → Fin 2) i' = c ∧
        (T i').map (MulAut.conj (y i)).toMonoidHom = T j ∧ (id : Fin 2 → Fin 2) j ≠ c} := by
      by_contra h0
      rw [not_nonempty_iff] at h0
      exact hne (Nat.card_of_isEmpty)
    obtain ⟨c, i', j, hc, hmap, hj⟩ := hne'.some
    refine ⟨i, ?_⟩
    rcases hdich (y i) with ⟨ha, hb⟩ | hs
    · exfalso
      apply hj
      have : cjSub (y i) (T i') = T i' := by fin_cases i' <;> assumption
      have hji := hinj (hmap.symm.trans this)
      rw [show id j = j from rfl, hji]; exact hc
    · exact hs

end NikolovSegal.RelComm
