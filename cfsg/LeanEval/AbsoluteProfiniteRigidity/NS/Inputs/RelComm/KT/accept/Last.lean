module

public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.RelComm.KT.accept.Defs
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.RelComm.KT.accept.Inner
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.KeyThm.Interface

/-! # `H₃` is acceptable (NS12 Prop `accept`, step 4) -/

@[expose] public section

namespace NikolovSegal.RelComm.AcceptSeries

universe u

open KeyThm
open scoped commutatorElement

section Aux

variable {G : Type u} [Group G]

/-- `[X,Y] = [[X,Y],Y]` for normal `X, Y` with `Y` perfect (three subgroups lemma). -/
theorem commutator_eq_commutator_commutator {X Y : Subgroup G} [X.Normal] [Y.Normal]
    (hY : ⁅Y, Y⁆ = Y) : ⁅X, Y⁆ = ⁅⁅X, Y⁆, Y⁆ := by
  refine le_antisymm ?_ (Subgroup.commutator_le_left _ _)
  set N := ⁅⁅X, Y⁆, Y⁆ with hN
  haveI : N.Normal := Subgroup.commutator_normal _ _
  set f := QuotientGroup.mk' N
  have h0 : ⁅⁅Subgroup.map f X, Subgroup.map f Y⁆, Subgroup.map f Y⁆ = ⊥ := by
    rw [← Subgroup.map_commutator, ← Subgroup.map_commutator]
    rw [← hN]
    rw [eq_bot_iff]; rintro _ ⟨x, hx, rfl⟩; exact (QuotientGroup.eq_one_iff x).mpr hx
  have h1 := Subgroup.commutator_commutator_eq_bot_of_rotate (H₁ := Subgroup.map f Y) (H₂ := Subgroup.map f Y)
    (H₃ := Subgroup.map f X) (by rw [Subgroup.commutator_comm (Subgroup.map f Y) (Subgroup.map f X)]; exact h0) h0
  have hYf : ⁅Subgroup.map f Y, Subgroup.map f Y⁆ = Subgroup.map f Y := by
    rw [← Subgroup.map_commutator, hY]
  rw [hYf, Subgroup.commutator_comm, ← Subgroup.map_commutator] at h1
  intro x hx
  have : f x ∈ (⊥ : Subgroup (G ⧸ N)) := by
    rw [← h1]; exact ⟨x, hx, rfl⟩
  simpa [f] using this

theorem solRes_perfect [Finite G] : ⁅solRes G, solRes G⁆ = solRes G := by
  unfold solRes
  set n := Nat.card G
  have hstab : ∃ k ≤ n, derivedSeries G (k + 1) = derivedSeries G k := by
    by_contra hcon
    push Not at hcon
    have key : ∀ k ≤ n + 1, Nat.card (derivedSeries G k) + k ≤ n := by
      intro k
      induction k with
      | zero => intro _; exact Subgroup.card_subgroup_dvd_card _ |> Nat.le_of_dvd Nat.card_pos
      | succ k ih =>
        intro hk
        have h1 := ih (by omega)
        have hlt : derivedSeries G (k + 1) < derivedSeries G k :=
          lt_of_le_of_ne (by rw [derivedSeries_succ]; exact Subgroup.commutator_le_self _)
            (hcon k (by omega))
        have := Subgroup.card_lt_of_lt hlt
        omega
    have := key (n + 1) le_rfl
    omega
  obtain ⟨k, hk, hkk⟩ := hstab
  have hall : ∀ m, derivedSeries G (k + m) = derivedSeries G k := by
    intro m
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [← add_assoc, derivedSeries_succ, ih, ← derivedSeries_succ, hkk]
  have h1 := hall (n - k)
  rw [show k + (n - k) = n by omega] at h1
  rw [← derivedSeries_succ]
  have h2 := hall (n - k + 1)
  rw [show k + (n - k + 1) = n + 1 by omega] at h2
  exact h2.trans h1.symm

theorem H2_perfect_action [Finite G] (H : Subgroup G) [H.Normal] : ⁅H2 H, solRes G⁆ = H2 H := by
  unfold H2
  exact (commutator_eq_commutator_commutator (X := H1 H) (Y := solRes G) solRes_perfect).symm

theorem H3_le_Dsub (H : Subgroup G) [H.Normal] : H3 H ≤ Dsub H :=
  Subgroup.commutator_le_left _ _

theorem H3_le_H2' (H : Subgroup G) [H.Normal] : H3 H ≤ H2 H := H3_le_H2 H

/-- Commutator with a product `B ⊔ C` lands in `B ⊔ (X ⊓ C)` for normal `X`. -/
theorem commutator_sup_le_sup_inf (X B C : Subgroup G) [X.Normal] [B.Normal] [C.Normal] :
    ⁅X, B ⊔ C⁆ ≤ B ⊔ (X ⊓ C) := by
  rw [Subgroup.commutator_le]
  intro p hp q hq
  obtain ⟨b, hb, c, hc, rfl⟩ := Subgroup.mem_sup_of_normal_right (s := B) (t := C) |>.mp hq
  have h1 : ⁅p, b⁆ ∈ B := Subgroup.commutator_le_right X B (Subgroup.commutator_mem_commutator hp hb)
  have h2 : ⁅p, c⁆ ∈ X ⊓ C :=
    (le_inf (Subgroup.commutator_le_left X C) (Subgroup.commutator_le_right X C))
      (Subgroup.commutator_mem_commutator hp hc)
  have key : ⁅p, b * c⁆ = ⁅p, b⁆ * (b * ⁅p, c⁆ * b⁻¹) := by
    simp only [commutatorElement_def]; group
  rw [key]
  refine Subgroup.mul_mem _ (Subgroup.mem_sup_left h1) ?_
  have : b * ⁅p, c⁆ * b⁻¹ ∈ B ⊔ (X ⊓ C) := by
    have hn : (B ⊔ (X ⊓ C)).Normal := by infer_instance
    exact Subgroup.mul_mem _ (Subgroup.mul_mem _ (Subgroup.mem_sup_left hb)
      (Subgroup.mem_sup_right h2)) (Subgroup.inv_mem _ (Subgroup.mem_sup_left hb))
  exact this

end Aux

section Main

variable {G : Type u} [Group G] [Finite G]

theorem inf_sup_eq_of_le {B M N : Subgroup G} [M.Normal] (hMN : M ≤ N) (hN : N ≤ B ⊔ M) :
    (N ⊓ B) ⊔ M = N := by
  refine le_antisymm (sup_le inf_le_left hMN) fun n hn => ?_
  obtain ⟨b, hb, m, hm, rfl⟩ := (Subgroup.mem_sup_of_normal_right (s := B) (t := M)).mp (hN hn)
  have : b ∈ N := by
    have := N.mul_mem hn (N.inv_mem (hMN hm))
    simpa using this
  exact Subgroup.mul_mem _ (Subgroup.mem_sup_left ⟨this, hb⟩) (Subgroup.mem_sup_right hm)

theorem isMinS_inf {P B A M N : Subgroup G} [M.Normal] [B.Normal] (hMB : M ⊓ B = A)
    (hBM : B ⊔ M = P) (h : QSS.Comp.IsMinS P M N) : QSS.Comp.IsMinS B A (N ⊓ B) := by
  obtain ⟨hMN, hNP, hnorm, hmin⟩ := h
  have hAM : A ≤ M := hMB ▸ inf_le_left
  have hAB : A ≤ B := hMB ▸ inf_le_right
  have hdec := inf_sup_eq_of_le (B := B) hMN.le (hBM ▸ hNP)
  have hBn : B ≤ Subgroup.normalizer (N : Set G) :=
    (hBM ▸ le_sup_left : B ≤ P).trans hnorm
  refine ⟨?_, inf_le_right, ?_, ?_⟩
  · refine lt_of_le_of_ne (le_inf (hAM.trans hMN.le) hAB) fun h => hMN.ne ?_
    rw [← h, sup_eq_right.mpr hAM] at hdec
    exact hdec
  · rw [Subgroup.le_normalizer_iff]
    intro b hb y hy
    refine ⟨?_, ?_⟩
    · exact Subgroup.le_normalizer_iff.mp hBn b hb y hy.1
    · exact B.mul_mem (B.mul_mem hb hy.2) (B.inv_mem hb)
  · intro J hAJ hJN hJn
    have hJn' : B ≤ Subgroup.normalizer (J : Set G) := hJn
    have hnJM : P ≤ Subgroup.normalizer ((J ⊔ M : Subgroup G) : Set G) := by
      rw [← hBM]
      refine sup_le (fun b hb => ?_) ?_
      · refine QSS.Comp.cj_eq_iff.mp ?_; rw [QSS.Comp.cj_sup, QSS.Comp.cj_normal b M,
          QSS.Comp.cj_eq_iff.mpr (hJn' hb)]
      · exact le_sup_right.trans (Subgroup.le_normalizer)
    rcases hmin (J ⊔ M) le_sup_right (sup_le (hJN.trans inf_le_left) hMN.le) hnJM with h | h
    · left
      refine le_antisymm ?_ hAJ
      rw [← hMB]
      exact le_inf (le_sup_left.trans h.le) (hJN.trans inf_le_right)
    · right
      refine le_antisymm hJN fun x hx => ?_
      have hx' : x ∈ J ⊔ M := h ▸ hx.1
      obtain ⟨j, hj, m, hm, rfl⟩ := (Subgroup.mem_sup_of_normal_right (s := J) (t := M)).mp hx'
      have hjB : j ∈ B := (hJN hj).2
      have : m ∈ A := by
        rw [← hMB]
        refine ⟨hm, ?_⟩
        have := B.mul_mem (B.inv_mem hjB) hx.2
        simpa using this
      exact J.mul_mem hj (hAJ this)

theorem no_bad_below_H3 (hO : NikolovSegal.OutDerivedBound.{u}) (H : Subgroup G) [H.Normal]
    (A B : Subgroup G) [hA : A.Normal] [hB : B.Normal] (hBH : B ≤ H3 H) (hAB : A < B)
    (hmin : ∀ M : Subgroup G, M.Normal → A ≤ M → M ≤ B → M = A ∨ M = B)
    (hnc : ¬ ⁅B, B⁆ ≤ A) (hc : Nat.card {M : Subgroup G // QSS.Comp.IsMinS B A M} < 3) :
    False := by
  classical
  haveI : Finite (Subgroup G) := Finite.of_injective _ SetLike.coe_injective
  set C := cmod B A with hC
  have hBH2 : B ≤ H2 H := hBH.trans (H3_le_H2 H)
  have hBD : B ≤ Dsub H := hBH.trans (H3_le_Dsub H)
  have hAC : A ≤ C := fun a ha => mem_cmod.mpr fun b hb =>
    Subgroup.commutator_le_left A B (Subgroup.commutator_mem_commutator ha hb)
  have hBC : B ⊓ C = A := by
    refine le_antisymm ?_ (le_inf hAB.le hAC)
    rcases hmin (B ⊓ C) inferInstance (le_inf hAB.le hAC) inf_le_left with h | h
    · exact h.le
    · exfalso
      refine hnc (Subgroup.commutator_le.mpr fun x hx y hy => ?_)
      exact mem_cmod.mp (h.ge hx).2 y hy
  have hBnC : ¬ B ≤ C := fun h => hAB.ne (by rw [← hBC, inf_eq_left.mpr h])
  set M := H2 H ⊓ C with hM
  have hMB : M ⊓ B = A := by
    refine le_antisymm ?_ (le_inf (le_inf (hAB.le.trans hBH2) hAC) hAB.le)
    rw [← hBC]
    exact fun x hx => ⟨hx.2, hx.1.2⟩
  have hdec : H2 H ≤ B ⊔ M := by
    calc H2 H = ⁅H2 H, solRes G⁆ := (H2_perfect_action H).symm
      _ ≤ ⁅H2 H, B ⊔ C⁆ := Subgroup.commutator_mono le_rfl
          (solRes_le_sup_cmod hO hAB hmin hnc hc)
      _ ≤ B ⊔ M := commutator_sup_le_sup_inf _ _ _
  have hBM : B ⊔ M = H2 H := le_antisymm (sup_le hBH2 inf_le_left) hdec
  have hbad : IsBadBelow (H2 H) M := by
    refine ⟨inferInstance, lt_of_le_of_ne inf_le_left fun h => hBnC ?_, ?_, ?_, ?_⟩
    · intro x hx
      have : x ∈ M := h ▸ hBH2 hx
      exact this.2
    · intro M' hM' hMM' hM'H
      haveI := hM'
      rcases hmin (M' ⊓ B) inferInstance
        (hMB ▸ inf_le_inf_right B hMM') inf_le_right with h | h
      · left
        have := inf_sup_eq_of_le (B := B) hMM' (hBM ▸ hM'H)
        rw [h, sup_eq_right.mpr (hMB ▸ inf_le_left)] at this
        exact this.symm
      · right
        refine le_antisymm hM'H ?_
        rw [← hBM]
        exact sup_le (h ▸ inf_le_left) hMM'
    · intro h
      apply hnc
      rw [← hMB]
      exact le_inf ((Subgroup.commutator_mono hBH2 hBH2).trans h)
        (Subgroup.commutator_le_self _)
    · refine lt_of_le_of_lt ?_ hc
      refine Nat.card_le_card_of_injective
        (fun N => ⟨N.1 ⊓ B, isMinS_inf hMB hBM N.2⟩) ?_
      intro N N' h
      have h' : N.1 ⊓ B = N'.1 ⊓ B := congrArg Subtype.val h
      apply Subtype.ext
      have e1 := inf_sup_eq_of_le (B := B) N.2.1.le (N.2.2.1.trans hBM.ge)
      have e2 := inf_sup_eq_of_le (B := B) N'.2.1.le (N'.2.2.1.trans hBM.ge)
      rw [← e1, ← e2, h']
  have hDM : Dsub H ≤ M := inf_le_right.trans (iInf₂_le M hbad)
  exact hAB.not_ge (hMB ▸ le_inf (hBD.trans hDM) le_rfl)

/-- **`H₃` is acceptable** (NS12 Prop `accept`, step 4). -/
theorem acceptable_H3 (hO : NikolovSegal.OutDerivedBound.{u}) {G : Type u} [Group G] [Finite G]
    (H : Subgroup G) [H.Normal] : Acceptable (H3 H) := by
  refine ⟨le_antisymm (Subgroup.commutator_le_left _ _) ?_, ?_⟩
  · calc H3 H = ⁅H3 H, solRes G⁆ := by
          unfold H3
          exact commutator_eq_commutator_commutator (X := Dsub H) (Y := solRes G) solRes_perfect
      _ ≤ ⁅H3 H, ⊤⁆ := Subgroup.commutator_mono le_rfl le_top
  · intro A B hA hB hBH hAB hmin hnc
    by_contra hc
    exact no_bad_below_H3 hO H A B hBH hAB hmin hnc (not_le.mp hc)

end Main

end NikolovSegal.RelComm.AcceptSeries
