module

public import LeanEval.NikolovSegal.Inputs.RelComm.Subdirect
public import Mathlib.GroupTheory.NoncommPiCoprod

/-! # Coordinates: monomial automorphisms of `I → A` and the cycle count

Abstract group-theoretic helpers for NS07 Lemma `subdirect`: an automorphism of `I → A` permuting
the coordinate factors is a `monoAct`; the transport of `card_fix_mul_card_comm_le` along an
isomorphism; and `2 · #cycles + #moved ≤ 2 · |I|`. -/

@[expose] public section

namespace NikolovSegal.RelComm

universe u v

section
variable {I : Type u} [Fintype I] [DecidableEq I] {A : Type v} [Group A] [Finite A]

/-- An automorphism of `I → A` carrying the `i`-th factor into the `τ i`-th factor is monomial. -/
theorem exists_monoAct_of_perm (ψ : (I → A) ≃* (I → A)) (τ : Equiv.Perm I)
    (hτ : ∀ i a, ∃ a', ψ (Pi.mulSingle i a) = Pi.mulSingle (τ i) a') :
    ∃ c : I → MulAut A, ∀ x, ψ x = monoAct τ⁻¹ c x := by
  classical
  let f : ∀ i, A →* A := fun i =>
    (Pi.evalMonoidHom (fun _ : I => A) (τ i)).comp
      (ψ.toMonoidHom.comp (MonoidHom.mulSingle (fun _ : I => A) i))
  have hf : ∀ i a, ψ (Pi.mulSingle i a) = Pi.mulSingle (τ i) (f i a) := by
    intro i a
    obtain ⟨a', ha'⟩ := hτ i a
    have : f i a = a' := by simp [f, ha']
    rw [this, ha']
  have hinj : ∀ i, Function.Injective (f i) := by
    intro i a a' h
    have : ψ (Pi.mulSingle i a) = ψ (Pi.mulSingle i a') := by rw [hf, hf, h]
    exact Pi.mulSingle_injective i (ψ.injective this)
  let c : ∀ i, MulAut A := fun i => MulEquiv.ofBijective (f i)
    ⟨hinj i, (Finite.injective_iff_surjective.1 (hinj i))⟩
  refine ⟨fun s => c (τ⁻¹ s), fun x => ?_⟩
  have key : ∀ S : Finset I, ∀ s, ψ (fun i => if i ∈ S then x i else 1) s =
      if τ⁻¹ s ∈ S then f (τ⁻¹ s) (x (τ⁻¹ s)) else 1 := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      intro s
      have : (fun i => if i ∈ (∅ : Finset I) then x i else 1) = 1 := by funext i; simp
      rw [this, map_one]; simp
    | insert j S hj ih =>
      intro s
      have h1 : (fun i => if i ∈ insert j S then x i else 1) =
          (fun i => if i ∈ S then x i else 1) * Pi.mulSingle j (x j) := by
        funext i
        by_cases hij : i = j
        · subst hij; simp [hj]
        · simp [hij, Pi.mulSingle_eq_of_ne hij]
      rw [h1, map_mul, Pi.mul_apply, ih, hf]
      by_cases hs : τ⁻¹ s = j
      · have : s = τ j := Equiv.Perm.inv_eq_iff_eq.1 hs
        subst this; simp [hj]
      · have : (Pi.mulSingle (τ j) (f j (x j)) : I → A) s = 1 := by
          apply Pi.mulSingle_eq_of_ne
          intro h; apply hs; exact Equiv.Perm.inv_eq_iff_eq.2 h
        have hs' : (Equiv.symm τ) s ≠ j := hs
        simp [this, hs']
  funext s
  have := key Finset.univ s
  simp only [Finset.mem_univ, if_true] at this
  show ψ x s = (c (τ⁻¹ s)) (x (τ⁻¹ s))
  exact this

/-- Transport of `card_fix_mul_card_comm_le` along an isomorphism `Ψ : H ≃* (I → A)`. -/
theorem card_fix_comm_le_of_equiv {H : Type*} [Group H] (Ψ : H ≃* (I → A)) (φ : H → H)
    (σ : Equiv.Perm I) (a : I → MulAut A) (hφ : ∀ h, Ψ (φ h) = monoAct σ a (Ψ h))
    (D : Set H) (B : I → Subgroup A) (b : ℕ) (hb : ∀ s, Nat.card (B s) = b)
    (hBinv : ∀ s, ∀ x ∈ B (σ s), a s x ∈ B s) (hD : ∀ w ∈ D, ∀ s, Ψ w s ∈ B s) :
    Nat.card {c : H // φ c = c} * Nat.card {w : H // (∃ n, w = n⁻¹ * φ n) ∧ w ∈ D} ≤
      Nat.card A ^ Nat.card (Quotient (Equiv.Perm.SameCycle.setoid σ)) *
        b ^ (Fintype.card I - Nat.card (Quotient (Equiv.Perm.SameCycle.setoid σ))) := by
  refine le_trans ?_ (card_fix_mul_card_comm_le σ a B b hb hBinv)
  have h1 : Nat.card {c : H // φ c = c} = Nat.card {x : I → A // monoAct σ a x = x} := by
    refine Nat.card_congr (Equiv.subtypeEquiv Ψ.toEquiv fun c => ?_)
    show φ c = c ↔ monoAct σ a (Ψ c) = Ψ c
    rw [← hφ]
    exact ⟨fun h => by rw [h], fun h => Ψ.injective h⟩
  rw [h1]
  refine Nat.mul_le_mul_left _ (Nat.card_le_card_of_injective
    (fun w => (⟨Ψ w.1, ?_, fun s => hD _ w.2.2 s⟩ :
      {y : I → A // (∃ x, y = x⁻¹ * monoAct σ a x) ∧ ∀ s, y s ∈ B s})) ?_)
  · obtain ⟨n, hn⟩ := w.2.1
    refine ⟨Ψ n, ?_⟩
    rw [hn, map_mul, map_inv, hφ]
  · intro w w' h
    exact Subtype.ext (Ψ.injective (congrArg Subtype.val h))

/-- Cycle count: `2 · #cycles + #moved points ≤ 2 · |I|`. -/
theorem two_mul_card_cycles_add_le (σ : Equiv.Perm I) :
    2 * Nat.card (Quotient (Equiv.Perm.SameCycle.setoid σ)) + Nat.card {s : I // σ s ≠ s} ≤
      2 * Fintype.card I := by
  classical
  set Q := Quotient (Equiv.Perm.SameCycle.setoid σ)
  have hfix : Nat.card {s : I // σ s = s} + Nat.card {s : I // σ s ≠ s} = Fintype.card I := by
    rw [← Nat.card_eq_fintype_card, ← Nat.card_sum]
    exact Nat.card_congr (Equiv.sumCompl (fun s : I => σ s = s))
  let Q1 := {c : Q // ∃ s, σ s = s ∧ Quotient.mk _ s = c}
  let Q2 := {c : Q // ¬ ∃ s, σ s = s ∧ Quotient.mk _ s = c}
  have hQ : Nat.card Q1 + Nat.card Q2 = Nat.card Q := by
    rw [← Nat.card_sum]
    exact (Nat.card_congr (Equiv.sumCompl (fun c : Q => ∃ s, σ s = s ∧ Quotient.mk _ s = c))).symm ▸
        rfl
  have h1 : Nat.card Q1 ≤ Nat.card {s : I // σ s = s} := by
    refine Nat.card_le_card_of_surjective (fun s => ⟨Quotient.mk _ s.1, s.1, s.2, rfl⟩) ?_
    rintro ⟨c, s, hs, rfl⟩
    exact ⟨⟨s, hs⟩, rfl⟩
  have h2 : 2 * Nat.card Q2 ≤ Nat.card {s : I // σ s ≠ s} := by
    have hout : ∀ c : Q2, σ (Quotient.out c.1) ≠ Quotient.out c.1 := by
      intro c h
      exact c.2 ⟨_, h, Quotient.out_eq c.1⟩
    let F : Q2 × Bool → {s : I // σ s ≠ s} := fun p =>
      if p.2 then ⟨σ (Quotient.out p.1.1), fun h => hout p.1 (σ.injective (h.trans rfl))⟩
      else ⟨Quotient.out p.1.1, hout p.1⟩
    have hF : Function.Injective F := by
      have hcls : ∀ p, (Quotient.mk (Equiv.Perm.SameCycle.setoid σ) (F p).1 : Q) = p.1.1 := by
        rintro ⟨c, t⟩
        cases t
        · simp only [F, Bool.false_eq_true, if_false]; exact Quotient.out_eq c.1
        · simp only [F, if_true]
          refine Eq.trans (Quotient.sound ?_) (Quotient.out_eq c.1)
          show Equiv.Perm.SameCycle σ _ _
          exact Equiv.Perm.sameCycle_apply_left.2 (Equiv.Perm.SameCycle.refl _ _)
      intro p q h
      have hc : p.1 = q.1 := Subtype.ext ((hcls p).symm.trans ((congrArg _ (congrArg Subtype.val
          h)).trans
        (hcls q)))
      obtain ⟨c, t⟩ := p
      obtain ⟨c', t'⟩ := q
      simp only at hc
      subst hc
      refine Prod.ext rfl ?_
      cases t <;> cases t'
      · rfl
      · exfalso
        have := congrArg Subtype.val h
        simp only [F, Bool.false_eq_true, if_false, if_true] at this
        exact hout c this.symm
      · exfalso
        have := congrArg Subtype.val h
        simp only [F, Bool.false_eq_true, if_false, if_true] at this
        exact hout c this
      · rfl
    have := Nat.card_le_card_of_injective F hF
    rw [Nat.card_prod, Nat.card_eq_fintype_card (α := Bool)] at this
    simpa [mul_comm] using this
  omega

end

end NikolovSegal.RelComm
