module

public import LeanEval.FiveTransitive.ExcGlueG2

public section

namespace CFSG.Applications.LeanEval.FiveTransitive

open Equiv MulAction CFSG.Blueprint CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley

/-- **`G2(q)`, `p ≠ 3`, is not the socle.** -/
theorem SocleSetup.not_lie_G2_ne3 {X : Type} [Fintype X] [DecidableEq X]
    {P : Subgroup (Perm X)} {N : Subgroup P} (h : SocleSetup P N)
    (d : TauCeti.ValidLieTypeIndex) (hd : ∃ q, d.1 = .G2 q)
    (hp3 : ∀ q, d.1 = .G2 q → q.p ≠ 3)
    (e : N ≃* (TauCeti.CFSGIndex.lie d).Group) : False := by
  classical
  obtain ⟨q, hq⟩ := hd
  have hp3' := hp3 q hq
  obtain ⟨idx, hv⟩ := d
  obtain rfl : idx = .G2 q := hq
  obtain ⟨K, _, _, hK, hc, ⟨ADJ⟩⟩ := exists_adjoint_equiv_G2 q hv
  haveI : Fintype K := Fintype.ofFinite K
  have hch : ringChar K = q.p := ringChar.eq K q.p
  have h3 : ringChar K ≠ 3 := by omega
  have hX0 : 0 < Fintype.card X := by have := h.card_ge; omega
  haveI : Nonempty X := Fintype.card_pos_iff.mp hX0
  let φ : adjointGroup Tag.G2 K ≃* N := ADJ.trans e.symm
  let ψ : adjointGroup Tag.G2 K →* Perm X :=
    P.subtype.comp (N.subtype.comp φ.toMonoidHom)
  have hinj : Function.Injective ψ :=
    Subtype.val_injective.comp (Subtype.val_injective.comp φ.injective)
  haveI h3t : IsMultiplyPretransitive N X 3 := h.three
  haveI : MulAction.IsPretransitive N X :=
    MulAction.is_one_pretransitive_iff.mp (isMultiplyPretransitive_of_le (m := 1) (n := 3)
      (by norm_num) (by rw [Nat.card_eq_fintype_card]; have := h.card_ge; omega))
  have htr : ∀ x y : X, ∃ g : adjointGroup Tag.G2 K, ψ g x = y := by
    intro x y
    obtain ⟨n, hn⟩ := MulAction.exists_smul_eq N x y
    refine ⟨φ.symm n, ?_⟩
    have hφ : φ (φ.symm n) = n := φ.apply_symm_apply n
    show (((φ (φ.symm n) : N) : P) : Perm X) x = y
    rw [hφ]
    exact hn
  have hcard := card_ge_of_g2_equiv h3 ψ hinj htr
  have hKc : Fintype.card K = q.card := by rw [← Nat.card_eq_fintype_card]; exact hK
  rw [hKc, TauCeti.PrimePower.card_def] at hcard
  have hne : (TauCeti.LieTypeIndex.G2 q) ≠ .tits := by simp
  have hOpos : 0 < CFSG.StandardType.FrameRoute.tmLieOut (TauCeti.LieTypeIndex.G2 q) :=
    by simp only [CFSG.StandardType.FrameRoute.tmLieOut]; split <;> simp [q.exponent_pos]
  have hR := h.four_le_pPart ⟨.G2 q, hv⟩ hne hOpos e q.prime_p
  simp only [CFSG.HardMathSupport.Solomon.Coordinator.I1420.lieOrderFormula,
    CFSG.Open.orderG2, TauCeti.PrimePower.card_def,
    CFSG.StandardType.FrameRoute.tmLieOut] at hR
  rcases eq_or_ne q.p 2 with h2p | h2p
  · rw [h2p] at hR hcard
    exact ExcNumeric.g2_numeric_two q.exponent_pos h.card_ge hcard hR
  · exact ExcNumeric.g2_numeric q.prime_p h2p q.exponent_pos h.card_ge hcard hR

end CFSG.Applications.LeanEval.FiveTransitive
