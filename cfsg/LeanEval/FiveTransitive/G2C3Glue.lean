module

public import LeanEval.FiveTransitive.G2C3Lev
public import LeanEval.FiveTransitive.G2C3Num
public import LeanEval.FiveTransitive.ExcGlueG2Main

public section

namespace CFSG.Applications.LeanEval.FiveTransitive

open Equiv MulAction CFSG.Blueprint CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley

/-- **Orbit bound for `G2(3^f)`.** -/
theorem g2_orbit_ge_p3 {F : Type} [Field F] [Fintype F] [CharP F 3] {Ω : Type} [Finite Ω]
    [MulAction (adjointGroup Tag.G2 F) Ω]
    (hfaith : ∀ g : adjointGroup Tag.G2 F, (∀ y : Ω, g • y = y) → g = 1) :
    ∃ y : Ω, Fintype.card F ^ 2 * ((Fintype.card F + 1) / 2) ≤
      (MulAction.orbit (adjointGroup Tag.G2 F) y).ncard := by
  haveI : Finite (Module.End F (RootModule Tag.G2 F)) := Module.finite_of_finite F
  haveI : Finite (adjointGroup Tag.G2 F) := inferInstance
  exact HD.orbit_ge (G2C3.g2HC F) G2C3.card_Ez hfaith

theorem card_ge_of_g2_equiv_p3 {X : Type} [Fintype X] [Nonempty X]
    {K : Type} [Field K] [Fintype K] [CharP K 3]
    (ψ : adjointGroup Tag.G2 K →* Perm X) (hinj : Function.Injective ψ) :
    Fintype.card K ^ 2 * ((Fintype.card K + 1) / 2) ≤ Fintype.card X := by
  classical
  letI : MulAction (adjointGroup Tag.G2 K) X := MulAction.compHom X ψ
  obtain ⟨y, hy⟩ := g2_orbit_ge_p3 (F := K) (Ω := X) (fun g hg =>
    hinj (by rw [map_one]; ext z; exact hg z))
  refine hy.trans ?_
  calc (MulAction.orbit (adjointGroup Tag.G2 K) y).ncard ≤ (Set.univ : Set X).ncard :=
        Set.ncard_le_ncard (Set.subset_univ _) (Set.toFinite _)
    _ = Fintype.card X := by simp [Set.ncard_univ, Nat.card_eq_fintype_card]

/-- **`G2(3^f)` is not the socle.** -/
theorem SocleSetup.not_lie_G2_p3 {X : Type} [Fintype X] [DecidableEq X]
    {P : Subgroup (Perm X)} {N : Subgroup P} (h : SocleSetup P N)
    (d : TauCeti.ValidLieTypeIndex) (hd : ∃ q, d.1 = .G2 q)
    (hp3 : ∀ q, d.1 = .G2 q → q.p = 3)
    (e : N ≃* (TauCeti.CFSGIndex.lie d).Group) : False := by
  classical
  obtain ⟨q, hq⟩ := hd
  have hp3' := hp3 q hq
  obtain ⟨idx, hv⟩ := d
  obtain rfl : idx = .G2 q := hq
  obtain ⟨K, _, _, hK, hc, ⟨ADJ⟩⟩ := exists_adjoint_equiv_G2 q hv
  haveI : Fintype K := Fintype.ofFinite K
  have hch : ringChar K = q.p := ringChar.eq K q.p
  haveI : CharP K 3 := by rw [← hp3']; exact hc
  have hX0 : 0 < Fintype.card X := by have := h.card_ge; omega
  haveI : Nonempty X := Fintype.card_pos_iff.mp hX0
  let φ : adjointGroup Tag.G2 K ≃* N := ADJ.trans e.symm
  let ψ : adjointGroup Tag.G2 K →* Perm X :=
    P.subtype.comp (N.subtype.comp φ.toMonoidHom)
  have hinj : Function.Injective ψ :=
    Subtype.val_injective.comp (Subtype.val_injective.comp φ.injective)
  have hcard := card_ge_of_g2_equiv_p3 ψ hinj
  have hKc : Fintype.card K = q.card := by rw [← Nat.card_eq_fintype_card]; exact hK
  rw [hKc, TauCeti.PrimePower.card_def] at hcard
  have hne : (TauCeti.LieTypeIndex.G2 q) ≠ .tits := by simp
  have hOpos : 0 < CFSG.StandardType.FrameRoute.tmLieOut (TauCeti.LieTypeIndex.G2 q) :=
    by simp only [CFSG.StandardType.FrameRoute.tmLieOut]; split <;> simp [q.exponent_pos]
  have hR := h.four_le_pPart ⟨.G2 q, hv⟩ hne hOpos e q.prime_p
  simp only [CFSG.HardMathSupport.Solomon.Coordinator.I1420.lieOrderFormula,
    CFSG.Open.orderG2, TauCeti.PrimePower.card_def,
    CFSG.StandardType.FrameRoute.tmLieOut] at hR
  rw [hp3'] at hR hcard
  have hn : (3 ^ q.exponent) ^ 3 ≤ 2 * Fintype.card X := by
    generalize 3 ^ q.exponent = Q at hcard ⊢
    have h1 : Q ≤ 2 * ((Q + 1) / 2) := by omega
    calc Q ^ 3 = Q ^ 2 * Q := by ring
      _ ≤ Q ^ 2 * (2 * ((Q + 1) / 2)) := Nat.mul_le_mul_left _ h1
      _ = 2 * (Q ^ 2 * ((Q + 1) / 2)) := by ring
      _ ≤ 2 * Fintype.card X := Nat.mul_le_mul_left _ hcard
  exact ExcNumeric.g2_numeric3 q.exponent_pos h.card_ge hn hR

end CFSG.Applications.LeanEval.FiveTransitive
