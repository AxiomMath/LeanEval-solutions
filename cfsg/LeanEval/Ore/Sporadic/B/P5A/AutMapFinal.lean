module

public import LeanEval.Ore.Sporadic.B.P5A.AutMapHS
public import LeanEval.Ore.Sporadic.B.P5A.AutMapOuter
public import LeanEval.Ore.Sporadic.B.P5A.HSOrder
public import LeanEval.Ore.Sporadic.B.P5A.AutMapNormal
public import LeanEval.Ore.Sporadic.MLoc.BurnsideComm

/-!
# `C_Q(t) →* hs100R` from an element of order 14 (piece A′, final form)

The outerness hypothesis of `exists_C_to_hs100R` is replaced by: `q ∈ C_Q(t)` of order 14 whose
7th power does not centralise `E`; `E` is normalised by `C_Q(t)`.
-/

@[expose] public section

namespace CFSG.LeanEval.Ore

open Subgroup CFSG.RankThree.Native

theorem no_order_14_of_equiv_subgroup {Q : Type*} [Group Q] {H : Type*} [Group H] (E : Subgroup Q)
    (eE : E ≃* H) (h : ∀ y : H, orderOf y ≠ 14) : ∀ e ∈ E, orderOf e ≠ 14 := by
  intro e he
  have := h (eE ⟨e, he⟩)
  rwa [MulEquiv.orderOf_eq eE ⟨e, he⟩, Subgroup.orderOf_mk] at this

variable {Q : Type*} [Group Q] [Finite Q]

theorem exists_C_to_hs100R_of_order14 (t q : Q) (E : Subgroup Q)
    (eE : E ≃* CFSG.Blueprint.NativeSporadic.HS)
    (ht : orderOf t = 5) (hEt : E ≤ centralizer ({t} : Set Q))
    (hEn : ∀ c ∈ centralizer ({t} : Set Q), ∀ x ∈ E, c * x * c⁻¹ ∈ E)
    (hC : Nat.card (centralizer ({t} : Set Q)) = 10 * 44352000)
    (hq : orderOf q = 14) (hqC : q ∈ centralizer ({t} : Set Q))
    (hu : ∃ x ∈ E, q ^ 7 * x ≠ x * q ^ 7) :
    ∃ Φ' : centralizer ({t} : Set Q) →* hs100R, Function.Surjective Φ' ∧
      (∀ c, Φ' c = 1 ↔ (c : Q) ∈ zpowers t) ∧
      ∀ (c : centralizer ({t} : Set Q)) (x y : E), (y : Q) = c * x * (c : Q)⁻¹ →
        (((eE.trans hs100Equiv) y : hs100P) : Equiv.Perm (Fin 100)) =
          (Φ' c : Equiv.Perm (Fin 100)) * (((eE.trans hs100Equiv) x : hs100P) :
            Equiv.Perm (Fin 100)) * (Φ' c : Equiv.Perm (Fin 100))⁻¹ := by
  have hEcard : Nat.card E = 44352000 := by
    rw [Nat.card_congr eE.toEquiv]; exact CFSG.Sporadic.HS.card_HS
  have hqN : q ∈ normalizer (E : Set Q) :=
    mem_normalizer_of_closed (fun x hx => hEn q hqC x hx)
      (fun x hx => by simpa using hEn q⁻¹ ((centralizer ({t} : Set Q)).inv_mem hqC) x hx)
  have hno14 : ∀ e ∈ E, orderOf e ≠ 14 :=
    @no_order_14_of_equiv_subgroup Q _ CFSG.Blueprint.NativeSporadic.HS _ E eE HS_orderOf_ne_14
  have hout := not_inner_of_order_fourteen t q E hEt hEn (centre_trivial_of_HS eE)
    (by rw [hEcard]; norm_num) (by rw [hEcard]; norm_num) (by rw [hC, hEcard]) hq hqC hu hno14
  exact exists_C_to_hs100R t q E eE ht hEt hC hqC hqN hout

/-- `E ≃* HS` is perfect. -/
theorem commutator_eq_top_of_HS {E : Subgroup Q} (eE : E ≃* CFSG.Blueprint.NativeSporadic.HS) :
    _root_.commutator E = ⊤ := by
  have hsimple : IsSimpleGroup CFSG.Blueprint.NativeSporadic.HS := CFSG.Sporadic.HS.isSimpleGroup_HS
  haveI : IsSimpleGroup E := @MulEquiv.isSimpleGroup _ _ CFSG.Blueprint.NativeSporadic.HS _ hsimple eE
  have hcard : Nat.card E = 44352000 := by
    rw [Nat.card_congr eE.toEquiv]; exact CFSG.Sporadic.HS.card_HS
  have hZ := centre_trivial_of_HS eE
  refine M.commutator_eq_top_of_simple ?_
  by_contra hna
  push Not at hna
  have h1 : ∀ x : E, x = 1 := fun x =>
    Subtype.ext (hZ x x.2 fun y hy => congrArg Subtype.val (hna ⟨y, hy⟩ x)) |>.trans rfl
  have : Nat.card E = 1 := Nat.card_eq_one_iff_unique.mpr ⟨⟨fun a b => (h1 a).trans (h1 b).symm⟩, ⟨1⟩⟩
  omega

theorem exists_C_to_hs100R_of_order14' (t q : Q) (E : Subgroup Q)
    (eE : E ≃* CFSG.Blueprint.NativeSporadic.HS)
    (ht : orderOf t = 5) (hEt : E ≤ centralizer ({t} : Set Q))
    (hC : Nat.card (centralizer ({t} : Set Q)) = 10 * 44352000)
    (hq : orderOf q = 14) (hqC : q ∈ centralizer ({t} : Set Q))
    (hu : ∃ x ∈ E, q ^ 7 * x ≠ x * q ^ 7) :
    ∃ Φ' : centralizer ({t} : Set Q) →* hs100R, Function.Surjective Φ' ∧
      (∀ c, Φ' c = 1 ↔ (c : Q) ∈ zpowers t) ∧
      ∀ (c : centralizer ({t} : Set Q)) (x y : E), (y : Q) = c * x * (c : Q)⁻¹ →
        (((eE.trans hs100Equiv) y : hs100P) : Equiv.Perm (Fin 100)) =
          (Φ' c : Equiv.Perm (Fin 100)) * (((eE.trans hs100Equiv) x : hs100P) :
            Equiv.Perm (Fin 100)) * (Φ' c : Equiv.Perm (Fin 100))⁻¹ := by
  have hEcard : Nat.card E = 44352000 := by
    rw [Nat.card_congr eE.toEquiv]; exact CFSG.Sporadic.HS.card_HS
  exact exists_C_to_hs100R_of_order14 t q E eE ht hEt
    (normalized_of_index_two t E ht hEt (centre_trivial_of_HS eE) (commutator_eq_top_of_HS eE)
      (by rw [hC, hEcard]))
    hC hq hqC hu

end CFSG.LeanEval.Ore
