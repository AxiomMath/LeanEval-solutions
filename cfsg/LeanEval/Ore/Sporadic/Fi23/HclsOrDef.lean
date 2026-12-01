module

public import LeanEval.Ore.Sporadic.Fi23.ClassData

/-!
# Fi23: the disjunctive class certificate `HclsOr`

`HclsOr A k`: either the level-wise candidate pruning `HclsAt` holds at all levels `i < 6`, or the centraliser bound
`|C(τ_k)| ≤ Nprod (A k) 0 6` is known directly (orbit-reduced certificates `KH/O*`, `KX/*`, `Cls2A`).
Also the weakened form `ore_of_big_classes_nc'` of the generic end of the pipeline.
-/

set_option maxRecDepth 100000

public noncomputable section

namespace CFSG.LeanEval.Ore.CertKitBig

open Equiv

variable {n m : ℕ} {X : Type}

/-- **Generic end of the pipeline**, with `hcls` weakened to "pruning data or a direct centraliser bound". -/
theorem ore_of_big_classes_nc' {Gp : Subgroup (P n)} {K order : ℕ} (hcard : Nat.card Gp = order)
    (τ : Fin K → P n) (hτG : ∀ k, τ k ∈ Gp) (hτne : ∀ k, τ k ≠ 1)
    (hτcomm : ∀ k, ∃ x ∈ Gp, ∃ y ∈ Gp, τ k = x * y * x⁻¹ * y⁻¹)
    (cfg : Fin K → Fin K → Cfg n m X) (S : ∀ j k, Setup Gp (τ j) (τ k) (cfg j k))
    (A : Fin K → ℕ → List ℕ)
    (hcls : ∀ k, (∀ i < m, ∀ t ∈ (cfg k k).Ts i (cfg k k).E.idC, (cfg k k).E.dg t i ∈ A k i ∨
      (cfg k k).condK i (cfg k k).E.idC t = false ∨
      (cfg k k).sub (m - 1 - i) (i + 1) t = 0) ∨
      Nat.card (Subgroup.centralizer ({(⟨τ k, hτG k⟩ : Gp)} : Set Gp)) ≤ Nprod (A k) 0 m)
    (hnc : ∀ j k : Fin K, j < k → ¬ ∃ y ∈ Gp, y * τ j = τ k * y)
    (hsum : order ≤ 1 + ∑ k : Fin K, order / Nprod (A k) 0 m) :
    commutatorSet Gp = Set.univ := by
  classical
  haveI : Fintype Gp := Fintype.ofFinite _
  let g : Fin K → Gp := fun k => ⟨τ k, hτG k⟩
  have hsumF : Fintype.card Gp ≤ 1 + ∑ k : Fin K, Fintype.card Gp / Nprod (A k) 0 m := by
    rw [← Nat.card_eq_fintype_card, hcard]; exact hsum
  have hnc' : ∀ j k, j ≠ k → ¬ IsConj (g j) (g k) := by
    intro j k hjk
    rcases lt_or_gt_of_ne hjk with h | h
    · exact not_conj_of_no_transporter (hτG j) (hτG k) (hnc j k h)
    · intro hc
      exact not_conj_of_no_transporter (hτG k) (hτG j) (hnc k j h) hc.symm
  have hcov := class_cover g (fun k => Nprod (A k) 0 m)
    (fun k h => hτne k (congrArg Subtype.val h))
    (fun k => (hcls k).elim (cent_card_le (hτG k) (S k k) (A k)) id) hnc' hsumF
  refine ore_of_class_cover g hcov fun k => ?_
  obtain ⟨x, hx, y, hy, h⟩ := hτcomm k
  refine ⟨⟨x, hx⟩, ⟨y, hy⟩, Subtype.ext ?_⟩
  simp only [commutatorElement_def, Subgroup.coe_mul, Subgroup.coe_inv, g]
  exact h.symm

end CFSG.LeanEval.Ore.CertKitBig

namespace CFSG.LeanEval.Ore.Fi23S.Asm

open Wit CFSG.Sporadic.Fi23 CFSG.LeanEval.Ore.CertKitBig

/-- class certificate of `k`: the pruning at all levels, or the centraliser bound directly -/
@[expose] def HclsOr (A : Fin 97 → ℕ → List ℕ) (k : Fin 97) : Prop :=
  (∀ i < 6, HclsAt A k i) ∨
    Nat.card (Subgroup.centralizer ({(⟨Fi23Tab.fast.path.perm (cs k), Fi23Tab.fast.path.perm_mem _ (hvc k)⟩ : Gp)} : Set Gp))
      ≤ Nprod (A k) 0 6

end CFSG.LeanEval.Ore.Fi23S.Asm
