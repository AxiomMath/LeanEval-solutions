module

public import LeanEval.Ore.Sporadic.ONS.Word

/-!
# O'Nan: transfer of the forced-base results to the assembly worker's representatives
-/

set_option maxRecDepth 100000

public noncomputable section

namespace CFSG.LeanEval.Ore.ONS

open Equiv CFSG.LeanEval.Ore.CertKitBig CFSG.Sporadic.ON CFSG.Sporadic.ON.Native
  CFSG.Sporadic.Th CFSG.Perm

/-- `repJ cs = (repJ hc)⁻¹ * repW U V * repJ hc`, checked on the three base points -/
theorem repJ_conj {cs hc : List PA} (U V : List ℕ) (hcs : validB cs = true) (hhc : validB hc = true)
    (hchk : ∀ j < 3, onPath.ev cs j =
      onPath.ev (invPath hc) (pi (repApp U V (piInv (onPath.ev hc j))))) :
    repJ cs = (repJ hc)⁻¹ * repW U V * repJ hc := by
  have hcs' := valid_of_validB hcs
  have hhc' := valid_of_validB hhc
  apply ρ_injective
  rw [map_mul, map_mul, map_inv, ρ_repJ, ρ_repJ]
  have hG1 := valid_perm_mem hcs'
  have hG2 : (onPath.perm hc)⁻¹ * ρ (repW U V) * onPath.perm hc ∈ Gp :=
    Gp.mul_mem (Gp.mul_mem (Gp.inv_mem (valid_perm_mem hhc')) (ρ_mem_Gp _)) (valid_perm_mem hhc')
  have : (onPath.perm cs)⁻¹ * ((onPath.perm hc)⁻¹ * ρ (repW U V) * onPath.perm hc) = 1 := by
    apply on_base _ (Gp.mul_mem (Gp.inv_mem hG1) hG2)
    intro j hj
    have hjn : j < nPts := by unfold nPts; omega
    have e1 : app (onPath.perm hc) j = onPath.ev hc j := (onPath.ev_eq hc hhc' j hjn).symm
    have hlt1 : onPath.ev hc j < nPts := by rw [onPath.ev_eq hc hhc' j hjn]; exact app_lt _ hjn
    have e2 : app (ρ (repW U V)) (onPath.ev hc j) =
        pi (repApp U V (piInv (onPath.ev hc j))) := by
      rw [app_ρ _ hlt1, idx_repW U V (piInv_lt hlt1)]
    have hlt2 : pi (repApp U V (piInv (onPath.ev hc j))) < nPts :=
      pi_lt (wA_lt U (wA_lt V (wAi_lt U (wAi_lt V (piInv_lt hlt1)))))
    have e3 : app (onPath.perm hc)⁻¹ (pi (repApp U V (piInv (onPath.ev hc j)))) =
        onPath.ev (invPath hc) (pi (repApp U V (piInv (onPath.ev hc j)))) := by
      rw [onPath.ev_eq (invPath hc) (onPath.valid_inv hhc') _ hlt2, onPath.perm_inv]
    rw [app_mul, app_mul, app_mul, e1, e2, e3, ← hchk j hj, onPath.ev_eq cs hcs' j hjn,
      app_inv_app]
  exact inv_mul_eq_one.1 this

theorem card_cent_le_of_conj {M : Type*} [Group M] [Finite M] (g c : M) {N : ℕ}
    (h : Nat.card (Subgroup.centralizer ({c⁻¹ * g * c} : Set M)) ≤ N) :
    Nat.card (Subgroup.centralizer ({g} : Set M)) ≤ N := by
  refine le_trans ?_ h
  let f : Subgroup.centralizer ({g} : Set M) → Subgroup.centralizer ({c⁻¹ * g * c} : Set M) :=
    fun x => ⟨c⁻¹ * x.1 * c, by
      rw [Subgroup.mem_centralizer_iff]
      intro z hz
      rw [Set.mem_singleton_iff] at hz
      subst hz
      have hx := Subgroup.mem_centralizer_iff.1 x.2 g (Set.mem_singleton _)
      calc c⁻¹ * g * c * (c⁻¹ * x.1 * c) = c⁻¹ * (g * x.1) * c := by group
        _ = c⁻¹ * (x.1 * g) * c := by rw [hx]
        _ = c⁻¹ * x.1 * c * (c⁻¹ * g * c) := by group⟩
  have hinj : Function.Injective f := by
    intro a b hab
    have h1 : c⁻¹ * a.1 * c = c⁻¹ * b.1 * c := congrArg (fun z => z.1) hab
    exact Subtype.ext (by simpa using h1)
  exact Nat.card_le_card_of_injective f hinj

theorem not_isConj_of_conj {M : Type*} [Group M] {g k : M} (c : M) (h : ¬ IsConj (c⁻¹ * g * c) k) :
    ¬ IsConj g k := by
  intro hc
  apply h
  have h1 : IsConj (c⁻¹ * g * c) g := by
    rw [isConj_iff]
    exact ⟨c, by group⟩
  exact h1.trans hc

theorem finite_J : Finite J := Nat.finite_of_card_ne_zero (by rw [card_J]; norm_num)

end CFSG.LeanEval.Ore.ONS
