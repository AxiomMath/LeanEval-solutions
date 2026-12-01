module

public import LeanEval.Ore.Sporadic.M3B.PCo1

/-!
# M3B P13: `|C_{Co1}(c)|` for `c` of order 3 with a fixed space of dimension 0 resp. 6
-/

public section

attribute [-instance] instCommGroupOfIsSimpleGroupOfIsNilpotent
  instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

-- kernel-checked certificate check by `decide`/`simp` over large literal matrix data; default budget too small.
set_option maxHeartbeats 1000000
set_option maxRecDepth 100000

namespace CFSG.LeanEval.Ore.M3B

open Matrix Module CFSG.Sporadic.Co1Block CFSG.Monster.SpinLattice CFSG.Blueprint CFSG.LeanEval.Ore.M CFSG.LeanEval.Ore.Co1S
  CFSG.Sporadic.Co1Schreier

local notation "Mt" => Matrix (Fin 24) (Fin 24) (ZMod 2)

theorem finrank_ker_toLin'_eq (A : Mt) :
    finrank (ZMod 2) (LinearMap.ker (Matrix.toLin' A)) = 24 - A.rank := by
  have h2 := LinearMap.finrank_range_add_finrank_ker (Matrix.toLin' A)
  have h3 : finrank (ZMod 2) (LinearMap.range (Matrix.toLin' A)) = A.rank := rfl
  rw [h3] at h2
  simp only [finrank_fin_fun, Fintype.card_fin] at h2
  omega

theorem fixdim_conj (G : GL (Fin 24) (ZMod 2)) (A : Mt) :
    finrank (ZMod 2) (LinearMap.ker (Matrix.toLin' ((G : Mt) * A * ((G⁻¹ : GL (Fin 24) (ZMod 2)) : Mt)))) =
      finrank (ZMod 2) (LinearMap.ker (Matrix.toLin' A)) := by
  rw [finrank_ker_toLin'_eq, finrank_ker_toLin'_eq]
  have hG : IsUnit (G : Mt).det := Matrix.isUnits_det_units G
  have hG' : IsUnit ((G⁻¹ : GL (Fin 24) (ZMod 2)) : Mt).det := Matrix.isUnits_det_units G⁻¹
  have e1 := Matrix.rank_mul_eq_left_of_isUnit_det ((G⁻¹ : GL (Fin 24) (ZMod 2)) : Mt) ((G : Mt) * A) hG'
  have e2 := Matrix.rank_mul_eq_right_of_isUnit_det (G : Mt) A hG
  rw [e1, e2]

theorem Xm_conj (g r : NativeSporadic.Co1) :
    Xm (g * r * g⁻¹) = (epsC g : Mt) * Xm r * ((epsC g)⁻¹ : GL (Fin 24) (ZMod 2)) := by
  unfold Xm
  rw [map_mul, map_mul, map_inv, Units.val_mul, Units.val_mul]

theorem fixdim_cong (g r : NativeSporadic.Co1) :
    finrank (ZMod 2) (LinearMap.ker (Matrix.toLin' (Xm (g * r * g⁻¹) - 1))) =
      finrank (ZMod 2) (LinearMap.ker (Matrix.toLin' (Xm r - 1))) := by
  have hGG : (epsC g : Mt) * ((epsC g)⁻¹ : GL (Fin 24) (ZMod 2)) = (1 : Mt) := by
    rw [← Units.val_mul, mul_inv_cancel]; rfl
  have h : Xm (g * r * g⁻¹) - 1 =
      (epsC g : Mt) * (Xm r - 1) * ((epsC g)⁻¹ : GL (Fin 24) (ZMod 2)) := by
    have e : (epsC g : Mt) * (Xm r - 1) * ((epsC g)⁻¹ : GL (Fin 24) (ZMod 2)) =
        (epsC g : Mt) * Xm r * ((epsC g)⁻¹ : GL (Fin 24) (ZMod 2)) -
          (epsC g : Mt) * ((epsC g)⁻¹ : GL (Fin 24) (ZMod 2)) := by
      rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one]
    rw [e, hGG, Xm_conj]
  rw [h]
  exact fixdim_conj (epsC g) _

theorem order3_idx : ∀ i : Fin 101, co1RepOrder i = 3 → i.1 = 5 ∨ i.1 = 45 ∨ i.1 = 51 ∨ i.1 = 72 := by
  decide +kernel

theorem cent_rep_le (i : Fin 101) :
    Nat.card ↥(Subgroup.centralizer ({co1Rep i} : Set NativeSporadic.Co1)) ≤ (ds.getD i.1 dflt).c := by
  have hlen : i.1 < ds.length := by rw [ds_length]; exact i.2
  have hd : ClassCert (ds.getD i.1 dflt) := by rw [getD_ds]; exact hcert i.1 hlen
  have h : Nat.card ↥(Subgroup.centralizer ({(co1RepEx i).g} : Set ↥GA)) ≤ (ds.getD i.1 dflt).c := hd.2.1
  have hrep : co1MatEquiv (co1Rep i) = (co1RepEx i).g := MulEquiv.apply_symm_apply _ _
  refine le_trans (Nat.card_le_card_of_injective
    (fun y : Subgroup.centralizer ({co1Rep i} : Set NativeSporadic.Co1) =>
      (⟨co1MatEquiv y.1, ?_⟩ : Subgroup.centralizer ({(co1RepEx i).g} : Set ↥GA))) ?_) h
  · rw [Subgroup.mem_centralizer_iff]
    intro z hz
    rw [Set.mem_singleton_iff] at hz
    have hc := Subgroup.mem_centralizer_iff.1 y.2 (co1Rep i) rfl
    have e1 := map_mul co1MatEquiv (co1Rep i) y.1
    have e2 := map_mul co1MatEquiv y.1 (co1Rep i)
    rw [hz, ← hrep]
    exact e1.symm.trans ((congrArg co1MatEquiv hc).trans e2)
  · intro a b hab
    apply Subtype.ext
    exact co1MatEquiv.injective (congrArg Subtype.val hab)

end CFSG.LeanEval.Ore.M3B
