module

public import LeanEval.Ore.Sporadic.MHmat.MForm
public import CFSG.Monster.Existence.ELevelCore
public import LeanEval.Ore.Sporadic.Local.XCalc

/-!
# M H-Hmat: the commutator and squaring tables from the group structure of `Qmat`
-/

public section

attribute [-instance] instCommGroupOfIsSimpleGroupOfIsNilpotent
  instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 1000000
set_option maxRecDepth 100000

namespace CFSG.LeanEval.Ore.M

open CFSG.Monster CFSG.Monster.Generated CFSG.Monster.Visible CFSG.Blueprint CFSG.Monster.Existence
  CFSG.Monster.Spin CFSG.Monster.SpinLattice CFSG.Monster.Griess CFSG.Monster.B.Short
  CFSG.LeanEval.Ore.Sporadic.Local.XCalc CFSG.LeanEval.Ore.Sporadic.Local.BA

/-- `Qmat → Q` -/
@[expose] noncomputable def rhoM : QmatG →* Q :=
  MonoidHom.comp (MulEquiv.toMonoidHom rhoQvisEquivQ') qToRho

theorem rhoM_injective : Function.Injective rhoM := by
  intro x y h
  have h1 : qToRho x = qToRho y := rhoQvisEquivQ'.injective h
  have h2 := congrArg (fun q : rhoQvis => ((q : Gvis) : SpaceB ≃ₗ[ℚ] SpaceB)) h1
  exact Subtype.ext (Subtype.ext h2)

theorem rhoM_xGmat : rhoM ⟨xGmat, xGmat_mem⟩ = zQ := by
  have : qToRho ⟨xGmat, xGmat_mem⟩ = rhoQvisEquivQ'.symm zQ := by
    apply Subtype.ext; apply Subtype.ext
    show xmat = _
    rw [rhoQvisEquivQ'_symm_zQ]
  show rhoQvisEquivQ' (qToRho _) = _
  rw [this, MulEquiv.apply_symm_apply]

theorem toAdd_psiM (e : QmatG) : Multiplicative.toAdd (psiM e) = phi0 (coordOf (rhoM e)) := by
  rw [psiM_apply]
  exact toAdd_phi_mk _

theorem zQ_central (q : Q) : zQ * q = q * zQ := by
  have : zQ ∈ Subgroup.center Q := by rw [center_Q]; exact Subgroup.mem_zpowers _
  exact (Subgroup.mem_center_iff.1 this q).symm

theorem zQ_sq : zQ * zQ = 1 := by
  have := pow_orderOf_eq_one zQ
  rwa [orderOf_zQ, pow_two] at this

/-- `zb xGmat c` as an element of `QmatG` -/
@[expose] noncomputable def zbE (c : Bool) : QmatG := if c then ⟨xGmat, xGmat_mem⟩ else 1

theorem coe_zbE (c : Bool) : ((zbE c : QmatG) : Gmat) = zb xGmat c := by
  cases c <;> rfl

theorem rhoM_zbE (c : Bool) : rhoM (zbE c) = zb zQ c := by
  cases c
  · exact map_one rhoM
  · exact rhoM_xGmat

theorem comm_QmatG (e₁ e₂ : QmatG) (c : Bool)
    (hc : QuadraticMap.polarBilin qL (phi0 (coordOf (rhoM e₁))) (phi0 (coordOf (rhoM e₂))) =
      if c then 1 else 0) :
    e₁ * e₂ = e₂ * e₁ * zbE c := by
  apply rhoM_injective
  rw [map_mul, map_mul, map_mul, rhoM_zbE]
  set r₁ := rhoM e₁
  set r₂ := rhoM e₂
  have h := inv_mul_mul_eq_zQ_pow r₁ r₂
  rw [hc] at h
  cases c
  · simp only [zb, Bool.false_eq_true, ↓reduceIte, ZMod.val_zero, pow_zero, one_mul, mul_one] at h ⊢
    have : r₂ * r₁ = r₁ * r₂ := by
      calc r₂ * r₁ = r₁ * (r₁⁻¹ * r₂ * r₁) := by group
        _ = r₁ * r₂ := by rw [h]
    exact this.symm
  · simp only [zb, ↓reduceIte, ZMod.val_one, pow_one] at h ⊢
    have h2 : r₂ * r₁ = zQ * (r₁ * r₂) := by
      calc r₂ * r₁ = r₁ * (r₁⁻¹ * r₂ * r₁) := by group
        _ = r₁ * (zQ * r₂) := by rw [h]
        _ = zQ * (r₁ * r₂) := by rw [← mul_assoc, ← zQ_central r₁, mul_assoc]
    calc r₁ * r₂ = (zQ * zQ) * (r₁ * r₂) := by rw [zQ_sq, one_mul]
      _ = zQ * (zQ * (r₁ * r₂)) := by rw [mul_assoc]
      _ = zQ * (r₂ * r₁) := by rw [h2]
      _ = r₂ * r₁ * zQ := zQ_central _

theorem sq_QmatG (e : QmatG) (c : Bool)
    (hc : qL (phi0 (coordOf (rhoM e))) = if c then 1 else 0) :
    e * e = zbE c := by
  apply rhoM_injective
  rw [map_mul, rhoM_zbE]
  set r := rhoM e
  obtain ⟨x, hx⟩ := spinEquiv.surjective r
  have h1 : coordOf r = (x.a, x.δ) := by
    rw [coordOf, ← hx]; simp
  rw [h1, qL_phi0] at hc
  rw [← hx, ← map_mul, ← pow_two, SpinCoord.sq_eq]
  have : (⟨pair x.a x.δ, 0, 0⟩ : SpinCoord) = SpinCoord.z ^ (pair x.a x.δ).val :=
    (z_pow_val _).symm
  rw [this, map_pow]
  show zQ ^ _ = _
  rw [hc]
  cases c <;> simp [zb, ZMod.val_one]

end CFSG.LeanEval.Ore.M
