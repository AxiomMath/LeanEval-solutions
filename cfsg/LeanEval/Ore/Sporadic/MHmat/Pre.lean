module

public import LeanEval.Ore.Sporadic.MHmat.Theta
public import LeanEval.Ore.Sporadic.Local.BA.Abs
public import CFSG.Monster.Spin.Extraspecial
public import CFSG.Monster.SpinLattice.Isometry

/-!
# HH-3 (Q side): `ψ : Qmat → L2 = Λ/2Λ` with kernel `{1, xmat}`

`Qmat = rhoQ ≅ Q` (`rhoQvisEquivQ'`), `Q/Z ≅ L2` (`SpinLattice.phi`).
-/

public section

attribute [-instance] instCommGroupOfIsSimpleGroupOfIsNilpotent
  instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 1000000
set_option maxRecDepth 100000

namespace CFSG.LeanEval.Ore.M

open CFSG.Monster CFSG.Monster.Generated CFSG.Monster.Visible CFSG.Blueprint CFSG.Monster.Existence
  CFSG.Monster.Spin CFSG.Monster.SpinLattice CFSG.Monster.Griess CFSG.LeanEval.Ore.Sporadic.Local.BA
  Subgroup

/-- `rhoQvis ≃* Q` (the corpus `rhoQvisEquivQ`, which is not exposed) -/
@[expose] noncomputable def rhoQvisEquivQ' : rhoQvis ≃* Q := (MulEquiv.inv' rhoQvis).trans rhoIso.symm

theorem rhoN_inv' (s : Q) : (rhoN s)⁻¹ = rhoN s⁻¹ := by
  have h := rhoN_zpow s (-1)
  rw [zpow_neg_one, zpow_neg_one] at h
  exact h.symm

theorem rhoQvisEquivQ'_rhoN (s : Q) : rhoQvisEquivQ' (rhoN s) = s⁻¹ := by
  show rhoIso.symm (MulOpposite.op (rhoN s)⁻¹) = s⁻¹
  rw [rhoN_inv', ← rhoIso_apply, MulEquiv.symm_apply_apply]

theorem rhoQvisEquivQ'_symm_zQ :
    ((rhoQvisEquivQ'.symm zQ : Gvis) : SpaceB ≃ₗ[ℚ] SpaceB) = xmat := by
  have h : rhoQvisEquivQ'.symm zQ = rhoN zQ := by
    apply rhoQvisEquivQ'.injective
    rw [MulEquiv.apply_symm_apply, rhoQvisEquivQ'_rhoN]
    have : zQ * zQ = 1 := by
      have := pow_orderOf_eq_one zQ
      rwa [orderOf_zQ, pow_two] at this
    exact (inv_eq_of_mul_eq_one_right this).symm
  rw [h, coe_coe_rhoN_zQ, xmat_eq_xB]

/-- `QmatG → rhoQvis` -/
@[expose] noncomputable def qToRho : QmatG →* rhoQvis where
  toFun x := ⟨⟨x.1.1, Qmat_le_Hmat (Subgroup.mem_subgroupOf.1 x.2)⟩,
    Subgroup.mem_subgroupOf.2 (Subgroup.mem_subgroupOf.1 x.2)⟩
  map_one' := rfl
  map_mul' _ _ := rfl

theorem qToRho_surjective : Function.Surjective qToRho := by
  intro y
  have hy : (y.1.1 : SpaceB ≃ₗ[ℚ] SpaceB) ∈ Qmat := Subgroup.mem_subgroupOf.1 y.2
  exact ⟨⟨⟨y.1.1, Hmat_le_Gmat y.1.2⟩, Subgroup.mem_subgroupOf.2 hy⟩, rfl⟩

/-- the quotient `Qmat → Q/Z ≅ L2` -/
@[expose] noncomputable def psiM : QmatG →* Multiplicative L2 :=
  MonoidHom.comp (MulEquiv.toMonoidHom phi)
    (MonoidHom.comp (QuotientGroup.mk' (center Q))
      (MonoidHom.comp (MulEquiv.toMonoidHom rhoQvisEquivQ') qToRho))

theorem psiM_apply (e : QmatG) :
    psiM e = phi (QuotientGroup.mk (rhoQvisEquivQ' (qToRho e))) := rfl

theorem psiM_surjective : Function.Surjective psiM := by
  intro v
  obtain ⟨q, rfl⟩ := phi.surjective v
  obtain ⟨r, rfl⟩ := QuotientGroup.mk_surjective q
  obtain ⟨y, rfl⟩ := rhoQvisEquivQ'.surjective r
  obtain ⟨e, rfl⟩ := qToRho_surjective y
  exact ⟨e, psiM_apply e⟩

theorem orderOf_gz : orderOf (rhoQvisEquivQ'.symm zQ) = 2 := by
  rw [MulEquiv.orderOf_eq]; exact orderOf_zQ

theorem psiM_eq_one (e : QmatG) : psiM e = 1 ↔ (e : Gmat) = 1 ∨ (e : Gmat) = xGmat := by
  set r := qToRho e with hr
  have h1 : psiM e = 1 ↔ rhoQvisEquivQ' r ∈ center Q := by
    show phi (QuotientGroup.mk (rhoQvisEquivQ' r)) = 1 ↔ _
    rw [map_eq_one_iff _ (MulEquiv.injective _), QuotientGroup.eq_one_iff]
  rw [h1, center_Q]
  have h3 : rhoQvisEquivQ' r ∈ Subgroup.zpowers zQ ↔
      r ∈ Subgroup.zpowers (rhoQvisEquivQ'.symm zQ) := by
    have h := mem_zpowers_map_iff (e := rhoQvisEquivQ') (g := rhoQvisEquivQ'.symm zQ) (x := r)
    rwa [MulEquiv.apply_symm_apply] at h
  rw [h3, mem_zpowers_iff_of_orderOf_eq_two orderOf_gz]
  have h4 : r = 1 ↔ (e : Gmat) = 1 := by
    constructor
    · intro h
      have := congrArg (fun q : rhoQvis => ((q : Gvis) : SpaceB ≃ₗ[ℚ] SpaceB)) h
      exact Subtype.ext this
    · intro h
      rw [hr]
      apply Subtype.ext
      apply Subtype.ext
      change ((e : Gmat) : SpaceB ≃ₗ[ℚ] SpaceB) = ((1 : Gmat) : SpaceB ≃ₗ[ℚ] SpaceB)
      exact congrArg Subtype.val h
  have h5 : r = rhoQvisEquivQ'.symm zQ ↔ (e : Gmat) = xGmat := by
    constructor
    · intro h
      have := congrArg (fun q : rhoQvis => ((q : Gvis) : SpaceB ≃ₗ[ℚ] SpaceB)) h
      simp only [rhoQvisEquivQ'_symm_zQ] at this
      exact Subtype.ext this
    · intro h
      have h' : ((e : Gmat) : SpaceB ≃ₗ[ℚ] SpaceB) = xmat := congrArg Subtype.val h
      apply Subtype.ext
      apply Subtype.ext
      rw [rhoQvisEquivQ'_symm_zQ]
      exact h'
  rw [h4, h5]

end CFSG.LeanEval.Ore.M
