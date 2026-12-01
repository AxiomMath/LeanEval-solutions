module

public import LeanEval.Ore.Sporadic.J4C.Bridge2

public section

set_option maxRecDepth 400000

namespace CFSG.LeanEval.Ore.J4C

open CFSG.Sporadic.J4 CFSG.Sporadic.J4.Native
open Pointwise Equiv

@[expose] noncomputable def e0 : Fin 1980 ≃ ↥Spt :=
  Equiv.ofBijective (fun i => ⟨ptV i, mem_Spt.2 ⟨i, i.2, rfl⟩⟩)
    ⟨fun a b h => Fin.ext (ptV_inj a.2 b.2 (congrArg Subtype.val h)), fun ⟨r, hr⟩ => by
      obtain ⟨i, hi, rfl⟩ := mem_Spt.1 hr
      exact ⟨⟨i, hi⟩, rfl⟩⟩

theorem e0_val (i : Fin 1980) : ((e0 i : ↥Spt) : Row) = ptV i := rfl

theorem stab_mem_iff (g : MulAction.stabilizer J Spt) (x : Row) : x ∈ Spt ↔ (g : J) • x ∈ Spt := by
  have hg : (g : J) • Spt = Spt := MulAction.mem_stabilizer_iff.1 g.2
  constructor
  · intro hx
    have := Set.smul_mem_smul_set (a := (g : J)) hx
    rwa [hg] at this
  · intro hx
    have : (g : J) • x ∈ (g : J) • Spt := by rw [hg]; exact hx
    exact (Set.smul_mem_smul_set_iff).1 this

theorem stab_inv_mem (g : MulAction.stabilizer J Spt) {x : Row} (hx : x ∈ Spt) :
    g.1⁻¹ • x ∈ Spt := by
  refine (stab_mem_iff g _).2 ?_
  rw [smul_inv_smul]
  exact hx

@[expose] noncomputable def subPerm (g : MulAction.stabilizer J Spt) : Perm ↥Spt where
  toFun x := ⟨g.1 • x.1, (stab_mem_iff g _).1 x.2⟩
  invFun x := ⟨g.1⁻¹ • x.1, stab_inv_mem g x.2⟩
  left_inv x := Subtype.ext (inv_smul_smul g.1 x.1)
  right_inv x := Subtype.ext (smul_inv_smul g.1 x.1)

theorem subPerm_val (g : MulAction.stabilizer J Spt) (x : ↥Spt) :
    ((subPerm g x : ↥Spt) : Row) = g.1 • (x : Row) := rfl

theorem subPerm_one : subPerm 1 = 1 := Equiv.ext fun x => Subtype.ext (one_smul J x.1)

theorem subPerm_mul (g h : MulAction.stabilizer J Spt) : subPerm (g * h) = subPerm g * subPerm h :=
  Equiv.ext fun x => Subtype.ext (mul_smul g.1 h.1 x.1)

@[expose] noncomputable def rhoS : MulAction.stabilizer J Spt →* Perm (Fin 1980) where
  toFun g := Equiv.permCongr e0.symm (subPerm g)
  map_one' := by
    rw [subPerm_one]
    ext i
    simp [Equiv.permCongr_apply]
  map_mul' g h := by
    rw [subPerm_mul]
    ext i
    simp [Equiv.permCongr_apply]

theorem ptV_rhoS (g : MulAction.stabilizer J Spt) (i : Fin 1980) :
    ptV (rhoS g i) = g.1 • ptV i := by
  have : rhoS g i = e0.symm (subPerm g (e0 i)) := by
    simp [rhoS, Equiv.permCongr_apply]
  rw [this]
  have h2 := congrArg Subtype.val (e0.apply_symm_apply (subPerm g (e0 i)))
  exact h2.trans (subPerm_val g (e0 i))

/-- `ρ : Γ →* Perm (Fin 1980)`, the action on the points -/
@[expose] noncomputable def rho : Gam →* Perm (Fin 1980) := rhoS.comp (Subgroup.inclusion Gam_le)

theorem ptV_rho (g : Gam) (i : Fin 1980) : ptV (rho g i) = g.1 • ptV i :=
  ptV_rhoS (Subgroup.inclusion Gam_le g) i

end CFSG.LeanEval.Ore.J4C
