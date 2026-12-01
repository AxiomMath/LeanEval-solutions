module

public import LeanEval.Ore.Sporadic.Local.BA.Export1
public import LeanEval.Ore.Sporadic.Local.BA.Abs

/-!
# B-A1: the `XData` instance for the native Baby Monster

`E = 2^{1+22}` with `z = η⁻¹(xbar)`, basis `s j = η⁻¹(eE j)` (the corpus basis `eE`), and
`gH = ![cB, dB]` generating `KB = 2^{1+22}.Co2`.
-/

public section

attribute [-instance] instCommGroupOfIsSimpleGroupOfIsNilpotent
  instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

set_option maxRecDepth 100000
set_option maxHeartbeats 400000

namespace CFSG.LeanEval.Ore.Sporadic.Local.BA

open CFSG.Monster.B CFSG.Monster.B.CTIB MulOpposite CFSG.Blueprint CFSG.Monster.B.Short CFSG.Monster
  CFSG.Monster.Code CFSG.Monster.Griess CFSG.Monster.Spin CFSG.Monster.SpinLattice

/-- the symplectic `F₂`-space `E/Z` -/
abbrev Wr : Type := Wv (phi0 (coordOf rStar))

theorem unop_eta_mem_Ebar (x : NativeSporadic.B) (hx : x ∈ E) : (ηB x).unop ∈ Ebar :=
  Subgroup.mem_op.1 ((mem_E_iff x).1 hx)

/-- `E → Ebar` (an anti-homomorphism) -/
@[expose] noncomputable def unopE (x : E) : Ebar := ⟨(ηB x).unop, unop_eta_mem_Ebar x x.2⟩

/-- `ψ` on `E` -/
@[expose] noncomputable def ψE : E →* Multiplicative Wr where
  toFun x := psiBar (unopE x)
  map_one' := by
    have : unopE 1 = 1 := Subtype.ext (by simp [unopE])
    rw [this, map_one]
  map_mul' x y := by
    have : unopE (x * y) = unopE y * unopE x := Subtype.ext (by simp [unopE])
    rw [this, map_mul, mul_comm]

@[expose] noncomputable def zB : NativeSporadic.B := Classical.choose (ηB_surjective (op xbar))

theorem eta_zB : ηB zB = op xbar := Classical.choose_spec (ηB_surjective (op xbar))

@[expose] noncomputable def sB (j : Fin 22) : NativeSporadic.B :=
  Classical.choose (ηB_surjective (op (eE j : Cbar)))

theorem eta_sB (j : Fin 22) : ηB (sB j) = op (eE j : Cbar) :=
  Classical.choose_spec (ηB_surjective (op (eE j : Cbar)))

theorem comm_xbar {y : Sbp} (hy : y.unop ∈ Jbar) : op xbar * y = y * op xbar := by
  apply unop_injective
  rw [unop_mul, unop_mul, unop_op]
  exact ((Subgroup.mem_centralizer_iff.1 (Jbar_le_centralizer_xbar hy)) xbar rfl).symm

theorem zB_mem : zB ∈ E := by
  rw [mem_E_iff, eta_zB, Subgroup.mem_op, unop_op]; exact xbar_mem_Ebar

theorem zB_mul_self : zB * zB = 1 := by
  apply ηB_injective
  rw [map_mul, eta_zB, ← op_mul, xbar_mul_self, op_one, map_one]

theorem zB_ne_one : zB ≠ 1 := by
  intro h
  have := eta_zB
  rw [h, map_one] at this
  exact xbar_ne_one (op_injective this.symm)

theorem sB_mem (j : Fin 22) : sB j ∈ E := by
  rw [mem_E_iff, eta_sB, Subgroup.mem_op, unop_op]; exact (eE j).2

theorem zB_comm {e : NativeSporadic.B} (he : e ∈ E) : zB * e = e * zB := by
  apply ηB_injective
  rw [map_mul, map_mul, eta_zB]
  exact comm_xbar (Ebar_le_Jbar (unop_eta_mem_Ebar e he))

theorem psiE_sB (j : Fin 22) : ψE ⟨sB j, sB_mem j⟩ = psiBar (eE j) := by
  show psiBar (unopE _) = _
  congr 1
  exact Subtype.ext (by simp [unopE, eta_sB])

theorem ker_psiE (e : E) : ψE e = 1 ↔ (e : NativeSporadic.B) = 1 ∨ (e : NativeSporadic.B) = zB := by
  show psiBar (unopE e) = 1 ↔ _
  rw [psiBar_eq_one_iff]
  constructor
  · rintro (h | h)
    · left
      apply ηB_injective
      have := congrArg (fun t : Ebar => op (t : Cbar)) h
      simpa [unopE] using this
    · right
      apply ηB_injective
      have := congrArg (fun t : Ebar => op (t : Cbar)) h
      rw [eta_zB]
      simpa [unopE] using this
  · rintro (h | h)
    · left
      apply Subtype.ext
      have : ηB e = 1 := by rw [h, map_one]
      simp [unopE, this]
    · right
      apply Subtype.ext
      have : ηB e = op xbar := by rw [h, eta_zB]
      simp [unopE, this]

/-- the inverses of the generators `cB, dB` of `KB` -/
@[expose] noncomputable def gHB : Fin 2 → NativeSporadic.B := ![cB⁻¹, dB⁻¹]

theorem gHB_mem (k : Fin 2) : gHB k ∈ KB := by
  fin_cases k
  · exact KB.inv_mem (Subgroup.subset_closure (by simp))
  · exact KB.inv_mem (Subgroup.subset_closure (by simp))

/-- the abstract datum for the native Baby Monster -/
@[expose] noncomputable def preB : Pre NativeSporadic.B Wr 22 2 where
  E := E
  ψ := ψE
  b := psiBasis (fun i => (eE i : Cbar)) (fun i => (eE i).2)
    (linearIndependent_eE CTIB.betaS_explicit)
  z := zB
  hz := zB_mem
  hz2 := zB_mul_self
  hz1 := zB_ne_one
  hzc := fun _ he => zB_comm he
  hker := ker_psiE
  s := fun j => ⟨sB j, sB_mem j⟩
  hs := fun j => by
    rw [psiE_sB, psiBasis_apply]; rfl
  gH := gHB
  hn := fun k _ he => conj_mem_E (gHB_mem k) he
  hni := fun k e he => by
    have := conj_mem_E (Subgroup.inv_mem _ (gHB_mem k)) he
    simpa using this
  hgz := fun k => by
    have h := (mem_H_iff _).1 (gHB_mem k)
    apply ηB_injective
    rw [map_mul, map_mul, eta_zB]
    exact (comm_xbar h).symm

/-- the `XData` for the native `B` -/
@[expose] noncomputable def xdataB : CFSG.LeanEval.Ore.Sporadic.Local.XCalc.XData NativeSporadic.B 22 2 :=
  preB.toXData

end CFSG.LeanEval.Ore.Sporadic.Local.BA
