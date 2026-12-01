module

public import CFSG.Monster.B.Final.PinnedBOrder
public import CFSG.Monster.B.Final.Max2Nodes
public import CFSG.Monster.B.CTIB.Defs
public import CFSG.Monster.B.Cbar.LocalStructure

/-!
# B-A0: the local subgroup `KB = 2^{1+22}.Co2` and its normal subgroup `E` in the native `B`

All of this is a transport, along the corpus isomorphism `NativeSporadic.B ≃* Cbarᵐᵒᵖ` and the
conjugation by `uS`, of the abstract structure of `Jbar = C_{Cbar}(xbar)` and `Ebar`.
-/

public section

attribute [-instance] instCommGroupOfIsSimpleGroupOfIsNilpotent
  instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

set_option maxRecDepth 100000
set_option maxHeartbeats 400000

namespace CFSG.LeanEval.Ore.Sporadic.Local.BA

open CFSG.Monster.B CFSG.Monster.B.CTIB MulOpposite CFSG.Blueprint

local notation "MatB" => Matrix (Fin 4370) (Fin 4370) (ZMod 2)


theorem exists_iso : ∃ e : NativeSporadic.B ≃* Sbp,
    (∀ X, ((betaRow Dyadic.betaS (e X) : MatBˣ) : MatB) = Tmat * bMat X * Tmat⁻¹) ∧
      e bA₁ = aB ∧ e bA₂ = bB :=
  pinned_B_explicit_native_isomorphism_simplicity_and_order.2.1

/-- the corpus isomorphism `B ≃* Cbarᵐᵒᵖ` -/
@[expose] noncomputable def isoB : NativeSporadic.B ≃* Sbp := Classical.choose exists_iso

theorem isoB_beta (X : NativeSporadic.B) :
    ((betaRow Dyadic.betaS (isoB X) : MatBˣ) : MatB) = Tmat * bMat X * Tmat⁻¹ :=
  (Classical.choose_spec exists_iso).1 X

@[expose] noncomputable def ιB : NativeSporadic.B →* Sbp := MulEquiv.toMonoidHom isoB

theorem ιB_beta (X : NativeSporadic.B) :
    ((betaRow Dyadic.betaS (ιB X) : MatBˣ) : MatB) = Tmat * bMat X * Tmat⁻¹ := isoB_beta X

/-- the corpus embedding `η = conj(uS)⁻¹ ∘ ι : B →* Cbarᵐᵒᵖ`, carrying `KB` onto `Jbar.op` -/
@[expose] noncomputable def ηB : NativeSporadic.B →* Sbp := etaS gSeq ιB

theorem ηB_apply (s : NativeSporadic.B) : ηB s = (uS gSeq ιB)⁻¹ * ιB s * uS gSeq ιB :=
  etaS_apply gSeq ιB s

theorem ηB_injective : Function.Injective ηB := by
  intro x y h
  rw [ηB_apply, ηB_apply] at h
  have h1 : ιB x = ιB y := by
    have := h
    simpa using this
  exact isoB.injective h1

theorem ηB_surjective : Function.Surjective ηB := by
  intro y
  obtain ⟨X, hX⟩ := isoB.surjective (uS gSeq ιB * y * (uS gSeq ιB)⁻¹)
  refine ⟨X, ?_⟩
  rw [ηB_apply]
  have : ιB X = uS gSeq ιB * y * (uS gSeq ιB)⁻¹ := hX
  rw [this]; group

theorem H_map : Subgroup.map ηB KB = Subgroup.op Jbar := by
  have h := (pinned_B_max2_full_native_centralizer_and_two_part CTIB.betaS_explicit ιB ιB_beta).1
  have h2 := congrArg Subgroup.op h
  rw [Subgroup.op_unop] at h2
  exact h2

theorem mem_H_iff (x : NativeSporadic.B) : x ∈ KB ↔ ηB x ∈ Subgroup.op Jbar := by
  rw [← H_map]
  constructor
  · intro hx; exact ⟨x, hx, rfl⟩
  · rintro ⟨y, hy, hyx⟩
    have : y = x := ηB_injective hyx
    rwa [this] at hy

/-- `E = O_2(KB) = 2^{1+22}` -/
@[expose] noncomputable def E : Subgroup NativeSporadic.B := Ebar.op.comap ηB

theorem mem_E_iff (x : NativeSporadic.B) : x ∈ E ↔ ηB x ∈ Ebar.op := Iff.rfl

theorem E_le_H : E ≤ KB := fun x hx =>
  (mem_H_iff x).2 (Subgroup.op_le_op_iff.2 Ebar_le_Jbar hx)

theorem conj_mem_E {h e : NativeSporadic.B} (hh : h ∈ KB) (he : e ∈ E) : h * e * h⁻¹ ∈ E := by
  have hh' := (mem_H_iff h).1 hh
  have he' := (mem_E_iff e).1 he
  rw [mem_E_iff, map_mul, map_mul, map_inv]
  have hg : (ηB h).unop ∈ Jbar := hh'
  have hE : (ηB e).unop ∈ Ebar := he'
  have := conj_mem_Ebar hg hE
  rw [Subgroup.mem_op, unop_mul, unop_mul, unop_inv, ← mul_assoc]
  exact this

end CFSG.LeanEval.Ore.Sporadic.Local.BA
