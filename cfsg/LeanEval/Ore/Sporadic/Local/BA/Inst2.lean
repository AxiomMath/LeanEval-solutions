module

public import LeanEval.Ore.Sporadic.Local.BA.Inst
public import LeanEval.Ore.Sporadic.Local.BA.Abs2
public import LeanEval.Ore.Sporadic.Local.BA.Solv
public import CFSG.Monster.B.CTIB.Action

/-!
# B-A1: the explicit-table `Pre2` for the native Baby Monster
-/

public section

attribute [-instance] instCommGroupOfIsSimpleGroupOfIsNilpotent
  instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

set_option maxRecDepth 100000
set_option maxHeartbeats 400000

namespace CFSG.LeanEval.Ore.Sporadic.Local.BA

open CFSG.Monster.B CFSG.Monster.B.CTIB MulOpposite CFSG.Blueprint CFSG.Monster.B.Short CFSG.Monster
  CFSG.Monster.Code CFSG.Monster.Griess CFSG.Monster.Spin CFSG.Monster.SpinLattice
  CFSG.LeanEval.Ore.Sporadic.Local.XCalc

theorem eta_zb (c : Bool) : ηB (zb zB c) = zb (op xbar) c := by
  cases c
  · simp [zb]
  · simp [zb, eta_zB]

theorem eS_eq_op (i : Fin 22) : eS gSeq i = op (eE i : Cbar) := (op_unop _).symm

theorem gram_lit : ∀ i : Fin 22, CFSG.Monster.B.gramRows[(i : ℕ)]! = gramLit.getD i 0 := by
  decide +kernel

theorem sB_hg (i j : Fin 22) :
    sB i * sB j = sB j * sB i * zb zB (gT i j) := by
  apply ηB_injective
  rw [map_mul, map_mul, map_mul, eta_sB, eta_sB, eta_zb, ← eS_eq_op, ← eS_eq_op]
  have hc := commutator_eS CTIB.betaS_explicit i j
  have hn : (Max2.decMat CFSG.Monster.B.gramRows i j).val = if gT i j then 1 else 0 := by
    have h1 : gramRows[(i : ℕ)]! = gramLit.getD i 0 := gram_lit i
    have h2 : Max2.decMat CFSG.Monster.B.gramRows i j =
        if (gramRows[(i : ℕ)]!).testBit j then 1 else 0 := by
      rw [Max2.decMat, Matrix.of_apply, Code.bvec_apply]
    rw [h2, h1]
    unfold gT
    split_ifs <;> rfl
  rw [hn] at hc
  have : eS gSeq i * eS gSeq j = eS gSeq j * eS gSeq i * ((eS gSeq i)⁻¹ * (eS gSeq j)⁻¹ *
      eS gSeq i * eS gSeq j) := by group
  rw [this, hc]
  cases gT i j <;> simp [zb]

theorem sB_hq (j : Fin 22) : sB j * sB j = zb zB (qT j) := by
  apply ηB_injective
  rw [map_mul, eta_sB, eta_zb, ← eS_eq_op]
  have h : eS gSeq j * eS gSeq j = 1 := CTIB.es_mul_self j
  simp [qT, zb, h]

theorem psiE_eq (x : NativeSporadic.B) (hx : x ∈ E) (y : Sbp) (hy : ηB x = y)
    (h : y.unop ∈ Ebar) : ψE ⟨x, hx⟩ = psiBar ⟨y.unop, h⟩ := by
  subst hy; rfl

theorem psiE_prod (a : ℕ) :
    ψE (preB.prodE (List.finRange 22) (bits a)) =
      Multiplicative.ofAdd (∑ j : Fin 22, (if a.testBit j then (1 : ZMod 2) else 0) •
        Multiplicative.toAdd (psiBar (eE j))) := by
  refine (preB.psi_prodE (List.finRange 22) (bits a)).trans ?_
  rw [Fin.sum_univ_def]
  congr 2
  refine List.map_congr_left fun j _ => ?_
  have hb : preB.b j = Multiplicative.toAdd (psiBar (eE j)) := psiBasis_apply _ _ _ j
  rw [hb]
  by_cases h : a.testBit j = true <;> simp [h, bits]

theorem hA_aux (x : NativeSporadic.B) (R : Fin 22 → Fin 22 → ZMod 2)
    (hR : ∀ i : Fin 22, ∃ h : ((ηB x)⁻¹ * eS gSeq i * ηB x).unop ∈ Ebar,
      psiBar ⟨_, h⟩ = Multiplicative.ofAdd (∑ j, R i j • Multiplicative.toAdd (psiBar (eE j))))
    (j : Fin 22) (hxE : x⁻¹ * sB j * x⁻¹⁻¹ ∈ E) :
    ψE ⟨x⁻¹ * sB j * x⁻¹⁻¹, hxE⟩ =
      Multiplicative.ofAdd (∑ i, R j i • Multiplicative.toAdd (psiBar (eE i))) := by
  obtain ⟨h, hψ⟩ := hR j
  rw [← hψ]
  refine psiE_eq _ _ _ ?_ h
  rw [inv_inv, map_mul, map_mul, map_inv, eta_sB, eS_eq_op]

theorem r1_lit : ∀ j : Fin 22, Max2.Native.r1Rows[(j : ℕ)]! = r1Lit.getD j 0 := by decide +kernel

theorem r2_lit : ∀ j : Fin 22, Max2.Native.r2Rows[(j : ℕ)]! = r2Lit.getD j 0 := by decide +kernel

theorem decMat_lit (rows : Array ℕ) (j i : Fin 22) :
    Max2.decMat rows j i = if (rows[(j : ℕ)]!).testBit i then 1 else 0 := by
  rw [Max2.decMat, Matrix.of_apply, Code.bvec_apply]

theorem corpus_rows :
    (∀ i : Fin 22, ∃ h : ((ηB cB)⁻¹ * eS gSeq i * ηB cB).unop ∈ Ebar,
      psiBar ⟨_, h⟩ = Multiplicative.ofAdd (∑ j, Max2.decMat Max2.Native.r1Rows i j •
        Multiplicative.toAdd (psiBar (eE j)))) ∧
    (∀ i : Fin 22, ∃ h : ((ηB dB)⁻¹ * eS gSeq i * ηB dB).unop ∈ Ebar,
      psiBar ⟨_, h⟩ = Multiplicative.ofAdd (∑ j, Max2.decMat Max2.Native.r2Rows i j •
        Multiplicative.toAdd (psiBar (eE j)))) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, h1, h2, -⟩ :=
    pinned_B_max2_native_centralizer_and_quotient_action CTIB.betaS_explicit ιB ιB_beta
  exact ⟨h1, h2⟩

theorem sum_rows (rows : Array ℕ) (lit : List ℕ) (hl : ∀ j : Fin 22, rows[(j : ℕ)]! = lit.getD j 0)
    (j : Fin 22) :
    (∑ i : Fin 22, Max2.decMat rows j i • Multiplicative.toAdd (psiBar (eE i))) =
      ∑ i : Fin 22, (if (lit.getD j 0).testBit i then (1 : ZMod 2) else 0) •
        Multiplicative.toAdd (psiBar (eE i)) := by
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [decMat_lit, hl j]

theorem hA_B (k : Fin 2) (j : Fin 22) :
    ∃ h : preB.gH k * (preB.s j : NativeSporadic.B) * (preB.gH k)⁻¹ ∈ preB.E,
      preB.ψ ⟨_, h⟩ = preB.ψ (preB.prodE (List.finRange 22) (bits ((iT k j).1))) := by
  have hmem := preB.hn k _ (preB.s j).2
  refine ⟨hmem, ?_⟩
  show ψE ⟨_, hmem⟩ = ψE (preB.prodE (List.finRange 22) (bits ((iT k j).1)))
  rw [psiE_prod]
  fin_cases k
  · change ψE ⟨cB⁻¹ * sB j * (cB⁻¹)⁻¹, hmem⟩ = _
    rw [hA_aux cB (Max2.decMat Max2.Native.r1Rows) corpus_rows.1 j hmem,
      sum_rows _ r1Lit r1_lit j]
    simp [iT]
  · change ψE ⟨dB⁻¹ * sB j * (dB⁻¹)⁻¹, hmem⟩ = _
    rw [hA_aux dB (Max2.decMat Max2.Native.r2Rows) corpus_rows.2 j hmem,
      sum_rows _ r2Lit r2_lit j]
    simp [iT]

/-- the explicit tables over `preB` -/
@[expose] noncomputable def preB2 : Pre2 preB where
  g := gT
  q := qT
  hg := sB_hg
  hq := sB_hq
  A := fun k j => (iT k j).1
  hA := hA_B
  hsolv := hsolv_gT
  imgInv := iiT
  hinv := fun k j => tab_model k j

/-- the `XData` with literal tables -/
@[expose] noncomputable def xdataB' : XData NativeSporadic.B 22 2 := preB2.toXData

theorem xdataB'_g : xdataB'.g = gT := rfl
theorem xdataB'_q : xdataB'.q = qT := rfl
theorem xdataB'_img : xdataB'.img = iT := rfl
theorem xdataB'_imgInv : xdataB'.imgInv = iiT := rfl

end CFSG.LeanEval.Ore.Sporadic.Local.BA
