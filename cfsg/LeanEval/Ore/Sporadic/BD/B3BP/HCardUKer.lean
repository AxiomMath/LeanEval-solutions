module

public import LeanEval.Ore.Sporadic.M3B.MainFinal
public import LeanEval.Ore.Sporadic.M3B.FixIn4
public import LeanEval.Ore.Sporadic.M3B.BridgeHolds

/-!
# B-3B: kernel part of `|C_{H0}(uH0)|`

`|QQ ⊓ C(uH0)| ≤ 3^9`.  See `BLUEPRINT-HCardU.md` (leaf K).
-/

public section

attribute [-instance] instCommGroupOfIsSimpleGroupOfIsNilpotent
  instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 1000000

namespace CFSG.LeanEval.Ore.M3B

open Matrix CFSG.Monster.B.Pinned CFSG.HardMathSupport.Timmesfeld.SporadicBalance.ThreeBNF CFSG.AGLEmbedding.Norton.MON5_7
  CFSG.Monster.Generated CFSG.Monster.Existence

attribute [local irreducible] wMat

/-- the kernel of `A` and of `Aᵀ` have the same dimension (square matrices over a field) -/
private theorem finrank_ker_transpose (A : Matrix (Fin 12) (Fin 12) (ZMod 3)) :
    Module.finrank (ZMod 3) (LinearMap.ker (Matrix.toLin' A.transpose)) =
      Module.finrank (ZMod 3) (LinearMap.ker (Matrix.toLin' A)) := by
  haveI : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have h1 := LinearMap.finrank_range_add_finrank_ker (Matrix.toLin' A.transpose)
  have h2 := LinearMap.finrank_range_add_finrank_ker (Matrix.toLin' A)
  have h3 : Module.finrank (ZMod 3) (LinearMap.range (Matrix.toLin' A.transpose)) =
      Module.finrank (ZMod 3) (LinearMap.range (Matrix.toLin' A)) := by
    have := Matrix.rank_transpose A
    exact this
  simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at h1 h2
  omega

/-- Membership in the kernel of `Mᵀ - 1` is the row-vector fixed-point condition `v ᵥ* M = v`. -/
theorem mem_ker_transpose_sub_one (M : Matrix (Fin 12) (Fin 12) (ZMod 3)) (v : Fin 12 → ZMod 3) :
    v ∈ LinearMap.ker (Matrix.toLin' (M.transpose - 1 : Matrix (Fin 12) (Fin 12) (ZMod 3))) ↔
      v ᵥ* M = v := by
  rw [LinearMap.mem_ker, Matrix.toLin'_apply, Matrix.sub_mulVec, Matrix.one_mulVec,
    Matrix.mulVec_transpose, sub_eq_zero]

/-- The row-fixed space of `-wMat` has `3 ^ 8` elements. -/
theorem card_rowfix_neg_wMat :
    Nat.card {v : Fin 12 → ZMod 3 // v ᵥ* (-wMat) = v} = 3 ^ 8 := by
  have e : {v : Fin 12 → ZMod 3 // v ᵥ* (-wMat) = v} ≃
      LinearMap.ker (Matrix.toLin' ((-wMat).transpose - 1 : Matrix (Fin 12) (Fin 12) (ZMod 3))) :=
    { toFun := fun v => ⟨v.1, (mem_ker_transpose_sub_one _ v.1).2 v.2⟩
      invFun := fun v => ⟨v.1, (mem_ker_transpose_sub_one _ v.1).1 v.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Nat.card_congr e]
  haveI : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  letI : Fintype (LinearMap.ker (Matrix.toLin' ((-wMat).transpose - 1 : Matrix (Fin 12) (Fin 12) (ZMod 3)))) :=
    Fintype.ofFinite _
  have hT : ((-wMat).transpose - 1 : Matrix (Fin 12) (Fin 12) (ZMod 3)) =
      (-wMat - 1 : Matrix (Fin 12) (Fin 12) (ZMod 3)).transpose := by
    rw [Matrix.transpose_sub, Matrix.transpose_one]
  rw [Nat.card_eq_fintype_card, Module.card_eq_pow_finrank (K := ZMod 3), hT, ZMod.card,
    finrank_ker_transpose]
  exact congrArg (fun n => 3 ^ n) fixdim_u

/-- **Leaf K.**  `C_Q(u)` for the extraspecial `Q = 3^{1+12}` and the 2A involution `uH0`
(acting on `Q/Z(Q) ≅ F_3^12` with 8-dim fixed space) has order `≤ 3^9`: the coordinate map
`C_Q(u) → F_3^12` has kernel in `Z(Q) = ⟨tbw⟩` and image in the fixed space of `ρ uH0 = -wMat`. -/
theorem card_QQ_cent_uH0_le :
    Nat.card ↥(QQ ⊓ Subgroup.centralizer ({uH0} : Set Gmat)) ≤ 3 ^ 9 := by
  haveI : Finite Gmat := CFSG.Monster.Generated.finite_Gmat
  have hB : Bridge := bridge_holds
  have hD := tbCommData
  set T : Subgroup Gmat := QQ ⊓ Subgroup.centralizer ({uH0} : Set Gmat) with hT
  let ψ : T →* Multiplicative (Fin 12 → ZMod 3) :=
    hD.coordHom.comp (Subgroup.inclusion (inf_le_left : T ≤ QQ))
  have hcard := Subgroup.card_ker_mul_card_range ψ
  have hker : Nat.card ψ.ker ≤ 3 := by
    have h3 : Nat.card (Subgroup.zpowers tbw) = 3 := by
      rw [Nat.card_zpowers, hD.orderOf_z]
    refine le_trans (Nat.card_le_card_of_injective
      (fun t : ψ.ker => (⟨(t.1.1 : Gmat), ?_⟩ : Subgroup.zpowers tbw)) ?_) h3.le
    · apply coord_zero_mem (Subgroup.mem_inf.1 t.1.2).1
      have := t.2
      rw [MonoidHom.mem_ker] at this
      have h2 := congrArg Multiplicative.toAdd this
      simpa [ψ, CommData.coordHom_apply] using h2
    · intro a b hab
      have := congrArg (fun x : Subgroup.zpowers tbw => (x : Gmat)) hab
      exact Subtype.ext (Subtype.ext this)
  have hrange : Nat.card ψ.range ≤ 3 ^ 8 := by
    rw [← card_rowfix_neg_wMat]
    refine Nat.card_le_card_of_injective
      (fun v : ψ.range => (⟨Multiplicative.toAdd v.1, ?_⟩ :
        {v : Fin 12 → ZMod 3 // v ᵥ* (-wMat) = v})) ?_
    · obtain ⟨q, hq⟩ := v.2
      have hq0 : (q : Gmat) ∈ QQ := (Subgroup.mem_inf.1 q.2).1
      have hqc : uH0 * (q : Gmat) = (q : Gmat) * uH0 :=
        (Subgroup.mem_centralizer_singleton_iff.1 (Subgroup.mem_inf.1 q.2).2).symm
      have hcq : coord 3 tbq tbw tbM (q : Gmat) = Multiplicative.toAdd v.1 := by
        have := congrArg Multiplicative.toAdd hq
        simpa [ψ, CommData.coordHom_apply] using this
      have hb : ∀ i, uH0⁻¹ * tbq i * uH0 ∈ Subgroup.closure (Set.range tbq) :=
        fun i => tbL_conj uH0 (Subgroup.mem_inf.1 (uH0_mem hB)).1 _ (tbq_mem i)
      have h1 := hD.coord_conj hb hq0
      have h2 : uH0⁻¹ * (q : Gmat) * uH0 = (q : Gmat) := by
        rw [mul_assoc, ← hqc]; group
      rw [h2, hcq, actMat_uH0 hB] at h1
      exact h1.symm
    · intro a b hab
      exact Subtype.ext (Multiplicative.toAdd.injective (Subtype.mk.inj hab))
  calc Nat.card T = _ := hcard.symm
    _ ≤ 3 * 3 ^ 8 := Nat.mul_le_mul hker hrange
    _ = 3 ^ 9 := by norm_num

end CFSG.LeanEval.Ore.M3B
