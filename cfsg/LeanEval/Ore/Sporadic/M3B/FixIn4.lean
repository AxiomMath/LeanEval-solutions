module

public import LeanEval.Ore.Sporadic.M3B.FixIn3

/-!
# M3B P14: `|C_Q(wH0)| ≥ 3^5` (see `FixIn3`)
-/

@[expose] public section

set_option linter.unusedSectionVars false

attribute [-instance] instCommGroupOfIsSimpleGroupOfIsNilpotent
  instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

-- kernel-checked certificate check by `decide`/`simp` over large literal matrix data; default budget too small.
set_option maxHeartbeats 1000000
set_option maxRecDepth 100000

namespace CFSG.LeanEval.Ore.M3B

open Module Matrix CFSG.HardMathSupport.Timmesfeld.SporadicBalance.ThreeBNF CFSG.AGLEmbedding.Norton.MON5_7
  CFSG.Monster.Generated CFSG.Monster.B.Pinned

attribute [local irreducible] wMat

theorem wH0_tbw (hB : Bridge) : wH0⁻¹ * tbw * wH0 = tbw := by
  have := (Subgroup.mem_inf.1 (wH0_mem hB)).2
  rw [mem_centralizer_iff'] at this
  exact this

/-- every lift of a row-fixed vector of `ρ wH0` lies in `C_Q(wH0)` -/
theorem lift_fixed (hB : Bridge) (v : Fin 12 → ZMod 3) (hv : v ᵥ* wMat = v) :
    ∃ q : Gmat, q ∈ QQ ⊓ Subgroup.centralizer ({wH0} : Set Gmat) ∧
      coord 3 tbq tbw tbM q = v := by
  haveI : Finite Gmat := CFSG.Monster.Generated.finite_Gmat
  have hD := tbCommData
  obtain ⟨g, hg⟩ := hD.coordHom_surjective (Multiplicative.ofAdd v)
  have hq0 : g.1 ∈ QQ := g.2
  have hcg : coord 3 tbq tbw tbM g.1 = v := by
    have := congrArg Multiplicative.toAdd hg
    simpa [CommData.coordHom_apply] using this
  set q0 := g.1 with hq0d
  have hb : ∀ i, wH0⁻¹ * tbq i * wH0 ∈ Subgroup.closure (Set.range tbq) :=
    fun i => tbL_conj wH0 (wH0_memL hB) _ (tbq_mem i)
  have hq' : wH0⁻¹ * q0 * wH0 ∈ QQ := tbL_conj wH0 (wH0_memL hB) q0 hq0
  have hc' : coord 3 tbq tbw tbM (wH0⁻¹ * q0 * wH0) = v := by
    rw [hD.coord_conj hb hq0, hcg, actMat_wH0 hB, hv]
  have hz : q0⁻¹ * (wH0⁻¹ * q0 * wH0) ∈ Subgroup.zpowers tbw := by
    apply coord_zero_mem (QQ.mul_mem (QQ.inv_mem hq0) hq')
    rw [hD.coord_mul (QQ.inv_mem hq0) hq', hD.coord_inv hq0, hcg, hc']
    simp
  obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.1 hz
  have hwt : wH0⁻¹ * tbw * wH0 = tbw := wH0_tbw hB
  have hw2 : wH0 * wH0 = 1 := wH0_sq
  have hwi : wH0⁻¹ = wH0 := inv_eq_of_mul_eq_one_right hw2
  have hqc : wH0⁻¹ * q0 * wH0 = q0 * tbw ^ k := by
    rw [hk]; group
  have hct : wH0⁻¹ * tbw ^ k * wH0 = tbw ^ k := by
    have : wH0⁻¹ * tbw ^ k * wH0 = (wH0⁻¹ * tbw * wH0) ^ k := by
      simpa using (map_zpow (MulAut.conj wH0⁻¹) tbw k)
    rw [this, hwt]
  generalize hcdef : tbw ^ k = c at hqc hct
  have e1 : wH0⁻¹ * (wH0⁻¹ * q0 * wH0) * wH0 = q0 * c * c := by
    rw [hqc]
    calc wH0⁻¹ * (q0 * c) * wH0 = (wH0⁻¹ * q0 * wH0) * (wH0⁻¹ * c * wH0) := by group
      _ = q0 * c * c := by rw [hqc, hct]
  have e2 : wH0⁻¹ * (wH0⁻¹ * q0 * wH0) * wH0 = q0 := by
    rw [hwi]
    calc wH0 * (wH0 * q0 * wH0) * wH0 = (wH0 * wH0) * q0 * (wH0 * wH0) := by group
      _ = q0 := by rw [hw2]; group
  have hcc : c * c = 1 := by
    have : q0 * (c * c) = q0 * 1 := by rw [mul_one, ← mul_assoc, ← e1, e2]
    exact mul_left_cancel this
  have hc3 : c ^ 3 = 1 := by
    rw [← hcdef, ← zpow_natCast, ← _root_.zpow_mul, mul_comm, _root_.zpow_mul]
    have : tbw ^ ((3 : ℕ) : ℤ) = 1 := by rw [zpow_natCast]; exact tbw_pow_three
    rw [this, _root_.one_zpow]
  have hc1 : c = 1 := by
    have : c ^ 3 = (c * c) * c := pow_three' c
    rw [hc3, hcc, one_mul] at this
    exact this.symm
  refine ⟨q0, Subgroup.mem_inf.2 ⟨hq0, ?_⟩, hcg⟩
  rw [Subgroup.mem_centralizer_iff]
  intro h hh
  rw [Set.mem_singleton_iff] at hh
  subst hh
  rw [hc1, mul_one] at hqc
  calc wH0 * q0 = wH0 * (wH0⁻¹ * q0 * wH0) := by rw [hqc]
    _ = q0 * wH0 := by group

theorem card_CQw_ge (hB : Bridge) :
    3 ^ 5 ≤ Nat.card ↥(QQ ⊓ Subgroup.centralizer ({wH0} : Set Gmat)) := by
  haveI : Finite Gmat := CFSG.Monster.Generated.finite_Gmat
  have hD := tbCommData
  set T : Subgroup Gmat := QQ ⊓ Subgroup.centralizer ({wH0} : Set Gmat) with hT
  let ψ : T →* Multiplicative (Fin 12 → ZMod 3) :=
    hD.coordHom.comp (Subgroup.inclusion (inf_le_left : T ≤ QQ))
  have hcard := Subgroup.card_ker_mul_card_range ψ
  have hker : 3 ≤ Nat.card ψ.ker := by
    have h3 : Nat.card (Subgroup.zpowers tbw) = 3 := by
      rw [Nat.card_zpowers, hD.orderOf_z]
    refine le_trans (le_of_eq h3.symm) (Nat.card_le_card_of_injective
      (fun t : Subgroup.zpowers tbw => (⟨⟨(t : Gmat), Subgroup.mem_inf.2 ⟨?_, ?_⟩⟩, ?_⟩ : ψ.ker)) ?_)
    · exact (Subgroup.zpowers_le.2 tbw_mem) t.2
    · rw [Subgroup.mem_centralizer_iff]
      intro h hh
      rw [Set.mem_singleton_iff] at hh
      subst hh
      obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.1 t.2
      rw [← hk]
      have hwt : wH0⁻¹ * tbw * wH0 = tbw := wH0_tbw hB
      have : wH0⁻¹ * tbw ^ k * wH0 = tbw ^ k := by
        have e : wH0⁻¹ * tbw ^ k * wH0 = (wH0⁻¹ * tbw * wH0) ^ k := by
          simpa using (map_zpow (MulAut.conj wH0⁻¹) tbw k)
        rw [e, hwt]
      calc wH0 * tbw ^ k = wH0 * (wH0⁻¹ * tbw ^ k * wH0) := by rw [this]
        _ = tbw ^ k * wH0 := by group
    · rw [MonoidHom.mem_ker]
      show hD.coordHom ⟨(t : Gmat), _⟩ = 1
      rw [CommData.coordHom_apply]
      show Multiplicative.ofAdd (coord 3 tbq tbw tbM (t : Gmat)) = 1
      rw [hD.coord_of_mem_zpowers t.2]; rfl
    · intro a b hab
      apply Subtype.ext
      exact congrArg (fun y => (((y.1 : T) : Gmat))) hab
  have hrange : 3 ^ 4 ≤ Nat.card ψ.range := by
    rw [← card_rowfix_wMat]
    refine Nat.card_le_card_of_injective
      (fun v : {v : Fin 12 → ZMod 3 // v ᵥ* wMat = v} =>
        (⟨Multiplicative.ofAdd v.1, ?_⟩ : ψ.range)) ?_
    · obtain ⟨q, hq, hcq⟩ := lift_fixed hB v.1 v.2
      refine ⟨⟨q, hq⟩, ?_⟩
      show hD.coordHom ⟨q, _⟩ = _
      rw [CommData.coordHom_apply]
      exact congrArg Multiplicative.ofAdd hcq
    · intro a b hab
      apply Subtype.ext
      exact Multiplicative.ofAdd.injective
        (congrArg (fun y : ψ.range => (y : Multiplicative (Fin 12 → ZMod 3))) hab)
  calc 3 ^ 5 = 3 * 3 ^ 4 := by norm_num
    _ ≤ Nat.card ψ.ker * Nat.card ψ.range := Nat.mul_le_mul hker hrange
    _ = Nat.card T := hcard

end CFSG.LeanEval.Ore.M3B
