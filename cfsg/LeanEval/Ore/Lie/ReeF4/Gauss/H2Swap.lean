module

public import LeanEval.Ore.Lie.ReeF4.Gauss.Defs0
public import LeanEval.Ore.Lie.ReeF4.Gauss.RepCellProof

/-!
# `ree4_h2`: the `U ↔ V` swap of a state `v t u` (conjugation by `w₀`)

`(v, t, u) ↦ (t⁻¹ (w₀ u w₀⁻¹) t, t⁻¹, w₀ v w₀⁻¹)`: lets us assume `u ≠ 1`.
-/

public noncomputable section

namespace CFSG.LeanEval.Ore

open CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley CFSG.LieType.Ree CFSG.LieType.Simplicity
  CFSG.LeanEval.Ore.RepCell CFSG.SectionRank.LargeRee

variable {m : ℕ} {K : Type} [Field K] [Finite K] [CharP K ReeTag.F4.prime]

theorem longRep_sq : reeLongRep ReeTag.F4 K m * reeLongRep ReeTag.F4 K m = 1 := n0_sq

theorem longRep_conj_torus {x : reeFixed ReeTag.F4 K m} (hx : x ∈ reeTorusPart ReeTag.F4 K m) :
    reeLongRep ReeTag.F4 K m * x * (reeLongRep ReeTag.F4 K m)⁻¹ = x⁻¹ := by
  have hw0 : ∀ α : Root ReeTag.F4.tag,
      ((coxeterSystem ReeTag.F4.tag).wordProd ReeTag.F4.longWord • α).1 = -α.1 := fun α =>
    congrArg Subtype.val (wordProd_longWord_smul ReeTag.F4 α)
  exact Subtype.ext (nrep_conj_of_mem_H hw0 hx)

/-- `w₀ V w₀⁻¹ = U`. -/
theorem longRep_conj_V {v : reeFixed ReeTag.F4 K m} (hv : v ∈ reeF4V m K) :
    reeLongRep ReeTag.F4 K m * v * (reeLongRep ReeTag.F4 K m)⁻¹ ∈ reeUnipPart ReeTag.F4 K m := by
  obtain ⟨x, hx, rfl⟩ := Subgroup.mem_map.1 hv
  have h2 := longRep_sq (K := K) (m := m)
  have hinv : (reeLongRep ReeTag.F4 K m)⁻¹ = reeLongRep ReeTag.F4 K m := inv_eq_of_mul_eq_one_right h2
  simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
  have : reeLongRep ReeTag.F4 K m * (reeLongRep ReeTag.F4 K m * x * (reeLongRep ReeTag.F4 K m)⁻¹) *
      (reeLongRep ReeTag.F4 K m)⁻¹ = x := by
    rw [hinv]
    calc _ = (reeLongRep ReeTag.F4 K m * reeLongRep ReeTag.F4 K m) * x *
          (reeLongRep ReeTag.F4 K m * reeLongRep ReeTag.F4 K m) := by group
      _ = x := by rw [h2]; group
  rw [this]; exact hx

/-- `w₀ U w₀⁻¹ = V`. -/
theorem longRep_conj_U {u : reeFixed ReeTag.F4 K m} (hu : u ∈ reeUnipPart ReeTag.F4 K m) :
    reeLongRep ReeTag.F4 K m * u * (reeLongRep ReeTag.F4 K m)⁻¹ ∈ reeF4V m K :=
  Subgroup.mem_map.2 ⟨u, hu, rfl⟩

/-- The torus normalises `V`. -/
theorem torus_conj_V {t v : reeFixed ReeTag.F4 K m} (ht : t ∈ reeTorusPart ReeTag.F4 K m)
    (hv : v ∈ reeF4V m K) : t * v * t⁻¹ ∈ reeF4V m K := by
  obtain ⟨x, hx, rfl⟩ := Subgroup.mem_map.1 hv
  refine Subgroup.mem_map.2 ⟨(reeLongRep ReeTag.F4 K m)⁻¹ * t * reeLongRep ReeTag.F4 K m * x *
    ((reeLongRep ReeTag.F4 K m)⁻¹ * t * reeLongRep ReeTag.F4 K m)⁻¹, ?_, ?_⟩
  · have h2 := longRep_sq (K := K) (m := m)
    have hinv : (reeLongRep ReeTag.F4 K m)⁻¹ = reeLongRep ReeTag.F4 K m :=
      inv_eq_of_mul_eq_one_right h2
    have ht' : (reeLongRep ReeTag.F4 K m)⁻¹ * t * reeLongRep ReeTag.F4 K m ∈
        reeTorusPart ReeTag.F4 K m := by
      have h3 := conj_torus (K := K) (m := m) W0 ht
      show (relNrepHom K m W0)⁻¹ * t * relNrepHom K m W0 ∈ reeTorusPart ReeTag.F4 K m
      rw [n0_inv]
      rwa [n0_inv] at h3
    exact (Subgroup.mem_normalizer_iff.mp
      ((nativeRootSubgroups ReeTag.F4.tag K).B_le_normalizer_U
        ((nativeData ReeTag.F4.tag K).H_le_B ht'))  _).mp hx
  · simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
    group


/-- Swap of a state `v t u` (conjugation by `u₁⁻¹ w₀`, `u₁ = w₀ v w₀⁻¹`): `(t⁻¹ v₁ t, t⁻¹, u₁)`
with `v₁ = w₀ u w₀⁻¹`.  If `v ≠ 1` the new unipotent part `u₁` is `≠ 1`. -/
theorem ree4_swap_state {v t u : reeFixed ReeTag.F4 K m} (hv : v ∈ reeF4V m K)
    (ht : t ∈ reeTorusPart ReeTag.F4 K m) (hu : u ∈ reeUnipPart ReeTag.F4 K m) :
    ∃ kk v' t' u' : reeFixed ReeTag.F4 K m, v' ∈ reeF4V m K ∧ t' ∈ reeTorusPart ReeTag.F4 K m ∧
      u' ∈ reeUnipPart ReeTag.F4 K m ∧ (v ≠ 1 → u' ≠ 1) ∧
      kk * (v * t * u) * kk⁻¹ = v' * t' * u' := by
  set w := reeLongRep ReeTag.F4 K m with hw
  have hu₁ : w * v * w⁻¹ ∈ reeUnipPart ReeTag.F4 K m := longRep_conj_V hv
  have hv₁ : w * u * w⁻¹ ∈ reeF4V m K := longRep_conj_U hu
  have hwt : w * t * w⁻¹ = t⁻¹ := longRep_conj_torus ht
  refine ⟨(w * v * w⁻¹)⁻¹ * w, t⁻¹ * (w * u * w⁻¹) * t⁻¹⁻¹, t⁻¹, w * v * w⁻¹,
    ?_, inv_mem ht, hu₁, fun hne h1 => hne ?_, ?_⟩
  · exact torus_conj_V (inv_mem ht) hv₁
  · have : v = w⁻¹ * (w * v * w⁻¹) * w := by group
    rw [this, h1]; group
  · calc (w * v * w⁻¹)⁻¹ * w * (v * t * u) * ((w * v * w⁻¹)⁻¹ * w)⁻¹
        = (w * v * w⁻¹)⁻¹ * ((w * v * w⁻¹) * (w * t * w⁻¹) * (w * u * w⁻¹)) * (w * v * w⁻¹) := by
          group
      _ = _ := by rw [hwt]; group

end CFSG.LeanEval.Ore
