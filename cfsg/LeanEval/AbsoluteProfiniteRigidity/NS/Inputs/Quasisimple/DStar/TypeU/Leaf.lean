module

public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.DStar.TypeU.Cover
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.DStar.TypeU.Sections
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.DStar.TypeU.UnitaryWitness

/-!
# `δ*`, type U: the leaf for `S/Z(S) ≃* PSU_n(q)`  (node `qs-dstar-typeU-leaf`)
-/

public section

namespace NikolovSegal.Quasisimple.DStar.TypeU

open CFSG.Open
open scoped commutatorElement

universe u

/-- The conclusion of `DStarLeafBlau` with `r = 1`. -/
@[expose] def CentralGen (S : Type*) [Group S] : Prop :=
  ∃ a b : S, ⁅a, b⁆ ∈ Subgroup.center S ∧ Subgroup.center S ≤ Subgroup.zpowers ⁅a, b⁆

theorem CentralGen.of_mulEquiv {S T : Type*} [Group S] [Group T] (φ : S ≃* T)
    (h : CentralGen T) : CentralGen S := by
  obtain ⟨a, b, hc, hg⟩ := h
  refine ⟨φ.symm a, φ.symm b, ?_, ?_⟩
  · rw [← map_commutatorElement]
    refine Subgroup.mem_center_iff.2 fun g => ?_
    apply φ.injective
    simp only [map_mul, MulEquiv.apply_symm_apply]
    exact (Subgroup.mem_center_iff.1 hc (φ g))
  · intro x hx
    have hx' : φ x ∈ Subgroup.center T := by
      refine Subgroup.mem_center_iff.2 fun t => ?_
      obtain ⟨s, rfl⟩ := φ.surjective t
      rw [← map_mul, ← map_mul, (Subgroup.mem_center_iff.1 hx s).symm]
    obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.1 (hg hx')
    refine Subgroup.mem_zpowers_iff.2 ⟨k, φ.injective ?_⟩
    rw [map_zpow, map_commutatorElement, MulEquiv.apply_symm_apply, MulEquiv.apply_symm_apply, hk]

theorem exists_mulEquiv_type0 (S : Type u) [Group S] [Finite S] :
    ∃ (T : Type) (_ : Group T), Finite T ∧ Nonempty (S ≃* T) := by
  obtain ⟨N, ⟨e⟩⟩ := Finite.exists_equiv_fin S
  haveI : Small.{0} S := ⟨⟨Fin N, ⟨e⟩⟩⟩
  exact ⟨Shrink.{0} S, inferInstance, inferInstance, ⟨(Shrink.mulEquiv (α := S)).symm⟩⟩

variable {F : Type} [Field F] [Finite F] {p f : ℕ} [Fact p.Prime] [CharP F p]

/-- (`qs-dstar-typeU-leaf`) -/
theorem typeU_leaf (hF : Nat.card F = (p ^ f) ^ 2) {n : ℕ} (hg : UGood n p f)
    {S : Type u} [Group S] [Finite S] (hperf : Group.IsPerfect S)
    (e : (S ⧸ Subgroup.center S) ≃* StatedProj (StatedSU n (p ^ f) F)) :
    ∃ a b : S, ⁅a, b⁆ ∈ Subgroup.center S ∧ Subgroup.center S ≤ Subgroup.zpowers ⁅a, b⁆ := by
  have hn : 1 ≤ n := by
    rcases hg with ⟨_, h, _⟩ | ⟨_, h, _⟩ | ⟨_, h, _⟩ | ⟨_, h, _⟩ <;> omega
  haveI : NeZero n := ⟨by omega⟩
  obtain ⟨T, _, _, ⟨φ⟩⟩ := exists_mulEquiv_type0 S
  refine CentralGen.of_mulEquiv φ ?_
  haveI := hperf
  have hperfT : Group.IsPerfect T := Group.IsPerfect.ofSurjective (f := φ.toMonoidHom) φ.surjective
  have hcm : (Subgroup.center S).map φ.toMonoidHom = Subgroup.center T := by
    ext t
    obtain ⟨s, rfl⟩ := φ.surjective t
    simp only [Subgroup.mem_map, MulEquiv.coe_toMonoidHom]
    constructor
    · rintro ⟨x, hx, hxs⟩
      rw [← φ.injective hxs]
      refine Subgroup.mem_center_iff.2 fun u => ?_
      obtain ⟨v, rfl⟩ := φ.surjective u
      rw [← map_mul, ← map_mul, Subgroup.mem_center_iff.1 hx v]
    · intro hs
      refine ⟨s, Subgroup.mem_center_iff.2 fun v => φ.injective ?_, rfl⟩
      rw [map_mul, map_mul]
      exact Subgroup.mem_center_iff.1 hs (φ v)
  let eT : (T ⧸ Subgroup.center T) ≃* StatedProj (StatedSU n (p ^ f) F) :=
    (QuotientGroup.congr (Subgroup.center S) (Subgroup.center T) φ hcm).symm.trans e
  obtain ⟨A, B, hc, hgen⟩ := statedSU_witness hF n
  have hker : (QuotientGroup.mk' ((StatedScalars (Fin n) F).subgroupOf (StatedSU n (p ^ f) F))).ker =
      (StatedScalars (Fin n) F).subgroupOf (StatedSU n (p ^ f) F) := QuotientGroup.ker_mk' _
  exact exists_gen_of_cover hperfT _ (QuotientGroup.mk'_surjective _)
    (by rw [hker]
        exact CFSG.LieType.Steinberg.CentralExt.SUEvenTwo.statedScalars_subgroupOf_le_center n _ F)
    (fun E _ _ π hπ hcen => statedSU_section hF hg hπ hcen) eT A B hc (by rw [hker]; exact hgen)

end NikolovSegal.Quasisimple.DStar.TypeU
