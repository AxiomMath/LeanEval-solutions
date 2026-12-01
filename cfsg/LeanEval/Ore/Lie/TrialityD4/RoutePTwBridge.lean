module

public import LeanEval.Ore.Lie.TrialityD4.RoutePTwDefs
public import LeanEval.Ore.Lie.TrialityD4.RoutePTwUW
public import CFSG.LieType.Steinberg.TwistedD4.Fixed
public import CFSG.LieType.Steinberg.TwistedD4.Roots

/-!
# ³D₄ route P: the level filtrations `RadGe`/`NegRadGe` inside the adjoint `D₄` group

With the weight `e ∘ proj` on the `D₄` lattice (`e` = `±` the level on the relative `G₂` lattice),
`RadGe j k ≤ UW k` and `UW k ⊓ twistFixed ≤ RadGe j k` (`k ≥ 1`), via
`iSup_rootGroup_inf_twistFixed_le`.
-/

public noncomputable section

namespace CFSG.LeanEval.Ore.TrialityD4Core.Bridge

open CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley CFSG.LieType.Steinberg
  CFSG.LieType.Steinberg.Adjoint CFSG.LieType.Steinberg.TwistedD4 CFSG.LieType.TitsSimplicity
  CFSG.LeanEval.Ore.TrialityD4Core.UW

variable {K : Type} [Field K] {σ : K →+* K}

/-- the index of the level coordinate -/
@[expose] def idx (j : Fin (Tag.rank .G2)) : Fin (Tag.rank .G2) :=
  if j.val = 0 then ⟨1, by decide⟩ else ⟨0, by decide⟩

/-- the level, as an additive map on the relative lattice -/
@[expose] def lvlHom (j : Fin (Tag.rank .G2)) : (Fin (Tag.rank .G2) → ℤ) →+ ℤ :=
  Pi.evalAddMonoidHom (fun _ => ℤ) (idx j)

theorem lvlHom_apply (j : Fin (Tag.rank .G2)) (β : Fin (Tag.rank .G2) → ℤ) :
    lvlHom j β = lvl j β := rfl

/-- the pulled-back weight on the `D₄` lattice -/
@[expose] def wt (e : (Fin (Tag.rank .G2) → ℤ) →+ ℤ) : (Fin d4.rank → ℤ) →+ ℤ := e.comp proj

theorem twistedRootSubgroupD4_le_UW (e : (Fin (Tag.rank .G2) → ℤ) →+ ℤ) {k : ℤ} (hk : 1 ≤ k)
    {β : Fin (Tag.rank .G2) → ℤ} (hβ : k ≤ e β) :
    twistedRootSubgroupD4 σ β ≤ UW K (wt e) k := by
  refine inf_le_left.trans (iSup₂_le fun α _ => iSup_le fun ⟨c, hc, he⟩ => ?_)
  refine rootGroup_le_UW (wt e) ?_
  change k ≤ e (proj α)
  rw [proj_apply, he, map_nsmul, nsmul_eq_mul]
  have : (1 : ℤ) ≤ c := by exact_mod_cast hc
  nlinarith

theorem UW_inf_le (e : (Fin (Tag.rank .G2) → ℤ) →+ ℤ) {k : ℤ} (hk : 1 ≤ k) :
    UW K (wt e) k ⊓ twistFixed .D4 K σ ≤
      ⨆ β ∈ {β : Fin (Tag.rank .G2) → ℤ | IsRoot .G2 β ∧ k ≤ e β}, twistedRootSubgroupD4 σ β := by
  have hf : ∀ v, wt e (TwistedD4.rho v) = wt e v := fun v => by simp only [wt, AddMonoidHom.comp_apply, proj_rho]
  refine (iSup_rootGroup_inf_twistFixed_le σ hf (Ψ := Psi (wt e) k) (fun α hα => ⟨hα.1, by
      have := hα.2; omega⟩) (fun α hα γ hγ hr => ⟨hr, by
      rw [map_add]; have := hα.2; have := hγ.2; omega⟩)
    (fun α hα => ⟨isRoot_rho hα.1, by rw [hf]; exact hα.2⟩)).trans ?_
  refine iSup₂_le fun β ⟨α, hα, hαβ⟩ => ?_
  subst hαβ
  exact le_iSup₂_of_le (f := fun β (_ : β ∈ {β : Fin (Tag.rank .G2) → ℤ | IsRoot .G2 β ∧ k ≤ e β}) =>
    twistedRootSubgroupD4 σ β) (proj α) ⟨isRoot_proj hα.1, hα.2⟩ le_rfl

theorem ht_pos_of_lvl {j : Fin (Tag.rank .G2)} {β : Fin (Tag.rank .G2) → ℤ} (hβ : IsRoot .G2 β)
    (h : 1 ≤ lvl j β) : 0 < ht β := by
  have hs : ht β = β ⟨0, by decide⟩ + β ⟨1, by decide⟩ := Fin.sum_univ_two β
  simp only [lvl] at h
  rcases hβ.nonneg_or_nonpos with h0 | h0
  · have a : 0 ≤ β ⟨0, by decide⟩ := h0 _
    have b : 0 ≤ β ⟨1, by decide⟩ := h0 _
    split_ifs at h <;> omega
  · have a : β ⟨0, by decide⟩ ≤ 0 := h0 _
    have b : β ⟨1, by decide⟩ ≤ 0 := h0 _
    split_ifs at h <;> omega

theorem ht_neg_of_lvl {j : Fin (Tag.rank .G2)} {β : Fin (Tag.rank .G2) → ℤ} (hβ : IsRoot .G2 β)
    (h : 1 ≤ -lvl j β) : ht β < 0 := by
  have hs : ht β = β ⟨0, by decide⟩ + β ⟨1, by decide⟩ := Fin.sum_univ_two β
  simp only [lvl] at h
  rcases hβ.nonneg_or_nonpos with h0 | h0
  · have a : 0 ≤ β ⟨0, by decide⟩ := h0 _
    have b : 0 ≤ β ⟨1, by decide⟩ := h0 _
    split_ifs at h <;> omega
  · have a : β ⟨0, by decide⟩ ≤ 0 := h0 _
    have b : β ⟨1, by decide⟩ ≤ 0 := h0 _
    split_ifs at h <;> omega

theorem mem_iSup_iff {S : Set (Fin (Tag.rank .G2) → ℤ)} (hS : ∀ β ∈ S, IsRoot .G2 β)
    {y : twistedGroup σ} :
    y ∈ ⨆ β ∈ S, twistedRootGroup σ β ↔ (y : adjointGroup d4 K) ∈ ⨆ β ∈ S, twistedRootSubgroupD4 σ β := by
  rw [iSup_twistedRootGroup_eq_subgroupOf σ hS]
  exact Subgroup.mem_subgroupOf

/-- `RadGe` inside `UW` (positive level) -/
theorem radGe_coe_mem (j : Fin (Tag.rank .G2)) {k : ℕ} (hk : 1 ≤ k) {y : twistedGroup σ}
    (hy : y ∈ RadGe (σ := σ) j k) : (y : adjointGroup d4 K) ∈ UW K (wt (lvlHom j)) k := by
  rw [RadGe, mem_iSup_iff (S := {β : Fin (Tag.rank .G2) → ℤ | IsRoot .G2 β ∧ 0 < ht β ∧ (k : ℤ) ≤ lvl j β}) (fun β (hβ : IsRoot .G2 β ∧ 0 < ht β ∧ (k : ℤ) ≤ lvl j β) => hβ.1)] at hy
  exact (iSup₂_le fun β hβ => twistedRootSubgroupD4_le_UW (lvlHom j) (by exact_mod_cast hk)
    hβ.2.2) hy

theorem negRadGe_coe_mem (j : Fin (Tag.rank .G2)) {k : ℕ} (hk : 1 ≤ k) {y : twistedGroup σ}
    (hy : y ∈ NegRadGe (σ := σ) j k) : (y : adjointGroup d4 K) ∈ UW K (wt (-lvlHom j)) k := by
  rw [NegRadGe, mem_iSup_iff (S := {β : Fin (Tag.rank .G2) → ℤ | IsRoot .G2 β ∧ ht β < 0 ∧ (k : ℤ) ≤ -lvl j β}) (fun β (hβ : IsRoot .G2 β ∧ ht β < 0 ∧ (k : ℤ) ≤ -lvl j β) => hβ.1)] at hy
  exact (iSup₂_le fun β hβ => twistedRootSubgroupD4_le_UW (-lvlHom j) (by exact_mod_cast hk)
    hβ.2.2) hy

theorem mem_radGe_of_coe (j : Fin (Tag.rank .G2)) {k : ℕ} (hk : 1 ≤ k) {y : twistedGroup σ}
    (hy : (y : adjointGroup d4 K) ∈ UW K (wt (lvlHom j)) k) : y ∈ RadGe (σ := σ) j k := by
  rw [RadGe, mem_iSup_iff (S := {β : Fin (Tag.rank .G2) → ℤ | IsRoot .G2 β ∧ 0 < ht β ∧ (k : ℤ) ≤ lvl j β}) (fun β (hβ : IsRoot .G2 β ∧ 0 < ht β ∧ (k : ℤ) ≤ lvl j β) => hβ.1)]
  have h := UW_inf_le (σ := σ) (lvlHom j) (k := k) (by exact_mod_cast hk)
    ⟨hy, twistedGroup_le_twistFixed σ y.2⟩
  refine (iSup₂_le fun β hβ => ?_ : (⨆ β ∈ {β : Fin (Tag.rank .G2) → ℤ | IsRoot .G2 β ∧
    ((k : ℕ) : ℤ) ≤ lvlHom j β}, twistedRootSubgroupD4 σ β) ≤ _) h
  exact le_iSup₂_of_le (f := fun β (_ : β ∈ {β : Fin (Tag.rank .G2) → ℤ | IsRoot .G2 β ∧ 0 < ht β ∧
    (k : ℤ) ≤ lvl j β}) => twistedRootSubgroupD4 σ β) β
    ⟨hβ.1, ht_pos_of_lvl (j := j) hβ.1 (by have := hβ.2; change _ ≤ lvl j β at this; omega), hβ.2⟩ le_rfl

theorem mem_negRadGe_of_coe (j : Fin (Tag.rank .G2)) {k : ℕ} (hk : 1 ≤ k) {y : twistedGroup σ}
    (hy : (y : adjointGroup d4 K) ∈ UW K (wt (-lvlHom j)) k) : y ∈ NegRadGe (σ := σ) j k := by
  rw [NegRadGe, mem_iSup_iff (S := {β : Fin (Tag.rank .G2) → ℤ | IsRoot .G2 β ∧ ht β < 0 ∧ (k : ℤ) ≤ -lvl j β}) (fun β (hβ : IsRoot .G2 β ∧ ht β < 0 ∧ (k : ℤ) ≤ -lvl j β) => hβ.1)]
  have h := UW_inf_le (σ := σ) (-lvlHom j) (k := k) (by exact_mod_cast hk)
    ⟨hy, twistedGroup_le_twistFixed σ y.2⟩
  refine (iSup₂_le fun β hβ => ?_ : (⨆ β ∈ {β : Fin (Tag.rank .G2) → ℤ | IsRoot .G2 β ∧
    ((k : ℕ) : ℤ) ≤ (-lvlHom j) β}, twistedRootSubgroupD4 σ β) ≤ _) h
  exact le_iSup₂_of_le (f := fun β (_ : β ∈ {β : Fin (Tag.rank .G2) → ℤ | IsRoot .G2 β ∧ ht β < 0 ∧
    (k : ℤ) ≤ -lvl j β}) => twistedRootSubgroupD4 σ β) β
    ⟨hβ.1, ht_neg_of_lvl (j := j) hβ.1 (by have := hβ.2; change _ ≤ -lvl j β at this; omega), hβ.2⟩ le_rfl

end CFSG.LeanEval.Ore.TrialityD4Core.Bridge
