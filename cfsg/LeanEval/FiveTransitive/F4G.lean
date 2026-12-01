module

public import LeanEval.FiveTransitive.F4F
public import LeanEval.FiveTransitive.HRc9

public section

namespace CFSG.Applications.LeanEval.FiveTransitive

open CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley CFSG.LieType.Chevalley.RootOps
  CFSG.LieType.Chevalley.ExceptionalCover
open scoped commutatorElement

namespace F4C

variable {F : Type} [Field F] [CharP F 2]

theorem nP_f4D2 : (f4D2 F).nP = 4 := by
  classical
  unfold HRc.nP
  have : (Finset.univ.filter fun i : Fin 6 => (f4D2 F).ε i ≠ 0) = Finset.univ.filter fun i : Fin 6 => i.val < 4 := by
    ext i
    simp [f4D2, mkD]
  rw [this]
  decide

theorem nP_f4D1 : (f4D1 F).nP = 8 := by
  classical
  unfold HRc.nP
  have : (Finset.univ.filter fun i : Fin 14 => (f4D1 F).ε i ≠ 0) = Finset.univ.filter fun i : Fin 14 => i.val < 8 := by
    ext i
    simp [f4D1, mkD]
  rw [this]
  decide

theorem pos2_mem_Lpos : ∀ i, pos2 i ∈ Lpos := by decide +kernel

theorem hx2 (i : Fin 6) (c : Multiplicative F) : (f4D2 F).x i c ∈ L1 F := by
  have := pinF_mem_L1 (F := F) (pos2_mem_Lpos i) (Multiplicative.toAdd c)
  simpa [f4D2, mkD] using this

theorem hz2 (c : Multiplicative F) : (f4D2 F).z c ∈ L1 F := by
  have := pinF_mem_L1 (F := F) (p := 40) (by decide) (Multiplicative.toAdd c)
  simpa [f4D2, mkD] using this

/-- The level-2 radical inside the Levi `B3`. -/
noncomputable def D2 (F : Type) [Field F] [CharP F 2] : HRc ↥(L1 F) F (Fin 6) :=
  (f4D2 F).restrict (L1 F) hx2 hz2

/-- Torus element of the Levi scaling the root group `1220` by `lam`. -/
noncomputable def kT2 (lam : Fˣ) : ↥(L1 F) :=
  ⟨torK (Pi.mulSingle (sidx 1) lam), torK_single_mem (⟨1, by norm_num⟩ : Fin 3) lam⟩

theorem rootChar_Z2 (lam : Fˣ) : (rootChar F (rp 40) (Pi.mulSingle (sidx 1) lam) : F) = lam := by
  rw [rootChar_single, cartan_Z2]
  simp

theorem kT2_mem_Dgrp (lam : Fˣ) [Fintype F] : kT2 (F := F) lam ∈ (D2 F).Dgrp := by
  refine (D2 F).mem_Dgrp_of _ (fun i c => ?_) (fun c => ?_)
  ·
    rw [D2, HRc.mem_restrict_E]
    have h := torK_conj (F := F) (Pi.mulSingle (sidx 1) lam)
      (rp_root_pos (pos2_bounds i).1 (pos2_bounds i).2).1 c
    change torK (Pi.mulSingle (sidx 1) lam) * pinF F (rp (pos2 i)) (Multiplicative.ofAdd c) *
      (torK (Pi.mulSingle (sidx 1) lam))⁻¹ ∈ _
    rw [h]
    exact (f4D2 F).X_mem_E i _
  ·
    rw [D2, HRc.mem_restrict_Z]
    have h := torK_conj (F := F) (Pi.mulSingle (sidx 1) lam)
      (rp_root_pos (by norm_num : 24 ≤ 40) (by norm_num)).1 c
    change torK (Pi.mulSingle (sidx 1) lam) * pinF F (rp 40) (Multiplicative.ofAdd c) *
      (torK (Pi.mulSingle (sidx 1) lam))⁻¹ ∈ _
    rw [h]
    exact (f4D2 F).Zc_mem_Z _

theorem hlam2 [Fintype F] (lam : Fˣ) : ∃ k ∈ (D2 F).Dgrp, ∀ c : F,
    k * (D2 F).Zc c * k⁻¹ = (D2 F).Zc ((lam : F) * c) := by
  refine ⟨kT2 lam, kT2_mem_Dgrp lam, fun c => ?_⟩
  apply (L1 F).subtype_injective
  have h := torK_conj (F := F) (Pi.mulSingle (sidx 1) lam)
    (rp_root_pos (by norm_num : 24 ≤ 40) (by norm_num)).1 c
  rw [rootChar_Z2] at h
  exact h

theorem hnc2 [Fintype F] (M : Subgroup ↥(L1 F)) [hM : M.Normal] (hZ : (D2 F).Z ≤ M) : M = ⊤ := by
  have key : L1 F ≤ M.map (L1 F).subtype := by
    refine L1_le_of_normal _ (fun g hg m hm => ?_) (fun c => ?_)
    · obtain ⟨m0, hm0, rfl⟩ := hm
      refine ⟨⟨g, hg⟩ * m0 * ⟨g, hg⟩⁻¹, hM.conj_mem _ hm0 _, ?_⟩
      rfl
    · exact ⟨(D2 F).Zc c, hZ ((D2 F).Zc_mem_Z c), rfl⟩
  rw [eq_top_iff]
  intro g _
  obtain ⟨g0, hg0, h⟩ := key g.2
  have : g0 = g := Subtype.ext h
  rw [← this]; exact hg0

theorem L1_index_ge [Fintype F] (N : Subgroup (adjointGroup Tag.F4 F)) (hN : N ≤ L1 F)
    (hne : N ≠ L1 F) : Fintype.card F * Fintype.card F ^ 2 ≤ N.relIndex (L1 F) := by
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  haveI : Finite ↥(L1 F) := inferInstance
  have hN' : N.subgroupOf (L1 F) ≠ ⊤ := by
    intro h
    apply hne
    refine le_antisymm hN ?_
    intro g hg
    have : (⟨g, hg⟩ : ↥(L1 F)) ∈ N.subgroupOf (L1 F) := by rw [h]; trivial
    exact this
  have hcard : Nat.card (D2 F).E = Fintype.card F ^ (Fintype.card (Fin 6) + 1) := by
    rw [D2, HRc.restrict_card_E, card_E2]; simp
  have key := (D2 F).index_bound (p := 2) (D2 F).Dgrp hcard (fun d hd => hd.1) (fun d hd => hd.2.1)
    (fun d hd => hd.2.2)
    ((D2 F).hconj_of_scaling _ hlam2) (fun M hM hZ => hnc2 M hZ) _ hN'
  have hn : (D2 F).nP = 4 := nP_f4D2
  rw [hn] at key
  exact key

end F4C

end CFSG.Applications.LeanEval.FiveTransitive
