module

public import LeanEval.Ore.Sporadic.HS.Tree
public import LeanEval.Ore.Sporadic.HS.Card
public import LeanEval.Ore.Sporadic.HS.DataT0
public import LeanEval.Ore.Sporadic.HS.DataT1
public import LeanEval.Ore.Sporadic.HS.DataT2
public import LeanEval.Ore.Sporadic.Class.Chain
public import LeanEval.Ore.Sporadic.Class.Mask

/-!
# HS: the stabiliser chain `J hsData ≥ Stab b₀ ≥ Stab (b₀,b₁) ≥ 1` as `ChainData`
-/

public section

namespace CFSG.LeanEval.Ore.HS

open CFSG.Sporadic.SmallF2 CFSG.Sporadic.SmallF2.Native Matrix CFSG.LeanEval.Ore.Class

@[expose] def ELS : ℕ → List TE
  | 0 => ELS0
  | 1 => ELS1
  | 2 => ELS2
  | _ => []

open Classical in
noncomputable def eltTE (e : TE) : G0 := if h : ValidTE e then h.choose else 1

theorem eltTE_spec {e : TE} (h : ValidTE e) : Act (eltTE e) e.F ∧ Act (eltTE e)⁻¹ e.I := by
  unfold eltTE
  rw [dif_pos h]
  exact h.choose_spec

/-- The kernel checks the chain needs. -/
structure ChainChecks : Prop where
  valid : ∀ j < 3, ∀ e ∈ ELS j, ValidTE e
  fix : ∀ j < 3, ∀ e ∈ ELS j, ∀ i < j, ev e.F i = i
  nodup : ∀ j < 3, maskGo 0 ((ELS j).map fun e => ev e.F j) = true
  len : (ELS 0).length * (ELS 1).length * (ELS 2).length = 44352000

noncomputable instance : Fintype G0 := Fintype.ofFinite _

theorem chain_data (hC : ChainChecks) : ∃ C : ChainData G0 TE, C.m = 3 ∧ C.T = ELS ∧
    C.elt = eltTE ∧ (∀ j, C.L j = chainL PV j) := by
  have hnd : ∀ j < 3, ((ELS j).map fun e => ev e.F j).Nodup := fun j hj =>
    nodup_of_maskGo (hC.nodup j hj)
  have himg : ∀ j < 3, ∀ e ∈ ELS j, eltTE e • PV j = PV (ev e.F j) ∧ ev e.F j < 1100 := by
    intro j hj e he
    obtain ⟨h1, -⟩ := eltTE_spec (hC.valid j hj e he)
    have := h1 j (by omega)
    exact ⟨this.2, this.1⟩
  have hinjE : ∀ j < 3, ∀ e ∈ ELS j, ∀ e' ∈ ELS j, eltTE e = eltTE e' → e = e' := by
    intro j hj e he e' he' h
    apply List.inj_on_of_nodup_map (hnd j hj) he he'
    have h1 := (himg j hj e he)
    have h2 := (himg j hj e' he')
    rw [h] at h1
    exact PV_inj ptsOK_true h1.2 h2.2 (h1.1.symm.trans h2.1)
  set ts : ℕ → Finset G0 := fun j => ((ELS j).map eltTE).toFinset with hts
  have hnd2 : ∀ j < 3, ((ELS j).map eltTE).Nodup := by
    intro j hj
    refine List.Nodup.map_on (fun e he e' he' h => hinjE j hj e he e' he' h) ?_
    exact List.Nodup.of_map _ (hnd j hj)
  have hcardts : ∀ j < 3, (ts j).card = (ELS j).length := by
    intro j hj
    rw [hts]
    simp only
    rw [List.toFinset_card_of_nodup (hnd2 j hj), List.length_map]
  have hmem : ∀ j < 3, ∀ t ∈ ts j, t ∈ chainL (G := G0) PV j := by
    intro j hj t ht
    simp only [hts, List.mem_toFinset, List.mem_map] at ht
    obtain ⟨e, he, rfl⟩ := ht
    rw [mem_chainL]
    intro i hi
    obtain ⟨h1, -⟩ := eltTE_spec (hC.valid j hj e he)
    have := (h1 i (by omega)).2
    rw [this, hC.fix j hj e he i hi]
  have hinj : ∀ j < 3, Set.InjOn (fun t => t • PV j) (ts j : Set G0) := by
    intro j hj t ht t' ht' h
    simp only [hts, Finset.mem_coe, List.mem_toFinset, List.mem_map] at ht ht'
    obtain ⟨e, he, rfl⟩ := ht
    obtain ⟨e', he', rfl⟩ := ht'
    simp only at h
    have h1 := himg j hj e he
    have h2 := himg j hj e' he'
    rw [h1.1, h2.1] at h
    have := PV_inj ptsOK_true h1.2 h2.2 h
    have := List.inj_on_of_nodup_map (hnd j hj) he he' this
    rw [this]
  have hcard : Nat.card G0 = ∏ j ∈ Finset.range 3, (ts j).card := by
    rw [Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_zero,
      hcardts 0 (by omega), hcardts 1 (by omega), hcardts 2 (by omega), card_G0, ← hC.len]
    ring
  obtain ⟨hlast, hcov⟩ := chain_complete (G := G0) PV 3 ts hmem hinj hcard
  refine ⟨⟨3, chainL PV, eltTE, ELS, ?_, ?_, hlast⟩, rfl, rfl, rfl, fun _ => rfl⟩
  · intro j hj e he
    exact hmem j hj _ (by simp only [hts, List.mem_toFinset, List.mem_map]; exact ⟨e, he, rfl⟩)
  · intro j hj h hh
    obtain ⟨t, ht, hth⟩ := hcov j hj h hh
    simp only [hts, List.mem_toFinset, List.mem_map] at ht
    obtain ⟨e, he, rfl⟩ := ht
    exact ⟨e, he, hth⟩

end CFSG.LeanEval.Ore.HS
