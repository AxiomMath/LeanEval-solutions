module

public import LeanEval.Ore.Sporadic.Co3.TsFacts

/-! # Certificate chunk for Conway group Co₃

One slice of the kernel-checked certificate used in the Ore argument for Conway group Co₃ (every element is a commutator, via class-partition / pair-covering data checked by `decide +kernel`; see the group's top-level file and BLUEPRINT.md). This file proves `base_val`, `orbitSize_idx`, `cover_img`: boolean checks of a fixed range of the generated certificate data; the split into small files keeps each kernel evaluation within memory/time limits. The file is machine generated: no hand-written mathematics.
-/

public section

namespace CFSG.LeanEval.Ore.Co3S

open CFSG.Certificates CFSG.Sporadic.Schreier.Co3 CFSG.LeanEval.Ore.Sporadic

theorem base_val (fi : Fin co3Chain.baseCount) : ((co3Chain.base.get fi : Fin 276) : ℕ) = fi.val := by
  have h : co3Chain.base.get fi = co3Chain.base.toList[fi.val]'(by simp) := by
    simp [Vector.get]
  rw [h]
  have hf : fi.val < 7 := lt_of_lt_of_eq fi.2 baseCount_eq
  simp [base_eq, Fin.ofNat]
  omega

theorem orbitSize_idx (fi : Fin co3Chain.baseCount) :
    co3Chain.orbitSize fi = NN.getD fi.val 0 := by
  have hf : fi.val < 7 := lt_of_lt_of_eq fi.2 baseCount_eq
  have h := List.getElem_of_eq co3Chain_orbitSizes (i := fi.val) (by simp)
  simp only [List.getElem_map, List.getElem_finRange] at h
  have h' : co3Chain.orbitSize fi = ([276, 275, 112, 81, 20, 18, 2] : List ℕ)[fi.val]'(by simpa using hf) := h
  rw [h']
  simp [NN, List.getD_eq_getElem?_getD, hf]

theorem cover_img (fi : Fin co3Chain.baseCount) (x : P) (hx : x ∈ co3P)
    (hfix : ∀ j < fi.val, app x j = j) :
    ∃ pr ∈ TsLit fi.val, dg pr.1 fi.val = app x fi.val := by
  have hi : fi.val < 7 := lt_of_lt_of_eq fi.2 baseCount_eq
  have hi276 : fi.val < 276 := by omega
  obtain ⟨hcard, -, hnd⟩ := tsOK_facts (tsOK_all fi.val hi)
  have hb : co3Chain.base.get fi = ⟨fi.val, hi276⟩ := Fin.ext (base_val fi)
  -- stored images are < 276 and are orbit points
  have hel : ∀ pr ∈ TsLit fi.val, ∃ τ ∈ co3Chain.levelSubgroup fi.val,
      dg pr.1 fi.val = app τ fi.val := by
    intro pr hpr
    obtain ⟨τ, hτ, h1, -, hfx⟩ := ts_elem hi pr hpr
    exact ⟨τ, (mem_level_iff fi.val (by omega) τ).2 ⟨hτ, hfx⟩, dg_pr h1 hi276⟩
  set O : Set (Fin 276) := co3Chain.orbitPoints fi with hO
  have hOorb : O = MulAction.orbit (co3Chain.levelSubgroup fi.val) (co3Chain.base.get fi) :=
    co3Chain.orbitPoints_eq_orbit fi
  have hOcard : O.ncard = NN.getD fi.val 0 := by
    rw [← orbitSize_idx fi, co3Chain.orbitSize_eq_card fi, Nat.card_coe_set_eq]
  let ℓ : List (Fin 276) := (TsLit fi.val).map fun p => Fin.ofNat 276 (dg p.1 fi.val)
  have hsub : (ℓ.toFinset : Set (Fin 276)) ⊆ O := by
    intro a ha
    simp only [Finset.mem_coe, List.mem_toFinset, ℓ, List.mem_map] at ha
    obtain ⟨pr, hpr, rfl⟩ := ha
    obtain ⟨τ, hτ, he⟩ := hel pr hpr
    rw [hOorb]
    refine ⟨⟨τ, hτ⟩, ?_⟩
    change τ (co3Chain.base.get fi) = _
    rw [hb, he]
    apply Fin.ext
    have hm := Nat.mod_eq_of_lt (τ ⟨fi.val, hi276⟩).2
    simp [app, hi276, Fin.ofNat, hm]
  have hnd' : ℓ.Nodup := by
    have : ℓ = ((TsLit fi.val).map fun p => dg p.1 fi.val).map (Fin.ofNat 276) := by
      simp [ℓ, List.map_map, Function.comp_def]
    rw [this]
    refine List.Nodup.map_on ?_ hnd
    intro a ha b hb hab
    simp only [List.mem_map] at ha hb
    obtain ⟨pr, hpr, rfl⟩ := ha
    obtain ⟨pr', hpr', rfl⟩ := hb
    obtain ⟨τ, -, he⟩ := hel pr hpr
    obtain ⟨τ', -, he'⟩ := hel pr' hpr'
    have h1 := Fin.val_eq_of_eq hab
    simp only [Fin.ofNat] at h1
    rwa [he, he', Nat.mod_eq_of_lt (app_lt τ hi276), Nat.mod_eq_of_lt (app_lt τ' hi276),
      ← he, ← he'] at h1
  have hlen : (ℓ.toFinset : Set (Fin 276)).ncard = NN.getD fi.val 0 := by
    rw [Set.ncard_coe_finset, List.toFinset_card_of_nodup hnd']
    simpa [ℓ] using hcard
  have hfin : O.Finite := Set.toFinite O
  have heq := Set.eq_of_subset_of_ncard_le hsub (by rw [hlen, hOcard]) hfin
  have hxO : (x ⟨fi.val, hi276⟩) ∈ O := by
    rw [hOorb]
    refine ⟨⟨x, (mem_level_iff fi.val (by omega) x).2 ⟨hx, hfix⟩⟩, ?_⟩
    change x (co3Chain.base.get fi) = _
    rw [hb]
  rw [← heq] at hxO
  simp only [Finset.mem_coe, List.mem_toFinset, ℓ, List.mem_map] at hxO
  obtain ⟨pr, hpr, hpx⟩ := hxO
  refine ⟨pr, hpr, ?_⟩
  obtain ⟨τ, -, he⟩ := hel pr hpr
  have h1 := Fin.val_eq_of_eq hpx
  simp only [Fin.ofNat] at h1
  rw [he, Nat.mod_eq_of_lt (app_lt τ hi276)] at h1
  rw [he, h1]
  simp [app, hi276]

end CFSG.LeanEval.Ore.Co3S
