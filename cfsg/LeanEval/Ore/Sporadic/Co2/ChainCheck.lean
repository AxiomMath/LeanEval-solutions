module

public import LeanEval.Ore.Sporadic.Co2.Search

/-!
# Checking the stabiliser-chain data

`CData` carries the base, the strong generators (as words), the Schreier-tree structure and the
resulting transversal column arrays.  `levelOK` is the kernel check; `chainFacts_of_levelOK` turns
it into `ChainFacts`.
-/

public section

namespace CFSG.LeanEval.Ore.Co2M

open CFSG.Sporadic.SmallF2 CFSG.Sporadic.SmallF2.Native Matrix

variable {D : VecData}

structure CData where
  bs : List ℕ
  gw : List (List (List ℕ))
  ge : List (List (List ℕ))
  ents : List (List (ℕ × ℕ))
  Ts : List (List (List ℕ))

/-- Transversals from the Schreier-tree data: entry `i` is `gen · T_parent` (entry 0 is the identity).
Built in reverse so that the spine is cheap. -/
@[expose] def buildL (D : VecData) (egs : List (List ℕ)) (es : List (ℕ × ℕ)) : List (List ℕ) :=
  (es.foldl (fun acc pg =>
    (if acc.length = 0 then idL D else mmL (acc.getD (acc.length - 1 - pg.1) []) (egs.getD pg.2 [])) :: acc) []).reverse

@[expose] def buildTs (D : VecData) (ge : List (List (List ℕ))) (ents : List (List (ℕ × ℕ))) :
    List (List (List ℕ)) :=
  (List.range ents.length).map fun k => buildL D (ge.getD k []) (ents.getD k [])

/-- Duplicate-free check via a bitset. -/
@[expose] def nodupB : List ℕ → ℕ → Bool
  | [], _ => true
  | y :: ys, s => !s.testBit y && nodupB ys (s ||| (1 <<< y))

theorem nodupB_sound : ∀ (l : List ℕ) (s : ℕ), nodupB l s = true →
    l.Nodup ∧ ∀ y ∈ l, s.testBit y = false := by
  intro l
  induction l with
  | nil => intro s _; simp
  | cons y ys ih =>
    intro s h
    simp only [nodupB, Bool.and_eq_true, Bool.not_eq_true'] at h
    obtain ⟨h1, h2⟩ := h
    obtain ⟨hnd, hall⟩ := ih _ h2
    refine ⟨List.nodup_cons.2 ⟨fun hy => ?_, hnd⟩, ?_⟩
    · have := hall y hy
      rw [Nat.testBit_or, Nat.testBit_shiftLeft] at this
      simp at this
    · intro z hz
      rcases List.mem_cons.1 hz with rfl | hz
      · exact h1
      · have := hall z hz
        rw [Nat.testBit_or] at this
        simpa using (Bool.or_eq_false_iff.1 this).1

@[expose] def entOK (D : VecData) (bs : List ℕ) (egs : List (List ℕ)) (Tl : List (List ℕ))
    (k i : ℕ) (pg : ℕ × ℕ) : Bool :=
  let T := Tl.getD i []
  (if i = 0 then T == idL D
   else (decide (pg.1 < i) && decide (pg.2 < egs.length) && T == mmL (Tl.getD pg.1 []) (egs.getD pg.2 []))) &&
  (List.range k).all (fun j => vm T (bs.getD j 0) == bs.getD j 0) &&
  decide (vm T (bs.getD k 0) < 2 ^ D.d)

@[expose] def levelOK (D : VecData) (cd : CData) (k : ℕ) : Bool :=
  let egs := cd.ge.getD k []
  let Tl := cd.Ts.getD k []
  let es := cd.ents.getD k []
  (egs == (cd.gw.getD k []).map (evalWL D)) &&
  (Tl.length == es.length) &&
  (List.range Tl.length).all (fun i => entOK D cd.bs egs Tl k i (es.getD i (0, 0))) &&
  nodupB (Tl.map fun T => vm T (cd.bs.getD k 0)) 0

theorem levelOK_parts {cd : CData} {k : ℕ} (h : levelOK D cd k = true) :
    (∀ i < (cd.Ts.getD k []).length, entOK D cd.bs (cd.ge.getD k [])
        (cd.Ts.getD k []) k i ((cd.ents.getD k []).getD i (0, 0)) = true) ∧
      ((cd.Ts.getD k []).map fun T => vm T (cd.bs.getD k 0)).Nodup ∧
      cd.ge.getD k [] = (cd.gw.getD k []).map (evalWL D) := by
  unfold levelOK at h
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range, beq_iff_eq] at h
  exact ⟨h.1.2, (nodupB_sound _ _ h.2).1, h.1.1.1⟩

theorem entOK_unpack {bs : List ℕ} {egs Tl : List (List ℕ)} {k i : ℕ} {pg : ℕ × ℕ}
    (h : entOK D bs egs Tl k i pg = true) :
    ((i = 0 ∧ Tl.getD i [] = idL D) ∨
      (i ≠ 0 ∧ pg.1 < i ∧ pg.2 < egs.length ∧
        Tl.getD i [] = mmL (Tl.getD pg.1 []) (egs.getD pg.2 []))) ∧
    (∀ j < k, vm (Tl.getD i []) (bs.getD j 0) = bs.getD j 0) ∧
    vm (Tl.getD i []) (bs.getD k 0) < 2 ^ D.d := by
  unfold entOK at h
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range, decide_eq_true_eq,
    beq_iff_eq] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  refine ⟨?_, h2, h3⟩
  by_cases hi : i = 0
  · left; subst hi; simpa using h1
  · right
    simp only [hi, if_false, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h1
    exact ⟨hi, h1.1.1, h1.1.2, h1.2⟩

theorem levelOK_entries (hB : BaseFacts D) {cd : CData} {k : ℕ} (h : levelOK D cd k = true) :
    ∀ i < (cd.Ts.getD k []).length, ∃ t : J D,
      RepL D ((cd.Ts.getD k []).getD i []) t ∧
      (∀ j < k, vm ((cd.Ts.getD k []).getD i []) (cd.bs.getD j 0) = cd.bs.getD j 0) ∧
      vm ((cd.Ts.getD k []).getD i []) (cd.bs.getD k 0) < 2 ^ D.d := by
  obtain ⟨hall, -, hge⟩ := levelOK_parts h
  have hegs : ∀ E ∈ cd.ge.getD k [], GenL D E := by
    intro E hE
    rw [hge] at hE
    obtain ⟨w, -, rfl⟩ := List.mem_map.1 hE
    exact genL_evalWL hB w
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    intro hi
    obtain ⟨hcase, hfix, hbd⟩ := entOK_unpack (hall i hi)
    refine ?_
    rcases hcase with ⟨rfl, hT⟩ | ⟨hne, hp, hg, hT⟩
    · exact ⟨1, by rw [hT]; exact repL_one, hfix, hbd⟩
    · obtain ⟨tp, htp, -, -⟩ := ih _ hp (by omega)
      have hmem : (cd.ge.getD k []).getD
          (((cd.ents.getD k []).getD i (0, 0)).2) [] ∈ cd.ge.getD k [] := by
        rw [List.getD_eq_getElem _ _ hg]
        exact List.getElem_mem hg
      obtain ⟨tg, htg⟩ := hegs _ hmem
      exact ⟨tg * tp, by rw [hT]; exact htg.mul htp, hfix, hbd⟩


theorem levelOK_vecNodup (hB : BaseFacts D) {cd : CData} {k : ℕ} (h : levelOK D cd k = true) :
    ((cd.Ts.getD k []).map fun T => toVecD D.d (vm T (cd.bs.getD k 0))).Nodup := by
  obtain ⟨-, hnd, -⟩ := levelOK_parts h
  have hbd : ∀ x ∈ (cd.Ts.getD k []).map (fun T => vm T (cd.bs.getD k 0)), x < 2 ^ D.d := by
    intro x hx
    obtain ⟨T, hT, rfl⟩ := List.mem_map.1 hx
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hT
    obtain ⟨_, -, -, hb⟩ := levelOK_entries hB h i hi
    rw [List.getD_eq_getElem _ _ hi] at hb
    exact hb
  have := List.Nodup.map_on (f := toVecD D.d)
    (fun x hx y hy e => toVecD_injective (hbd x hx) (hbd y hy) e) hnd
  rw [List.map_map] at this
  exact this

open Classical in
theorem chainFacts_of_levelOK (hB : BaseFacts D) (cd : CData) (m : ℕ)
    (hm : ∀ k < m, levelOK D cd k = true)
    (hcard : Nat.card (J D) ≤ ∏ k ∈ Finset.range m, (cd.Ts.getD k []).length) :
    ChainFacts D cd.bs cd.Ts m := by
  set Y : ℕ → Finset (Fin D.d → ZMod 2) := fun k =>
    ((cd.Ts.getD k []).map fun T => toVecD D.d (vm T (cd.bs.getD k 0))).toFinset with hY
  -- element data
  have hel : ∀ k < m, ∀ i < (cd.Ts.getD k []).length, ∃ t : J D,
      RepL D ((cd.Ts.getD k []).getD i []) t ∧ t ∈ Chain.L (bvec D cd.bs) k ∧
        t • bvec D cd.bs k = toVecD D.d (vm ((cd.Ts.getD k []).getD i []) (cd.bs.getD k 0)) := by
    intro k hk i hi
    obtain ⟨t, ht, hfix, -⟩ := levelOK_entries hB (hm k hk) i hi
    refine ⟨t, ht, Chain.mem_L.2 fun j hj => ?_, ?_⟩
    · simp only [bvec]
      rw [ht.act, hfix j hj]
    · simp only [bvec]
      rw [ht.act]
  have hcardY : ∀ k < m, (Y k).card = (cd.Ts.getD k []).length := by
    intro k hk
    obtain ⟨hall, hnd, -⟩ := levelOK_parts (hm k hk)
    simp only [hY]
    rw [List.toFinset_card_of_nodup, List.length_map]
    have hbd : ∀ x ∈ (cd.Ts.getD k []).map (fun T => vm T (cd.bs.getD k 0)), x < 2 ^ D.d := by
      intro x hx
      obtain ⟨T, hT, rfl⟩ := List.mem_map.1 hx
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hT
      obtain ⟨_, -, -, hb⟩ := levelOK_entries hB (hm k hk) i hi
      rw [List.getD_eq_getElem _ _ hi] at hb
      exact hb
    have := List.Nodup.map_on (f := toVecD D.d)
      (fun x hx y hy e => toVecD_injective (hbd x hx) (hbd y hy) e) hnd
    rw [List.map_map] at this
    exact this
  have hYw : ∀ k < m, ∀ y ∈ Y k, ∃ g : J D, g ∈ Chain.L (bvec D cd.bs) k ∧ g • bvec D cd.bs k = y := by
    intro k hk y hy
    simp only [hY, List.mem_toFinset, List.mem_map] at hy
    obtain ⟨T, hT, rfl⟩ := hy
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hT
    obtain ⟨t, -, htL, htk⟩ := hel k hk i hi
    rw [List.getD_eq_getElem _ _ hi] at htk
    exact ⟨t, htL, htk⟩
  have hc : Nat.card (J D) ≤ ∏ k ∈ Finset.range m, (Y k).card := by
    refine hcard.trans (le_of_eq (Finset.prod_congr rfl fun k hk => ?_))
    exact (hcardY k (Finset.mem_range.1 hk)).symm
  obtain ⟨hcov, hbase⟩ := Chain.chain_exact (bvec D cd.bs) m Y hYw hc
  refine ⟨hB.d_lt.le.trans (by norm_num), fun k hk g hg => ?_, hbase⟩
  have hy := hcov k hk g hg
  simp only [hY, List.mem_toFinset, List.mem_map] at hy
  obtain ⟨T, hT, hTy⟩ := hy
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hT
  obtain ⟨t, ht, htL, htk⟩ := hel k hk i hi
  rw [List.getD_eq_getElem _ _ hi] at ht htk
  refine ⟨_, hT, t, ht, htL, ?_⟩
  rw [htk]; exact hTy

end CFSG.LeanEval.Ore.Co2M
