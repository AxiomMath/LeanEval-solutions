module

public import LeanEval.Ore.Sporadic.Fi24Big.Determ

/-!
# Fi24' × CertKitBig: the three determination consequences

`cset2_le_one` (levels `≥ 2` trivial), `not_live_mismatch` (the closure replay breaks a label),
`not_live_sift` (the determined base images fail the sift).
-/

public noncomputable section

namespace CFSG.LeanEval.Ore.Fi24S

open Equiv CFSG.LeanEval.Ore.CertKitBig Fi24Tables

attribute [-instance] instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

/-- the closure points of `{0, r}` -/
@[expose] def clos (cs : List PA) (ders : List (ℕ × ℕ × ℕ)) (r : ℕ) : List ℕ :=
  slpEval (fun x => (pathR fi24_checks).ev cs x) thirdC [0, r] ders

theorem cset2_le_one {cs : List PA} (hv : (pathR fi24_checks).Valid cs) (ders : List (ℕ × ℕ × ℕ))
    (sel : List ℕ) (hQ : List (List ℕ))
    (hok : wordsOK hQ (sel.map fun k => (clos cs ders 1).getD k 0) = true)
    (hu2 : uniqOK hQ (sel.map fun k => (clos cs ders 1).getD k 0) 2 2 = true)
    (hu3 : uniqOK hQ (sel.map fun k => (clos cs ders 1).getD k 0) 3 3 = true)
    (hu4 : uniqOK hQ (sel.map fun k => (clos cs ders 1).getD k 0) 4 4 = true)
    (hu5 : uniqOK hQ (sel.map fun k => (clos cs ders 1).getD k 0) 5 5 = true) :
    (Cset (GpR fi24T.π) ((pathR fi24_checks).perm cs) 2).card ≤ 1 := by
  classical
  refine Finset.card_le_one.2 fun a ha b hb => ?_
  have key : ∀ y ∈ Cset (GpR fi24T.π) ((pathR fi24_checks).perm cs) 2, y = 1 := by
    intro y hy
    rw [mem_Cset] at hy
    obtain ⟨hyG, hyc, hyfix⟩ := hy
    have hy0 : app y 0 = 0 := hyfix 0 (by norm_num)
    have hy1 : app y 1 = 1 := hyfix 1 (by norm_num)
    have hD : ∀ c, 2 ≤ c → c < 6 → uniqOK hQ (sel.map fun k => (clos cs ders 1).getD k 0) c c = true →
        app y c = c := by
      intro c _ hc6 hu
      exact det_img hv hyG hyc hy0 hy1 ders sel hQ (b := c) (c := c) (by omega) (by omega) hok hu
    exact (chain fi24_checks).2.1 y hyG (fun j hj => by
      interval_cases j
      · exact hy0
      · exact hy1
      · exact hD 2 le_rfl (by norm_num) hu2
      · exact hD 3 (by norm_num) (by norm_num) hu3
      · exact hD 4 (by norm_num) (by norm_num) hu4
      · exact hD 5 (by norm_num) (by norm_num) hu5)
  rw [key a ha, key b hb]

theorem not_live_mismatch {cs : List PA} (hv : (pathR fi24_checks).Valid cs) (ders : List (ℕ × ℕ × ℕ))
    {r : ℕ} (i j : ℕ)
    (hmis : (fi24T.labC ((clos cs ders r).getD i 0) ((clos cs ders r).getD j 0) !=
      fi24T.labC ((clos cs ders 1).getD i 0) ((clos cs ders 1).getD j 0)) = true) :
    ¬ Live (GpR fi24T.π) ((pathR fi24_checks).perm cs) 1 r := by
  rintro ⟨y, hy, hyr⟩
  rw [mem_Cset] at hy
  obtain ⟨hyG, hyc, hyfix⟩ := hy
  have hy0 : app y 0 = 0 := hyfix 0 (by norm_num)
  obtain ⟨hlt, hmap⟩ := det_map hv hyG hyc hy0 ders
  rw [hyr] at hmap
  have hlt' : ∀ k, (clos cs ders 1).getD k 0 < 306936 := by
    intro k
    by_cases hk : k < (clos cs ders 1).length
    · rw [List.getD_eq_getElem _ _ hk]; exact hlt _ (List.getElem_mem hk)
    · rw [List.getD_eq_default _ _ (by omega)]; norm_num
  have e : ∀ k, (clos cs ders r).getD k 0 = app y ((clos cs ders 1).getD k 0) := by
    intro k
    show (slpEval _ thirdC [0, r] ders).getD k 0 = _
    rw [hmap, getD_map_zero _ hy0]
    rfl
  rw [e i, e j, Fi24Tables.labC_inv fi24_checks y hyG _ _ (hlt' i) (hlt' j)] at hmis
  simp at hmis

theorem not_live_sift {cs : List PA} (hv : (pathR fi24_checks).Valid cs) (ders : List (ℕ × ℕ × ℕ))
    {r : ℕ} (hr : r < 306936) (sel : List ℕ) (hQ : List (List ℕ)) (c2 c3 c4 c5 : ℕ)
    (hc2 : c2 < 306936) (hc3 : c3 < 306936) (hc4 : c4 < 306936) (hc5 : c5 < 306936)
    (hok : wordsOK hQ (sel.map fun k => (clos cs ders r).getD k 0) = true)
    (hu2 : uniqOK hQ (sel.map fun k => (clos cs ders 1).getD k 0) 2 c2 = true)
    (hu3 : uniqOK hQ (sel.map fun k => (clos cs ders 1).getD k 0) 3 c3 = true)
    (hu4 : uniqOK hQ (sel.map fun k => (clos cs ders 1).getD k 0) 4 c4 = true)
    (hu5 : uniqOK hQ (sel.map fun k => (clos cs ders 1).getD k 0) 5 c5 = true)
    {ρ : List PA} (hρ : (pathR fi24_checks).Valid ρ)
    (hρc : ∀ j < 5, (pathR fi24_checks).ev ρ j = [0, r, c2, c3, c4, c5].getD j 0)
    (hno : ∀ k < (pathR fi24_checks).cnt 5,
      (pathR fi24_checks).ev ρ ((pathR fi24_checks).tev 5 k 5) ≠ c5) :
    ¬ Live (GpR fi24T.π) ((pathR fi24_checks).perm cs) 1 r := by
  rintro ⟨y, hy, hyr⟩
  rw [mem_Cset] at hy
  obtain ⟨hyG, hyc, hyfix⟩ := hy
  have hy0 : app y 0 = 0 := hyfix 0 (by norm_num)
  refine no_elt_of_sift hρ (fun j => [0, r, c2, c3, c4, c5].getD j 0) hρc
    (fun k hk => by simpa using hno k hk) ⟨y, hyG, fun j hj => ?_⟩
  have hD : ∀ b c, b < 6 → c < 306936 →
      uniqOK hQ (sel.map fun k => (clos cs ders 1).getD k 0) b c = true → app y b = c :=
    fun b c hb hc hu => det_img hv hyG hyc hy0 hyr ders sel hQ (b := b) (c := c) (by omega) hc hok hu
  interval_cases j
  · simpa using hy0
  · simpa using hyr
  · simpa using hD 2 c2 (by norm_num) hc2 hu2
  · simpa using hD 3 c3 (by norm_num) hc3 hu3
  · simpa using hD 4 c4 (by norm_num) hc4 hu4
  · simpa using hD 5 c5 (by norm_num) hc5 hu5

end CFSG.LeanEval.Ore.Fi24S
