module

public import LeanEval.Ore.Sporadic.Fi24Big.ThirdFinal
public import LeanEval.Ore.Sporadic.Fi24Big.RefWords
public import LeanEval.Ore.Sporadic.Fi24Big.Orb24N

/-!
# Fi24' × CertKitBig: determination of centraliser elements by closures

An element `y` of `GpR` commuting with `τ` and fixing `0` commutes with the closure operations
`x ↦ τ x` and `thirdC`, so it maps the closure of `{0, 1}` (computed by a straight-line program) to
the closure of `{0, y 1}`; the label profile against these points then pins down `y` on the base.
-/

public noncomputable section

namespace CFSG.LeanEval.Ore.Fi24S

open Equiv CFSG.LeanEval.Ore.CertKitBig Fi24Tables

attribute [-instance] instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

/-- a straight-line step: `(1, i, _)` applies `f1` to point `i`; `(2, i, j)` applies `f2` to points `i, j` -/
@[expose] def slpStep (f1 : ℕ → ℕ) (f2 : ℕ → ℕ → ℕ) (L : List ℕ) (d : ℕ × ℕ × ℕ) : List ℕ :=
  L ++ [if d.1 = 1 then f1 (L.getD d.2.1 0) else f2 (L.getD d.2.1 0) (L.getD d.2.2 0)]

@[expose] def slpEval (f1 : ℕ → ℕ) (f2 : ℕ → ℕ → ℕ) (seeds : List ℕ) (ders : List (ℕ × ℕ × ℕ)) :
    List ℕ := ders.foldl (slpStep f1 f2) seeds

theorem slpEval_map {f1 : ℕ → ℕ} {f2 : ℕ → ℕ → ℕ} {y : ℕ → ℕ} (hy0 : y 0 = 0)
    (hN1 : ∀ x < 306936, f1 x < 306936) (hN2 : ∀ p q, p < 306936 → q < 306936 → f2 p q < 306936)
    (h1 : ∀ x < 306936, y (f1 x) = f1 (y x))
    (h2 : ∀ p q, p < 306936 → q < 306936 → y (f2 p q) = f2 (y p) (y q))
    (hyN : ∀ x < 306936, y x < 306936) :
    ∀ (ders : List (ℕ × ℕ × ℕ)) (seeds : List ℕ), (∀ x ∈ seeds, x < 306936) →
      (∀ x ∈ slpEval f1 f2 seeds ders, x < 306936) ∧
      slpEval f1 f2 (seeds.map y) ders = (slpEval f1 f2 seeds ders).map y := by
  intro ders
  induction ders with
  | nil => intro seeds hs; exact ⟨hs, rfl⟩
  | cons d ders ih =>
    intro seeds hs
    have hstep : (∀ x ∈ slpStep f1 f2 seeds d, x < 306936) ∧
        slpStep f1 f2 (seeds.map y) d = (slpStep f1 f2 seeds d).map y := by
      have hg : ∀ i, seeds.getD i 0 < 306936 := by
        intro i
        by_cases hi : i < seeds.length
        · rw [List.getD_eq_getElem _ _ hi]; exact hs _ (List.getElem_mem hi)
        · rw [List.getD_eq_default _ _ (by omega)]; norm_num
      have hm : ∀ i, (seeds.map y).getD i 0 = y (seeds.getD i 0) := by
        intro i
        by_cases hi : i < seeds.length
        · rw [List.getD_eq_getElem _ _ (by simpa using hi), List.getD_eq_getElem _ _ hi]
          simp
        · rw [List.getD_eq_default _ _ (by simpa using (by omega : seeds.length ≤ i)),
            List.getD_eq_default _ _ (by omega), hy0]
      unfold slpStep
      refine ⟨?_, ?_⟩
      · intro x hx
        rcases List.mem_append.1 hx with hx | hx
        · exact hs x hx
        · rw [List.mem_singleton] at hx
          subst hx
          split_ifs
          · exact hN1 _ (hg _)
          · exact hN2 _ _ (hg _) (hg _)
      · rw [List.map_append, List.map_singleton, hm, hm]
        congr 2
        split_ifs
        · exact (h1 _ (hg _)).symm
        · exact (h2 _ _ (hg _) (hg _)).symm
    have := ih (slpStep f1 f2 seeds d) hstep.1
    refine ⟨this.1, ?_⟩
    show slpEval f1 f2 (slpStep f1 f2 (seeds.map y) d) ders = _
    rw [hstep.2]
    exact this.2

/-- **sift failure**: no element of `GpR` has the base images `c`, if some `ρ` agrees with `c` below
level `5` and no point of the level-`5` orbit maps to `c 5` under `ρ` -/
theorem no_elt_of_sift {ρ : List PA} (hρ : (pathR fi24_checks).Valid ρ) (c : ℕ → ℕ)
    (hc : ∀ j < 5, (pathR fi24_checks).ev ρ j = c j)
    (hno : ∀ k < (pathR fi24_checks).cnt 5, (pathR fi24_checks).ev ρ ((pathR fi24_checks).tev 5 k 5) ≠ c 5) :
    ¬ ∃ y ∈ GpR fi24T.π, ∀ j < 6, app y j = c j := by
  rintro ⟨y, hy, hyc⟩
  set P := pathR fi24_checks with hP
  have hρG : P.perm ρ ∈ GpR fi24T.π := P.perm_mem ρ hρ
  have hxG : (P.perm ρ)⁻¹ * y ∈ GpR fi24T.π := (GpR fi24T.π).mul_mem ((GpR fi24T.π).inv_mem hρG) hy
  have hev : ∀ p < 306936, P.ev ρ p = app (P.perm ρ) p := fun p hp => P.ev_eq ρ hρ p hp
  have hρinv : ∀ p, app (P.perm ρ)⁻¹ (app (P.perm ρ) p) = p := fun p => app_inv_app _ p
  have hfix : ∀ j < 5, app ((P.perm ρ)⁻¹ * y) j = j := by
    intro j hj
    rw [app_mul, hyc j (by omega), ← hc j hj, hev j (by omega), app_inv_app]
  obtain ⟨k, hk, -, hk5⟩ := (chain fi24_checks).1 5 (by norm_num) _ hxG hfix
  apply hno k hk
  have h5 : P.tev 5 k 5 = app (P.perm ρ)⁻¹ (c 5) := by
    rw [P.tev_eq 5 (by norm_num) k hk 5 (by norm_num)]
    show app (fi24T.tree.tau (GpR fi24T.π) 5 k) 5 = _
    rw [hk5, app_mul, hyc 5 (by norm_num)]
  have hlt : P.tev 5 k 5 < 306936 := by
    rw [P.tev_eq 5 (by norm_num) k hk 5 (by norm_num)]; exact app_lt _ (by norm_num)
  rw [hev _ hlt, h5, app_app_inv]

/-- **profile uniqueness**: if `y ∈ GpR` maps `Pts` to `Pts'` and the only point whose labels against `Pts'`
match the labels of `b` against `Pts` is `c`, then `y b = c`. -/
theorem img_of_profile {y : P 306936} (hy : y ∈ GpR fi24T.π) {Pts Pts' : List ℕ}
    (hP : ∀ x ∈ Pts, x < 306936) (hmap : Pts.map (app y) = Pts') {hQ : List (List ℕ)}
    (hlen : hQ.length = Pts'.length) (hw : ∀ k < Pts'.length, WGood (hQ.getD k []) (Pts'.getD k 0))
    {b c : ℕ} (hb : b < 306936) (hc : c < 306936)
    (huniq : andRows hQ (Pts.map (fun p => fi24T.labC b p)) = 2 ^ piF c) :
    app y b = c := by
  have hq : app y b < 306936 := app_lt y hb
  have hl : ∀ k < hQ.length, ∀ l ∈ hQ.getD k [], l < 26 := fun k hk => (hw k (hlen ▸ hk)).1
  have hbit : (andRows hQ (Pts.map (fun p => fi24T.labC b p))).testBit (piF (app y b)) = true := by
    rw [andRows_bit hl (piF_lt hq)]
    simp only [List.all_eq_true, List.mem_range, decide_eq_true_eq]
    intro k hk
    have hk' : k < Pts.length := by rw [← hmap, List.length_map] at hlen; omega
    have hk'' : k < Pts'.length := by rw [← hmap]; simpa using hk'
    rw [(hw k hk'').2, ← hmap, getD_map_app _ _ hk', getD_map_app _ _ hk']
    have hpk : Pts.getD k 0 < 306936 := hP _ (getD_lt Pts hk')
    rw [← labC_piF hq (app_lt y hpk), Fi24Tables.labC_inv fi24_checks y hy b _ hb hpk]
  rw [huniq, Nat.testBit_two_pow] at hbit
  have h := of_decide_eq_true hbit
  have h2 : app y b = c := by
    have := congrArg piF h
    rw [piF_invol, piF_invol] at this
    exact this.symm
  exact h2

@[expose] def wordsOK (hQ : List (List ℕ)) (Pts : List ℕ) : Bool :=
  (hQ.length == Pts.length) && (List.range Pts.length).all fun k =>
    (hQ.getD k []).all (fun l => decide (l < 26)) && (evW (hQ.getD k []) 0 == piF (Pts.getD k 0))

theorem wordsOK_sound {hQ : List (List ℕ)} {Pts : List ℕ} (h : wordsOK hQ Pts = true) :
    hQ.length = Pts.length ∧ ∀ k < Pts.length, WGood (hQ.getD k []) (Pts.getD k 0) := by
  unfold wordsOK at h
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range, decide_eq_true_eq] at h
  refine ⟨h.1, fun k hk => ?_⟩
  obtain ⟨h1, h2⟩ := h.2 k hk
  exact ⟨fun l hl => h1 l hl, h2⟩

@[expose] def uniqOK (hQ : List (List ℕ)) (Pts : List ℕ) (b c : ℕ) : Bool :=
  andRows hQ (Pts.map (fun p => fi24T.labC b p)) == 2 ^ piF c

theorem getD_map_zero (f : ℕ → ℕ) (hf : f 0 = 0) (L : List ℕ) (k : ℕ) :
    (L.map f).getD k 0 = f (L.getD k 0) := by
  by_cases hk : k < L.length
  · exact getD_map_app f L hk
  · rw [List.getD_eq_default _ _ (by simpa using (by omega : L.length ≤ k)),
      List.getD_eq_default _ _ (by omega), hf]

/-- the closure of `{0, 1}` is mapped to the closure of `{0, y 1}` -/
theorem det_map {cs : List PA} (hv : (pathR fi24_checks).Valid cs) {y : P 306936}
    (hyG : y ∈ GpR fi24T.π) (hyc : y * (pathR fi24_checks).perm cs = (pathR fi24_checks).perm cs * y)
    (hy0 : app y 0 = 0) (ders : List (ℕ × ℕ × ℕ)) :
    (∀ x ∈ slpEval (fun x => (pathR fi24_checks).ev cs x) thirdC [0, 1] ders, x < 306936) ∧
    slpEval (fun x => (pathR fi24_checks).ev cs x) thirdC [0, app y 1] ders =
      (slpEval (fun x => (pathR fi24_checks).ev cs x) thirdC [0, 1] ders).map (app y) := by
  have hev : ∀ x < 306936, (pathR fi24_checks).ev cs x = app ((pathR fi24_checks).perm cs) x :=
    fun x hx => (pathR fi24_checks).ev_eq cs hv x hx
  have h := slpEval_map (f1 := fun x => (pathR fi24_checks).ev cs x) (f2 := thirdC) (y := app y)
    hy0 (fun x hx => by rw [hev x hx]; exact app_lt _ hx) (fun p q => thirdC_lt')
    (fun x hx => by
      show app y ((pathR fi24_checks).ev cs x) = (pathR fi24_checks).ev cs (app y x)
      rw [hev x hx, hev _ (app_lt y hx), ← app_mul, ← app_mul, hyc])
    (fun p q hp hq => (thirdC_equiv' hyG hp hq).symm) (fun x hx => app_lt y hx) ders [0, 1]
    (by intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; omega)
  refine ⟨h.1, ?_⟩
  simpa [hy0] using h.2

/-- base image from the label profile against the closure -/
theorem det_img {cs : List PA} (hv : (pathR fi24_checks).Valid cs) {y : P 306936}
    (hyG : y ∈ GpR fi24T.π) (hyc : y * (pathR fi24_checks).perm cs = (pathR fi24_checks).perm cs * y)
    (hy0 : app y 0 = 0) {r : ℕ} (hr : app y 1 = r) (ders : List (ℕ × ℕ × ℕ)) (sel : List ℕ)
    (hQ : List (List ℕ)) {b c : ℕ} (hb : b < 306936) (hc : c < 306936)
    (hok : wordsOK hQ (sel.map fun k => (slpEval (fun x => (pathR fi24_checks).ev cs x) thirdC
      [0, r] ders).getD k 0) = true)
    (huniq : uniqOK hQ (sel.map fun k => (slpEval (fun x => (pathR fi24_checks).ev cs x) thirdC
      [0, 1] ders).getD k 0) b c = true) : app y b = c := by
  obtain ⟨hlt, hmap⟩ := det_map hv hyG hyc hy0 ders
  rw [hr] at hmap
  set L := slpEval (fun x => (pathR fi24_checks).ev cs x) thirdC [0, 1] ders with hL
  obtain ⟨hl1, hl2⟩ := wordsOK_sound hok
  refine img_of_profile hyG (Pts := sel.map fun k => L.getD k 0) ?_ ?_ hl1 hl2 hb hc ?_
  · intro x hx
    obtain ⟨k, -, rfl⟩ := List.mem_map.1 hx
    by_cases hk : k < L.length
    · rw [List.getD_eq_getElem _ _ hk]; exact hlt _ (List.getElem_mem hk)
    · rw [List.getD_eq_default _ _ (by omega)]; norm_num
  · rw [hmap]
    simp only [List.map_map]
    refine List.map_congr_left (fun k _ => ?_)
    simp only [Function.comp_apply]
    rw [getD_map_zero _ hy0]
  · exact beq_iff_eq.1 huniq

end CFSG.LeanEval.Ore.Fi24S
