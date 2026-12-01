module

public import LeanEval.Ore.Sporadic.HNK.Scan

/-!
# HN chain scan: from words to `Nat.card centralizer` bounds and non-conjugacy
-/

public section

set_option maxRecDepth 100000

namespace CFSG.LeanEval.Ore.HNK

open CFSG.Sporadic.HNSchreier

@[expose] noncomputable def wprod (w : List ℕ) : Equiv.Perm X := (w.map lp).prod

/-- inverse word: letters `l ^^^ 1`, reversed -/
@[expose] def invWl (w : List ℕ) : List ℕ := (w.map (· ^^^ 1)).reverse

theorem wprod_append (u v : List ℕ) : wprod (u ++ v) = wprod u * wprod v := by
  simp [wprod, List.prod_append]

theorem wprod_inv (w : List ℕ) (hw : ∀ l ∈ w, l < 12) : wprod (invWl w) = (wprod w)⁻¹ := by
  induction w with
  | nil => simp [wprod, invWl]
  | cons l w ih =>
    have hl := hw l (by simp)
    have ih' := ih (fun l' h => hw l' (by simp [h]))
    have e : invWl (l :: w) = invWl w ++ [l ^^^ 1] := by simp [invWl]
    rw [e, wprod_append, ih']
    have : wprod [l ^^^ 1] = (lp l)⁻¹ := by simp [wprod, lp_inv l hl]
    rw [this]
    simp [wprod, mul_inv_rev]

theorem wprod_mem (w : List ℕ) (hw : ∀ l ∈ w, l < 12) : wprod w ∈ PH := by
  unfold wprod
  refine Subgroup.list_prod_mem _ ?_
  intro y hy
  obtain ⟨l, hl, rfl⟩ := List.mem_map.1 hy
  exact lp_mem l (hw l hl)

theorem wA_wprod (F : Facts) (w : List ℕ) (hw : ∀ l ∈ w, l < 12) (z : ℕ) (hz : z < 1140000) :
    wA w z = (wprod w (pt z)).val := by
  have := wA_sem (L := lp) (w := w) (fun l hl x => LJ_sem F l (hw l hl) x) (pt z)
  rw [pt_val hz] at this
  exact this

theorem wA_lt (F : Facts) (w : List ℕ) (hw : ∀ l ∈ w, l < 12) (z : ℕ) (hz : z < 1140000) :
    wA w z < 1140000 := by
  rw [wA_wprod F w hw z hz]; exact val_lt _

theorem card_cent_conj {G : Type*} [Group G] (u a : G) :
    Nat.card (Subgroup.centralizer {u⁻¹ * a * u}) = Nat.card (Subgroup.centralizer {a}) := by
  refine Nat.card_congr
    { toFun := fun z => ⟨u * z.1 * u⁻¹, ?_⟩
      invFun := fun z => ⟨u⁻¹ * z.1 * u, ?_⟩
      left_inv := fun z => by ext; simp [mul_assoc]
      right_inv := fun z => by ext; simp [mul_assoc] }
  · have hz := z.2
    rw [Subgroup.mem_centralizer_iff] at hz ⊢
    intro y hy
    rw [Set.mem_singleton_iff] at hy
    rw [hy]
    have := hz (u⁻¹ * a * u) rfl
    calc a * (u * z.1 * u⁻¹) = u * ((u⁻¹ * a * u) * z.1) * u⁻¹ := by group
      _ = u * (z.1 * (u⁻¹ * a * u)) * u⁻¹ := by rw [this]
      _ = _ := by group
  · have hz := z.2
    rw [Subgroup.mem_centralizer_iff] at hz ⊢
    intro y hy
    rw [Set.mem_singleton_iff] at hy
    rw [hy]
    have := hz a rfl
    calc (u⁻¹ * a * u) * (u⁻¹ * z.1 * u) = u⁻¹ * (a * z.1) * u := by group
      _ = u⁻¹ * (z.1 * a) * u := by rw [this]
      _ = _ := by group

theorem card_cent_le_ncard (σ : PH) :
    Nat.card (Subgroup.centralizer {σ}) ≤
      {x : Equiv.Perm X | x ∈ PH ∧ x * σ.1 = σ.1 * x}.ncard := by
  rw [← Nat.card_coe_set_eq]
  refine Nat.card_le_card_of_injective
    (fun z => (⟨z.1.1, z.1.2, ?_⟩ : {x : Equiv.Perm X | x ∈ PH ∧ x * σ.1 = σ.1 * x})) ?_
  · have := Subgroup.mem_centralizer_iff.1 z.2 σ rfl
    exact (congrArg Subtype.val this).symm
  · intro a b hab
    have := congrArg Subtype.val hab
    exact Subtype.ext (Subtype.ext this)

/-- facts about the scanned word -/
theorem word_facts (F : Facts) (W : List ℕ) (hW : ∀ l ∈ W, l < 12) (hb1 : wA W 0 = 1)
    (hb2 : wA W (wA W 0) = 3) :
    (∀ z < 1140000, wA W z = (wprod W (pt z)).val) ∧
    (∀ z < 1140000, wA W (wA W z) = ((wprod W ^ 2) (pt z)).val) ∧
    wprod W x0 = pt 1 ∧ (wprod W ^ 2) x0 = pt 3 := by
  have hG : ∀ z < 1140000, wA W z = (wprod W (pt z)).val := wA_wprod F W hW
  have hR2 : ∀ z < 1140000, wA W (wA W z) = ((wprod W ^ 2) (pt z)).val := by
    intro z hz
    rw [wA_wprod F W hW _ (wA_lt F W hW z hz), pow_two, Equiv.Perm.mul_apply,
      eq_pt_of_val (hG z hz).symm]
  refine ⟨hG, hR2, ?_, ?_⟩
  · rw [← pt_zero]; exact eq_pt_of_val ((hG 0 (by norm_num)).symm.trans hb1)
  · rw [← pt_zero]; exact eq_pt_of_val ((hR2 0 (by norm_num)).symm.trans hb2)

/-- centraliser bound from a scan -/
theorem cent_bound (F : Facts) (g : PH) (h W : List ℕ) (hh : ∀ l ∈ h, l < 12) (hW : ∀ l ∈ W, l < 12)
    (hWe : wprod W = (wprod h)⁻¹ * g.1 * wprod h) (hb1 : wA W 0 = 1) (hb2 : wA W (wA W 0) = 3)
    {N : ℕ} (hN : aliveCnt (wA W) (wA W) (wA W) (fun z => wA W (wA W z)) 0 1140000 = N) :
    Nat.card (Subgroup.centralizer {g}) ≤ N := by
  set u : PH := ⟨wprod h, wprod_mem h hh⟩ with hu
  set g' : PH := ⟨wprod W, wprod_mem W hW⟩ with hg'
  have hg'e : g' = u⁻¹ * g * u := Subtype.ext (by simpa [hu, hg'] using hWe)
  rw [← card_cent_conj u g, ← hg'e]
  obtain ⟨hG, hR2, hp1, hp2⟩ := word_facts F W hW hb1 hb2
  have key := scan_sound F (wprod W) (wprod W) 1 2 (wA W) (wA W) (wA W) (fun z => wA W (wA W z))
    hG hG (by intro z hz; rw [pow_one]; exact hG z hz) hR2 (by rw [pow_one]; exact hp1) hp2
  rw [← hN]
  exact le_trans (card_cent_le_ncard g') key

theorem wA_sq (F : Facts) (W : List ℕ) (hW : ∀ l ∈ W, l < 12) :
    ∀ z < 1140000, wA W (wA W z) = ((wprod W ^ 2) (pt z)).val := by
  intro z hz
  rw [wA_wprod F W hW _ (wA_lt F W hW z hz), pow_two, Equiv.Perm.mul_apply,
    eq_pt_of_val (wA_wprod F W hW z hz).symm]

/-- non-conjugacy from a transporter scan (`σR = ` the second element, conjugated like the first) -/
theorem noconj (F : Facts) (g1 g2 : PH) (h W W2 : List ℕ) (hh : ∀ l ∈ h, l < 12)
    (hW : ∀ l ∈ W, l < 12) (hW2 : ∀ l ∈ W2, l < 12)
    (he1 : wprod W = (wprod h)⁻¹ * g1.1 * wprod h) (he2 : wprod W2 = (wprod h)⁻¹ * g2.1 * wprod h)
    (hb1 : wA W 0 = 1) (hb2 : wA W (wA W 0) = 3)
    (hN : aliveCnt (wA W) (wA W2) (wA W2) (fun z => wA W2 (wA W2 z)) 0 1140000 = 0) :
    ¬ IsConj g1 g2 := by
  rintro ⟨c, hc⟩
  obtain ⟨hG, -, hp1, hp2⟩ := word_facts F W hW hb1 hb2
  have hR := wA_wprod F W2 hW2
  have key := scan_sound F (wprod W) (wprod W2) 1 2 (wA W) (wA W2) (wA W2) (fun z => wA W2 (wA W2 z))
    hG hR (by intro z hz; rw [hR z hz, pow_one]) (wA_sq F W2 hW2) (by rw [pow_one]; exact hp1) hp2
  rw [hN, Nat.le_zero, Set.ncard_eq_zero (Set.toFinite _)] at key
  have hy := (isConj_iff.1 ⟨c, hc⟩)
  obtain ⟨y, hy⟩ := hy
  have hm : (wprod h)⁻¹ * y.1 * wprod h ∈ {x : Equiv.Perm X | x ∈ PH ∧ x * wprod W = wprod W2 * x} := by
    refine ⟨Subgroup.mul_mem _ (Subgroup.mul_mem _ (Subgroup.inv_mem _ (wprod_mem h hh)) y.2)
      (wprod_mem h hh), ?_⟩
    have hy' : y.1 * g1.1 = g2.1 * y.1 := by
      have := congrArg Subtype.val hy
      calc y.1 * g1.1 = y.1 * g1.1 * y.1⁻¹ * y.1 := by group
        _ = _ := by rw [show y.1 * g1.1 * y.1⁻¹ = g2.1 from this]
    rw [he1, he2]
    calc (wprod h)⁻¹ * y.1 * wprod h * ((wprod h)⁻¹ * g1.1 * wprod h)
        = (wprod h)⁻¹ * (y.1 * g1.1) * wprod h := by group
      _ = (wprod h)⁻¹ * (g2.1 * y.1) * wprod h := by rw [hy']
      _ = _ := by group
  rw [key] at hm
  exact hm

theorem invWl_lt (w : List ℕ) (hw : ∀ l ∈ w, l < 12) : ∀ l ∈ invWl w, l < 12 := by
  intro l hl
  simp only [invWl, List.mem_reverse, List.mem_map] at hl
  obtain ⟨m, hm, rfl⟩ := hl
  exact xor1_lt m (hw m hm)

theorem conjW_lt (h r : List ℕ) (hh : ∀ l ∈ h, l < 12) (hr : ∀ l ∈ r, l < 12) :
    ∀ l ∈ invWl h ++ r ++ h, l < 12 := by
  intro l hl
  simp only [List.mem_append] at hl
  rcases hl with (hl | hl) | hl
  · exact invWl_lt h hh l hl
  · exact hr l hl
  · exact hh l hl

theorem wprod_conjW (h r : List ℕ) (hh : ∀ l ∈ h, l < 12) :
    wprod (invWl h ++ r ++ h) = (wprod h)⁻¹ * wprod r * wprod h := by
  rw [wprod_append, wprod_append, wprod_inv h hh]

theorem cent_bound_rep (F : Facts) (g : PH) (h r : List ℕ) (hh : ∀ l ∈ h, l < 12)
    (hr : ∀ l ∈ r, l < 12) (hg : g.1 = wprod r)
    (hb1 : wA (invWl h ++ r ++ h) 0 = 1)
    (hb2 : wA (invWl h ++ r ++ h) (wA (invWl h ++ r ++ h) 0) = 3) {N : ℕ}
    (hN : aliveCnt (wA (invWl h ++ r ++ h)) (wA (invWl h ++ r ++ h)) (wA (invWl h ++ r ++ h))
      (fun z => wA (invWl h ++ r ++ h) (wA (invWl h ++ r ++ h) z)) 0 1140000 = N) :
    Nat.card (Subgroup.centralizer {g}) ≤ N :=
  cent_bound F g h _ hh (conjW_lt h r hh hr) (by rw [wprod_conjW h r hh, hg]) hb1 hb2 hN

theorem noconj_rep (F : Facts) (g1 g2 : PH) (h r1 r2 : List ℕ) (hh : ∀ l ∈ h, l < 12)
    (hr1 : ∀ l ∈ r1, l < 12) (hr2 : ∀ l ∈ r2, l < 12) (hg1 : g1.1 = wprod r1) (hg2 : g2.1 = wprod r2)
    (hb1 : wA (invWl h ++ r1 ++ h) 0 = 1)
    (hb2 : wA (invWl h ++ r1 ++ h) (wA (invWl h ++ r1 ++ h) 0) = 3)
    (hN : aliveCnt (wA (invWl h ++ r1 ++ h)) (wA (invWl h ++ r2 ++ h)) (wA (invWl h ++ r2 ++ h))
      (fun z => wA (invWl h ++ r2 ++ h) (wA (invWl h ++ r2 ++ h) z)) 0 1140000 = 0) :
    ¬ IsConj g1 g2 :=
  noconj F g1 g2 h _ _ hh (conjW_lt h r1 hh hr1) (conjW_lt h r2 hh hr2)
    (by rw [wprod_conjW h r1 hh, hg1]) (by rw [wprod_conjW h r2 hh, hg2]) hb1 hb2 hN

theorem aliveCnt_chunks (G R A1 A2 : ℕ → ℕ) (s : ℕ) (cnt : ℕ → ℕ) :
    ∀ m, (∀ i < m, aliveCnt G R A1 A2 (i * s) s = cnt i) →
      aliveCnt G R A1 A2 0 (m * s) = ∑ i ∈ Finset.range m, cnt i := by
  intro m
  induction m with
  | zero => intro _; simp [aliveCnt]
  | succ m ih =>
    intro h
    rw [Finset.sum_range_succ, ← ih (fun i hi => h i (by omega)), ← h m (by omega)]
    have := aliveCnt_add G R A1 A2 0 (m * s) s
    rw [zero_add] at this
    rw [← this]
    congr 1; ring

end CFSG.LeanEval.Ore.HNK
