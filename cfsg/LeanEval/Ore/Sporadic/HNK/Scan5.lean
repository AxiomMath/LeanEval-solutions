module

public import LeanEval.Ore.Sporadic.HNK.Glue

/-!
# HN chain: the order-5 scan variant

For elements `σG` with no regular triple `(x, σG x, σG² x)` we force only `σG x0 = pt 1` and use the extra
point `r1 = σG (pt 1)`: for `x = t0(c) t1(k1) t2(k2)` the level-2 index `k2` satisfies
`t2(k2)(r1) = s` where `s` is read off from `σR² c`; the candidates `k2` come from a table of the images.
Alive objects are pairs `(c, k2)`.
-/

public section

set_option maxRecDepth 100000

namespace CFSG.LeanEval.Ore.HNK

open CFSG.Sporadic.HNSchreier

/-- indices `k0 + i` with `ts[i] = s` -/
@[expose] def candsAux : List ℕ → ℕ → ℕ → List ℕ
  | [], _, _ => []
  | t :: ts, k, s => if t == s then k :: candsAux ts (k + 1) s else candsAux ts (k + 1) s

theorem candsAux_mem : ∀ (ts : List ℕ) (k0 s i : ℕ) (hi : i < ts.length), ts[i] = s →
    k0 + i ∈ candsAux ts k0 s := by
  intro ts
  induction ts with
  | nil => intro k0 s i hi; simp at hi
  | cons t ts ih =>
    intro k0 s i hi h
    cases i with
    | zero =>
      simp only [List.getElem_cons_zero] at h
      simp [candsAux, h]
    | succ i =>
      simp only [List.getElem_cons_succ] at h
      have := ih (k0 + 1) s i (by simpa using hi) h
      have e : k0 + (i + 1) = k0 + 1 + i := by ring
      rw [e]
      simp only [candsAux]
      split_ifs
      · exact List.mem_cons_of_mem _ this
      · exact this

/-- the images `t2(k)(r)` of the level-2 transversal -/
@[expose] noncomputable def imgTab (r : ℕ) : List ℕ :=
  (List.range 660).map fun k => walkFwd PAR2 LAB2 100 k r

@[expose] def sNg {α : Type} (y : ℕ) (k : ℕ → α) : α :=
  Nat.rec (motive := fun _ => α) (k 0) (fun n _ => k (n + 1)) y

theorem sNg_eq {α : Type} (y : ℕ) (k : ℕ → α) : sNg y k = k y := by cases y <;> rfl

/-- the `k2` candidates at node `c` that pass the leaf test -/
@[expose] noncomputable def pairsAt (G R A1 : ℕ → ℕ) (tab : List ℕ) (c : ℕ) : List ℕ :=
  sNg (q1N A1 c) fun q1 => sNg (POS1 q1) fun k1 =>
    if (decide (k1 < 362880) && PTS1 k1 == q1) = true then
      (sNg (walkInv PAR1 LAB1 100 k1 (walkInv PAR0 LAB0 64 c (R (A1 c)))) fun s =>
        (candsAux tab 0 s).filter fun k2 => decide (k2 < 660) && leafOK G R c k1 k2)
    else []

@[expose] noncomputable def cnt5 (G R A1 : ℕ → ℕ) (tab : List ℕ) (lo len : ℕ) : ℕ :=
  ((List.range' lo len).map fun c => (pairsAt G R A1 tab c).length).sum

theorem cnt5_sum (f : ℕ → ℕ) (n : ℕ) : ((List.range' 0 n).map f).sum = ∑ c ∈ Finset.range n, f c := by
  induction n with
  | zero => simp
  | succ n ih =>
    have e : List.range' 0 (n + 1) = List.range' 0 n ++ [n] := by simp [List.range'_concat]
    rw [e, List.map_append, List.sum_append, ih, Finset.sum_range_succ]; simp

theorem cnt5_add (G R A1 : ℕ → ℕ) (tab : List ℕ) (lo a b : ℕ) :
    cnt5 G R A1 tab lo (a + b) = cnt5 G R A1 tab lo a + cnt5 G R A1 tab (lo + a) b := by
  unfold cnt5
  rw [← List.range'_append_1, List.map_append, List.sum_append]

theorem cnt5_chunks (G R A1 : ℕ → ℕ) (tab : List ℕ) (s : ℕ) (cnt : ℕ → ℕ) :
    ∀ m, (∀ i < m, cnt5 G R A1 tab (i * s) s = cnt i) →
      cnt5 G R A1 tab 0 (m * s) = ∑ i ∈ Finset.range m, cnt i := by
  intro m
  induction m with
  | zero => intro _; simp [cnt5]
  | succ m ih =>
    intro h
    rw [Finset.sum_range_succ, ← ih (fun i hi => h i (by omega)), ← h m (by omega)]
    have := cnt5_add G R A1 tab 0 (m * s) s
    rw [zero_add] at this
    rw [← this]
    congr 1; ring

/-- decomposition of a transporter element for the order-5 variant -/
theorem decomp5 (F : Facts) (σG σR : Equiv.Perm X) (G R A1 : ℕ → ℕ)
    (hG : ∀ z < 1140000, G z = (σG (pt z)).val) (hR : ∀ z < 1140000, R z = (σR (pt z)).val)
    (hA1 : ∀ z < 1140000, A1 z = (σR (pt z)).val) (h1 : σG x0 = pt 1)
    (x : Equiv.Perm X) (hx : x ∈ PH) (hxc : x * σG = σR * x) :
    ∃ j < 362880, ∃ j2 < 660, q1N A1 (x x0).val = PTS1 j ∧
      x = treeEl PAR0 LAB0 64 (x x0).val * treeEl PAR1 LAB1 100 j * treeEl PAR2 LAB2 100 j2 ∧
      (∀ p < 1140000, R (xfN (x x0).val j j2 p) = xfN (x x0).val j j2 (G p)) ∧
      walkFwd PAR2 LAB2 100 j2 (G 1) =
        walkInv PAR1 LAB1 100 j (walkInv PAR0 LAB0 64 (x x0).val (R (A1 (x x0).val))) := by
  set c := (x x0).val with hcdef
  have hc : c < 1140000 := val_lt _
  have hxc0 : x x0 = pt c := by rw [hcdef, pt_val_lt]
  obtain ⟨hreg, hr1, hr2⟩ := regular F
  set t0 := treeEl PAR0 LAB0 64 c with ht0
  have t0x := tree0_pt F c hc
  have t0m := tree0_mem F c hc
  have hA1c : A1 c < 1140000 := by rw [hA1 c hc]; exact val_lt _
  have hu1 : x (pt 1) = pt (A1 c) := by
    rw [← h1]
    have : x (σG x0) = σR (x x0) := congrArg (fun u => u x0) hxc
    rw [this, hxc0]
    exact eq_pt_of_val (hA1 c hc).symm
  have hv1 := treeEl_inv_val F (tree0 F) 64 c (A1 c) hc hA1c
  have hσ : t0⁻¹ * x ∈ stb PH x0 := by
    refine mem_stb.2 ⟨Subgroup.mul_mem _ (Subgroup.inv_mem _ t0m) hx, ?_⟩
    rw [Equiv.Perm.mul_apply, hxc0, ← t0x]; exact Equiv.symm_apply_apply _ _
  have hσ1 : (t0⁻¹ * x) (pt 1) = t0⁻¹ (pt (A1 c)) := by rw [Equiv.Perm.mul_apply, hu1]
  obtain ⟨j, hj, hjσ⟩ := hr1 _ hσ
  have hq1 : q1N A1 c = PTS1 j := by
    have := hv1.1
    rw [← hσ1, hjσ, pt_val (F.t1 j hj).1] at this
    exact this.symm
  have t1p := tree1_pt F j hj
  have t1m := tree1_mem F j hj
  have hσ' : (treeEl PAR1 LAB1 100 j)⁻¹ * (t0⁻¹ * x) ∈ stb (stb PH x0) (pt 1) := by
    refine mem_stb.2 ⟨Subgroup.mul_mem _ (Subgroup.inv_mem _ t1m) hσ, ?_⟩
    rw [Equiv.Perm.mul_apply, hjσ, ← t1p]; simp
  obtain ⟨j2, hj2, hj2σ⟩ := hr2 _ hσ'
  have t2p := tree2_pt F j2 hj2
  have t2m := tree2_mem F j2 hj2
  have hσ'' : (treeEl PAR2 LAB2 100 j2)⁻¹ * ((treeEl PAR1 LAB1 100 j)⁻¹ * (t0⁻¹ * x)) ∈
      stb (stb (stb PH x0) (pt 1)) (pt 3) := by
    refine mem_stb.2 ⟨Subgroup.mul_mem _ (Subgroup.inv_mem _ t2m) hσ', ?_⟩
    rw [Equiv.Perm.mul_apply, hj2σ, ← t2p]; simp
  have hone := hreg _ hσ''
  have hxeq : x = t0 * treeEl PAR1 LAB1 100 j * treeEl PAR2 LAB2 100 j2 := by
    calc x = t0 * (treeEl PAR1 LAB1 100 j * (treeEl PAR2 LAB2 100 j2 *
          ((treeEl PAR2 LAB2 100 j2)⁻¹ * ((treeEl PAR1 LAB1 100 j)⁻¹ * (t0⁻¹ * x))))) := by group
      _ = _ := by rw [hone]; group
  have ex : ∀ y, x y = (t0 * treeEl PAR1 LAB1 100 j * treeEl PAR2 LAB2 100 j2) y :=
    fun y => congrArg (fun u => u y) hxeq
  have hl : ∀ p < 1140000, R (xfN c j j2 p) = xfN c j j2 (G p) := by
    intro p hp
    have e := congrArg (fun u => u (pt p)) hxc
    simp only [Equiv.Perm.mul_apply] at e
    have hGp : σG (pt p) = pt (G p) := eq_pt_of_val (hG p hp).symm
    have hGb : G p < 1140000 := by rw [hG p hp]; exact val_lt _
    obtain ⟨vx, bx⟩ := xval F c j j2 hc hj hj2 p hp
    obtain ⟨vy, _⟩ := xval F c j j2 hc hj hj2 (G p) hGb
    rw [hGp, ex (pt (G p)), ex (pt p), eq_pt_of_val vx] at e
    have e2 := congrArg Fin.val e
    rw [vy, ← hR _ bx] at e2
    exact e2.symm
  refine ⟨j, hj, j2, hj2, hq1, hxeq, hl, ?_⟩
  -- the extra point
  have hG1b : G 1 < 1140000 := by rw [hG 1 (by norm_num)]; exact val_lt _
  have hG1 : σG (pt 1) = pt (G 1) := eq_pt_of_val (hG 1 (by norm_num)).symm
  have hRb : R (A1 c) < 1140000 := by rw [hR _ hA1c]; exact val_lt _
  have e1 : x (pt (G 1)) = pt (R (A1 c)) := by
    rw [← hG1]
    have : x (σG (pt 1)) = σR (x (pt 1)) := congrArg (fun u => u (pt 1)) hxc
    rw [this, hu1]
    exact eq_pt_of_val (hR _ hA1c).symm
  rw [ex] at e1
  have e2 : treeEl PAR2 LAB2 100 j2 (pt (G 1)) =
      (treeEl PAR1 LAB1 100 j)⁻¹ (t0⁻¹ (pt (R (A1 c)))) := by
    rw [← e1]
    simp [Equiv.Perm.mul_apply]
  obtain ⟨w2, -⟩ := treeEl_val F (tree2 F) 100 j2 (G 1) hj2 hG1b
  obtain ⟨w0, b0⟩ := treeEl_inv_val F (tree0 F) 64 c (R (A1 c)) hc hRb
  obtain ⟨w1, -⟩ := treeEl_inv_val F (tree1 F) 100 j _ hj b0
  rw [← w2, e2, eq_pt_of_val w0, w1]

theorem leafOK_of_hl (G R : ℕ → ℕ) (c j k : ℕ)
    (hl : ∀ p < 1140000, R (xfN c j k p) = xfN c j k (G p)) : leafOK G R c j k = true := by
  unfold leafOK
  rw [hl 0 (by norm_num), hl 1 (by norm_num), hl 3 (by norm_num)]
  simp only [beq_self_eq_true, Bool.and_true]

theorem scan_sound5 (F : Facts) (σG σR : Equiv.Perm X) (G R A1 : ℕ → ℕ)
    (hG : ∀ z < 1140000, G z = (σG (pt z)).val) (hR : ∀ z < 1140000, R z = (σR (pt z)).val)
    (hA1 : ∀ z < 1140000, A1 z = (σR (pt z)).val) (h1 : σG x0 = pt 1)
    (tab : List ℕ) (htab : tab = imgTab (G 1)) :
    {x : Equiv.Perm X | x ∈ PH ∧ x * σG = σR * x}.ncard ≤ cnt5 G R A1 tab 0 1140000 := by
  classical
  let g : ℕ × ℕ → Equiv.Perm X := fun p =>
    treeEl PAR0 LAB0 64 p.1 * treeEl PAR1 LAB1 100 (POS1 (q1N A1 p.1)) * treeEl PAR2 LAB2 100 p.2
  let T : Finset (ℕ × ℕ) := (Finset.range 1140000).biUnion fun c =>
    ((pairsAt G R A1 tab c).toFinset).image fun k => (c, k)
  have hsub : {x : Equiv.Perm X | x ∈ PH ∧ x * σG = σR * x} ⊆ g '' (T : Set (ℕ × ℕ)) := by
    rintro x ⟨hx, hxc⟩
    obtain ⟨j, hj, j2, hj2, hq1, hxeq, hl, hs⟩ := decomp5 F σG σR G R A1 hG hR hA1 h1 x hx hxc
    set c := (x x0).val with hcdef
    have hc : c < 1140000 := val_lt _
    have hk1 : POS1 (q1N A1 c) = j := by rw [hq1]; exact (F.t1 j hj).2.1
    refine ⟨(c, j2), ?_, ?_⟩
    · simp only [T, Finset.coe_biUnion, Finset.coe_range, Set.mem_Iio, Set.mem_iUnion,
        Finset.coe_image, Set.mem_image, List.coe_toFinset, Set.mem_setOf_eq]
      refine ⟨c, hc, j2, ?_, rfl⟩
      simp only [pairsAt, sNg_eq]
      rw [hk1, if_pos (by rw [hq1]; simp [decide_eq_true hj])]
      rw [List.mem_filter]
      constructor
      · rw [← hs, htab]
        have := candsAux_mem (imgTab (G 1)) 0 (walkFwd PAR2 LAB2 100 j2 (G 1)) j2
          (by simpa [imgTab] using hj2) (by simp [imgTab])
        simpa using this
      · simp [decide_eq_true hj2, leafOK_of_hl G R c j j2 hl]
    · simp only [g]
      rw [hk1]
      exact hxeq.symm
  have h1' := Set.ncard_le_ncard hsub (Set.toFinite _)
  have h2' := Set.ncard_image_le (f := g) (Finset.finite_toSet T)
  rw [Set.ncard_coe_finset] at h2'
  refine le_trans (le_trans h1' h2') ?_
  unfold cnt5
  rw [cnt5_sum]
  refine le_trans (Finset.card_biUnion_le) (Finset.sum_le_sum fun c _ => ?_)
  exact le_trans Finset.card_image_le (List.toFinset_card_le _)

theorem cent_bound5 (F : Facts) (g : PH) (h W : List ℕ) (hh : ∀ l ∈ h, l < 12) (hW : ∀ l ∈ W, l < 12)
    (hWe : wprod W = (wprod h)⁻¹ * g.1 * wprod h) (hb1 : wA W 0 = 1)
    (tab : List ℕ) (htab : tab = imgTab (wA W 1)) {N : ℕ}
    (hN : cnt5 (wA W) (wA W) (wA W) tab 0 1140000 = N) :
    Nat.card (Subgroup.centralizer {g}) ≤ N := by
  set u : PH := ⟨wprod h, wprod_mem h hh⟩ with hu
  set g' : PH := ⟨wprod W, wprod_mem W hW⟩ with hg'
  have hg'e : g' = u⁻¹ * g * u := Subtype.ext (by simpa [hu, hg'] using hWe)
  rw [← card_cent_conj u g, ← hg'e]
  have hG : ∀ z < 1140000, wA W z = (wprod W (pt z)).val := wA_wprod F W hW
  have hp1 : wprod W x0 = pt 1 := by
    rw [← pt_zero]; exact eq_pt_of_val ((hG 0 (by norm_num)).symm.trans hb1)
  have key := scan_sound5 F (wprod W) (wprod W) (wA W) (wA W) (wA W) hG hG hG hp1 tab htab
  rw [← hN]
  exact le_trans (card_cent_le_ncard g') key

theorem cent_bound5_rep (F : Facts) (g : PH) (h r : List ℕ) (hh : ∀ l ∈ h, l < 12)
    (hr : ∀ l ∈ r, l < 12) (hg : g.1 = wprod r) (hb1 : wA (invWl h ++ r ++ h) 0 = 1)
    (tab : List ℕ) (htab : tab = imgTab (wA (invWl h ++ r ++ h) 1)) {N : ℕ}
    (hN : cnt5 (wA (invWl h ++ r ++ h)) (wA (invWl h ++ r ++ h)) (wA (invWl h ++ r ++ h)) tab 0 1140000
      = N) :
    Nat.card (Subgroup.centralizer {g}) ≤ N :=
  cent_bound5 F g h _ hh (conjW_lt h r hh hr) (by rw [wprod_conjW h r hh, hg]) hb1 tab htab hN

theorem noconj5_rep (F : Facts) (g1 g2 : PH) (h r1 r2 : List ℕ) (hh : ∀ l ∈ h, l < 12)
    (hr1 : ∀ l ∈ r1, l < 12) (hr2 : ∀ l ∈ r2, l < 12) (hg1 : g1.1 = wprod r1) (hg2 : g2.1 = wprod r2)
    (hb1 : wA (invWl h ++ r1 ++ h) 0 = 1)
    (tab : List ℕ) (htab : tab = imgTab (wA (invWl h ++ r1 ++ h) 1))
    (hN : cnt5 (wA (invWl h ++ r1 ++ h)) (wA (invWl h ++ r2 ++ h)) (wA (invWl h ++ r2 ++ h)) tab 0 1140000
      = 0) :
    ¬ IsConj g1 g2 := by
  rintro ⟨c, hc⟩
  have hW := conjW_lt h r1 hh hr1
  have hW2 := conjW_lt h r2 hh hr2
  have he1 : wprod (invWl h ++ r1 ++ h) = (wprod h)⁻¹ * g1.1 * wprod h := by
    rw [wprod_conjW h r1 hh, hg1]
  have he2 : wprod (invWl h ++ r2 ++ h) = (wprod h)⁻¹ * g2.1 * wprod h := by
    rw [wprod_conjW h r2 hh, hg2]
  have hG := wA_wprod F _ hW
  have hR := wA_wprod F _ hW2
  have hp1 : wprod (invWl h ++ r1 ++ h) x0 = pt 1 := by
    rw [← pt_zero]; exact eq_pt_of_val ((hG 0 (by norm_num)).symm.trans hb1)
  have key := scan_sound5 F _ _ _ _ _ hG hR hR hp1 tab htab
  rw [hN, Nat.le_zero, Set.ncard_eq_zero (Set.toFinite _)] at key
  obtain ⟨y, hy⟩ := isConj_iff.1 ⟨c, hc⟩
  have hm : (wprod h)⁻¹ * y.1 * wprod h ∈ {x : Equiv.Perm X | x ∈ PH ∧
      x * wprod (invWl h ++ r1 ++ h) = wprod (invWl h ++ r2 ++ h) * x} := by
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

end CFSG.LeanEval.Ore.HNK
