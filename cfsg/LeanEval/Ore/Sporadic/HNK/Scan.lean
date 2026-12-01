module

public import LeanEval.Ore.Sporadic.HNK.Decomp2

/-!
# HN chain: the forced-base scan and its soundness

For `σG, σR ∈ Sym(X)`, `T = {x ∈ PH | x σG = σR x}` injects (by `x ↦ x(0)`) into the set of level-0
nodes `c` passing the level-1/level-2 tree tests and the base-point test of the leaf.  For `σR = σG` this
bounds the centraliser, for `σR ≠ σG` it is a transporter bound (zero alive nodes: not conjugate).
-/

public section

set_option maxRecDepth 100000

namespace CFSG.LeanEval.Ore.HNK

open CFSG.Sporadic.HNSchreier

theorem val_lt (u : X) : u.val < 1140000 := lt_of_lt_of_eq u.isLt hnN

@[expose] noncomputable def xfN (c k1 k2 p : ℕ) : ℕ :=
  walkFwd PAR0 LAB0 64 c (walkFwd PAR1 LAB1 100 k1 (walkFwd PAR2 LAB2 100 k2 p))

@[expose] noncomputable def q1N (A1 : ℕ → ℕ) (c : ℕ) : ℕ := walkInv PAR0 LAB0 64 c (A1 c)

@[expose] noncomputable def q2N (A2 : ℕ → ℕ) (c k1 : ℕ) : ℕ :=
  walkInv PAR1 LAB1 100 k1 (walkInv PAR0 LAB0 64 c (A2 c))

/-- the leaf test at the three base points -/
@[expose] noncomputable def leafOK (G R : ℕ → ℕ) (c k1 k2 : ℕ) : Bool :=
  R (xfN c k1 k2 0) == xfN c k1 k2 (G 0) && R (xfN c k1 k2 1) == xfN c k1 k2 (G 1) &&
    R (xfN c k1 k2 3) == xfN c k1 k2 (G 3)

/-- strict application: forces `y` to a literal before continuing (so shared sub-computations are done once) -/
@[expose] noncomputable def sNs (y : ℕ) (k : ℕ → Bool) : Bool :=
  Nat.rec (motive := fun _ => Bool) (k 0) (fun n _ => k (n + 1)) y

theorem sNs_eq (y : ℕ) (k : ℕ → Bool) : sNs y k = k y := by
  cases y <;> rfl

@[expose] noncomputable def alive (G R A1 A2 : ℕ → ℕ) (c : ℕ) : Bool :=
  sNs (q1N A1 c) fun q1 => sNs (POS1 q1) fun k1 =>
    decide (k1 < 362880) && PTS1 k1 == q1 &&
    sNs (q2N A2 c k1) fun q2 => sNs (POS2 q2) fun k2 =>
      decide (k2 < 660) && PTS2 k2 == q2 && leafOK G R c k1 k2

@[expose] noncomputable def aliveCnt (G R A1 A2 : ℕ → ℕ) (lo len : ℕ) : ℕ :=
  (List.range' lo len).countP (alive G R A1 A2)

theorem aliveCnt_add (G R A1 A2 : ℕ → ℕ) (lo a b : ℕ) :
    aliveCnt G R A1 A2 lo (a + b) = aliveCnt G R A1 A2 lo a + aliveCnt G R A1 A2 (lo + a) b := by
  unfold aliveCnt
  rw [← List.range'_append_1, List.countP_append]

theorem xval (F : Facts) (c j k : ℕ) (hc : c < 1140000) (hj : j < 362880) (hk : k < 660)
    (p : ℕ) (hp : p < 1140000) :
    ((treeEl PAR0 LAB0 64 c * treeEl PAR1 LAB1 100 j * treeEl PAR2 LAB2 100 k) (pt p)).val = xfN c j k p ∧
      xfN c j k p < 1140000 := by
  obtain ⟨h2, b2⟩ := treeEl_val F (tree2 F) 100 k p hk hp
  obtain ⟨h1, b1⟩ := treeEl_val F (tree1 F) 100 j _ hj b2
  obtain ⟨h0, b0⟩ := treeEl_val F (tree0 F) 64 c _ hc b1
  refine ⟨?_, b0⟩
  rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, eq_pt_of_val h2, eq_pt_of_val h1]
  exact h0

theorem tree0_pt (F : Facts) (c : ℕ) (hc : c < 1140000) :
    treeEl PAR0 LAB0 64 c x0 = pt c := by
  have h := treeEl_val F (tree0 F) 64 c 0 hc (by norm_num)
  rw [walkFwd_pts (tree0 F) (fun k => k) 0 rfl ?_ 64 c hc ?_] at h
  · rw [← pt_zero]; exact eq_pt_of_val h.1
  · intro k hk h0
    rcases F.t0 k hk with h | ⟨h1, -⟩
    · exact absurd h h0
    · exact h1
  · rcases F.t0 c hc with h | ⟨-, -, -, h4⟩
    · subst h; rfl
    · exact h4

theorem tree1_pt (F : Facts) (j : ℕ) (hj : j < 362880) :
    treeEl PAR1 LAB1 100 j (pt 1) = pt (PTS1 j) := by
  have := treeEl_val F (tree1 F) 100 j 1 hj (by norm_num)
  rw [eq_pt_of_val this.1, walkFwd_pts (tree1 F) PTS1 1 ((F.t1 0 (by norm_num)).2.2.1 rfl) ?_ 100 j hj (F.d1 j hj)]
  intro k hk h0; exact ((F.t1 k hk).2.2.2 h0).2.2.2

theorem tree2_pt (F : Facts) (j : ℕ) (hj : j < 660) :
    treeEl PAR2 LAB2 100 j (pt 3) = pt (PTS2 j) := by
  have := treeEl_val F (tree2 F) 100 j 3 hj (by norm_num)
  rw [eq_pt_of_val this.1, walkFwd_pts (tree2 F) PTS2 3 ((F.t2 0 (by norm_num)).2.2.1 rfl) ?_ 100 j hj (F.d2 j hj)]
  intro k hk h0; exact ((F.t2 k hk).2.2.2 h0).2.2.2

theorem tree0_mem (F : Facts) (c : ℕ) (hc : c < 1140000) : treeEl PAR0 LAB0 64 c ∈ PH :=
  treeEl_mem (tree0 F) PH (lab0_mem F) _ _ hc

theorem tree1_mem (F : Facts) (j : ℕ) (hj : j < 362880) : treeEl PAR1 LAB1 100 j ∈ stb PH x0 :=
  treeEl_mem (tree1 F) _ (fun k hk h0 => by
    have := (F.t1 k hk).2.2.2 h0
    exact mem_stb.2 ⟨lp_mem _ (by omega), lp_fix0 F (by omega) (by omega)⟩) _ _ hj

theorem tree2_mem (F : Facts) (j : ℕ) (hj : j < 660) :
    treeEl PAR2 LAB2 100 j ∈ stb (stb PH x0) (pt 1) :=
  treeEl_mem (tree2 F) _ (fun k hk h0 => by
    have := (F.t2 k hk).2.2.2 h0
    exact mem_stb.2 ⟨mem_stb.2 ⟨lp_mem _ (by omega), lp_fix0 F (by omega) (by omega)⟩,
      lp_fix1 F (by omega) (by omega)⟩) _ _ hj

/-- the soundness of the scan for one `x` in the transporter set -/
theorem alive_of_mem (F : Facts) (σG σR : Equiv.Perm X) (e1 e2 : ℕ) (G R A1 A2 : ℕ → ℕ)
    (hG : ∀ z < 1140000, G z = (σG (pt z)).val) (hR : ∀ z < 1140000, R z = (σR (pt z)).val)
    (hA1 : ∀ z < 1140000, A1 z = ((σR ^ e1) (pt z)).val)
    (hA2 : ∀ z < 1140000, A2 z = ((σR ^ e2) (pt z)).val)
    (h1 : (σG ^ e1) x0 = pt 1) (h2 : (σG ^ e2) x0 = pt 3)
    (x : Equiv.Perm X) (hx : x ∈ PH) (hxc : x * σG = σR * x) :
    alive G R A1 A2 (x x0).val = true := by
  have comm : ∀ e : ℕ, ∀ y : X, x ((σG ^ e) y) = (σR ^ e) (x y) := by
    intro e
    have : x * σG ^ e = σR ^ e * x := by
      induction e with
      | zero => simp
      | succ e ih => rw [pow_succ, ← mul_assoc, ih, mul_assoc, hxc, ← mul_assoc, pow_succ]
    intro y
    exact congrArg (fun u => u y) this
  set c := (x x0).val with hcdef
  have hc : c < 1140000 := val_lt _
  have hxc0 : x x0 = pt c := by rw [hcdef, pt_val_lt]
  obtain ⟨hreg, hr1, hr2⟩ := regular F
  set t0 := treeEl PAR0 LAB0 64 c with ht0
  have t0x := tree0_pt F c hc
  have t0m := tree0_mem F c hc
  -- level 1
  have hA1c : A1 c < 1140000 := by rw [hA1 c hc]; exact val_lt _
  have hu : ∀ (e : ℕ) (A : ℕ → ℕ) (b : X), (∀ z < 1140000, A z = ((σR ^ e) (pt z)).val) →
      (σG ^ e) x0 = b → x b = pt (A c) := by
    intro e A b hA he
    rw [← he, comm, hxc0]
    exact eq_pt_of_val (hA c hc).symm
  have hu1 : x (pt 1) = pt (A1 c) := hu e1 A1 _ hA1 h1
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
  have hk1 : POS1 (q1N A1 c) = j := by rw [hq1]; exact (F.t1 j hj).2.1
  -- level 2
  have t1p := tree1_pt F j hj
  have t1m := tree1_mem F j hj
  have hσ' : (treeEl PAR1 LAB1 100 j)⁻¹ * (t0⁻¹ * x) ∈ stb (stb PH x0) (pt 1) := by
    refine mem_stb.2 ⟨Subgroup.mul_mem _ (Subgroup.inv_mem _ t1m) hσ, ?_⟩
    rw [Equiv.Perm.mul_apply, hjσ, ← t1p]; simp
  have hu2 : x (pt 3) = pt (A2 c) := hu e2 A2 _ hA2 h2
  have hA2c : A2 c < 1140000 := by rw [hA2 c hc]; exact val_lt _
  have hv2 := treeEl_inv_val F (tree0 F) 64 c (A2 c) hc hA2c
  have hv3 := treeEl_inv_val F (tree1 F) 100 j _ hj hv2.2
  have hσ'3 : ((treeEl PAR1 LAB1 100 j)⁻¹ * (t0⁻¹ * x)) (pt 3) = (treeEl PAR1 LAB1 100 j)⁻¹ (pt (walkInv PAR0 LAB0 64 c (A2 c))) := by
    rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, hu2, eq_pt_of_val hv2.1]
  obtain ⟨j2, hj2, hj2σ⟩ := hr2 _ hσ'
  have hq2 : q2N A2 c j = PTS2 j2 := by
    have := hv3.1
    rw [← hσ'3, hj2σ, pt_val (F.t2 j2 hj2).1] at this
    exact this.symm
  have hk2 : POS2 (q2N A2 c j) = j2 := by rw [hq2]; exact (F.t2 j2 hj2).2.1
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
  unfold alive
  simp only [sNs_eq]
  rw [hk1, hk2, hq1, hq2]
  unfold leafOK
  rw [hl 0 (by norm_num), hl 1 (by norm_num), hl 3 (by norm_num)]
  simp only [beq_self_eq_true, Bool.and_true, decide_eq_true hj, decide_eq_true hj2, Bool.true_and]

theorem card_filter_range (p : ℕ → Bool) (n : ℕ) :
    ((Finset.range n).filter (fun c => p c = true)).card = (List.range' 0 n).countP p := by
  induction n with
  | zero => simp
  | succ n ih =>
    have e : List.range' 0 (n + 1) = List.range' 0 n ++ [n] := by
      simp [List.range'_concat]
    rw [e, List.countP_append, ← ih, Finset.range_add_one, Finset.filter_insert]
    by_cases h : p n = true
    · rw [if_pos h, Finset.card_insert_of_notMem (by simp)]; simp [h]
    · rw [if_neg h]; simp [h]

theorem scan_sound (F : Facts) (σG σR : Equiv.Perm X) (e1 e2 : ℕ) (G R A1 A2 : ℕ → ℕ)
    (hG : ∀ z < 1140000, G z = (σG (pt z)).val) (hR : ∀ z < 1140000, R z = (σR (pt z)).val)
    (hA1 : ∀ z < 1140000, A1 z = ((σR ^ e1) (pt z)).val)
    (hA2 : ∀ z < 1140000, A2 z = ((σR ^ e2) (pt z)).val)
    (h1 : (σG ^ e1) x0 = pt 1) (h2 : (σG ^ e2) x0 = pt 3) :
    {x : Equiv.Perm X | x ∈ PH ∧ x * σG = σR * x}.ncard ≤ aliveCnt G R A1 A2 0 1140000 := by
  obtain ⟨hreg, -, -⟩ := regular F
  unfold aliveCnt
  rw [← card_filter_range, ← Set.ncard_coe_finset]
  refine Set.ncard_le_ncard_of_injOn (fun x => (x x0).val) ?_ ?_ (Finset.finite_toSet _)
  · intro x hx
    obtain ⟨hxP, hxc⟩ := hx
    simp only [Finset.coe_filter, Finset.mem_range, Set.mem_setOf_eq]
    exact ⟨val_lt _, alive_of_mem F σG σR e1 e2 G R A1 A2 hG hR hA1 hA2 h1 h2 x hxP hxc⟩
  · intro x hx x' hx' hxx
    obtain ⟨hxP, hxc⟩ := hx
    obtain ⟨hxP', hxc'⟩ := hx'
    have hxx' : x x0 = x' x0 := Fin.ext hxx
    have hcomm : x⁻¹ * x' * σG = σG * (x⁻¹ * x') := by
      have a1 : σG = x⁻¹ * σR * x := by
        calc σG = x⁻¹ * (x * σG) := by group
          _ = _ := by rw [hxc]; group
      have a2 : σR * x' = x' * σG := hxc'.symm
      calc x⁻¹ * x' * σG = x⁻¹ * (x' * σG) := by group
        _ = x⁻¹ * (σR * x') := by rw [a2] 
        _ = x⁻¹ * σR * x' := by group
        _ = σG * (x⁻¹ * x') := by
          conv_rhs => rw [a1]
          group
    have hz := hreg (x⁻¹ * x') (by
      have hc : Commute (x⁻¹ * x') σG := hcomm
      have f0 : (x⁻¹ * x') x0 = x0 := by
        rw [Equiv.Perm.mul_apply, ← hxx']; exact Equiv.symm_apply_apply _ _
      refine mem_stb.2 ⟨mem_stb.2 ⟨mem_stb.2 ⟨Subgroup.mul_mem _ (Subgroup.inv_mem _ hxP) hxP', f0⟩, ?_⟩, ?_⟩
      · rw [← h1]
        have := congrArg (fun u => u x0) (hc.pow_right e1).eq
        calc (x⁻¹ * x') ((σG ^ e1) x0) = ((x⁻¹ * x') * σG ^ e1) x0 := rfl
          _ = (σG ^ e1 * (x⁻¹ * x')) x0 := this
          _ = (σG ^ e1) ((x⁻¹ * x') x0) := rfl
          _ = (σG ^ e1) x0 := by rw [f0]
      · rw [← h2]
        have := congrArg (fun u => u x0) (hc.pow_right e2).eq
        calc (x⁻¹ * x') ((σG ^ e2) x0) = ((x⁻¹ * x') * σG ^ e2) x0 := rfl
          _ = (σG ^ e2 * (x⁻¹ * x')) x0 := this
          _ = (σG ^ e2) ((x⁻¹ * x') x0) := rfl
          _ = (σG ^ e2) x0 := by rw [f0])
    have : x = x' := by
      have := congrArg (fun u => x * u) hz
      simpa using this.symm
    exact this

end CFSG.LeanEval.Ore.HNK
