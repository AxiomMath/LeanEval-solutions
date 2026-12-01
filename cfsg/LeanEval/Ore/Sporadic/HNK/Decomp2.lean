module

public import LeanEval.Ore.Sporadic.HNK.Decomp1
public import LeanEval.Ore.Sporadic.HNK.Sem2

/-!
# HN chain: the Schreier trees as group elements and their table walks; regularity of `(0, 1, 3)`
-/

public section

namespace CFSG.LeanEval.Ore.HNK

open CFSG.Sporadic.HNSchreier

/-- the tree element of node `k` (walk to the root with fuel `f`): `lp (LAB k) * lp (LAB (PAR k)) * ⋯` -/
@[expose] noncomputable def treeEl (PAR LAB : ℕ → ℕ) : ℕ → ℕ → Equiv.Perm X
  | 0, _ => 1
  | f + 1, k => if k = 0 then 1 else lp (LAB k) * treeEl PAR LAB f (PAR k)

/-- `z ↦ (treeEl k)⁻¹ z` through the tables -/
@[expose] noncomputable def walkInv (PAR LAB : ℕ → ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, z => z
  | f + 1, k, z => if k = 0 then z else walkInv PAR LAB f (PAR k) (LJ (LAB k ^^^ 1) z)

/-- `z ↦ treeEl k z` through the tables -/
@[expose] noncomputable def walkFwd (PAR LAB : ℕ → ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, z => z
  | f + 1, k, z => if k = 0 then z else LJ (LAB k) (walkFwd PAR LAB f (PAR k) z)

structure TreeOk (PAR LAB : ℕ → ℕ) (Ok : ℕ → Prop) : Prop where
  lab : ∀ k, Ok k → k ≠ 0 → LAB k < 12
  par : ∀ k, Ok k → k ≠ 0 → Ok (PAR k)

theorem xor1_lt : ∀ l < 12, l ^^^ 1 < 12 := by decide

theorem eq_pt_of_val {u : X} {a : ℕ} (h : u.val = a) : u = pt a := by
  rw [← h, pt_val_lt]

theorem treeEl_inv_val (F : Facts) {PAR LAB Ok} (T : TreeOk PAR LAB Ok) :
    ∀ f k z, Ok k → z < 1140000 →
      ((treeEl PAR LAB f k)⁻¹ (pt z)).val = walkInv PAR LAB f k z ∧ walkInv PAR LAB f k z < 1140000 := by
  intro f
  induction f with
  | zero => intro k z _ hz; simp [treeEl, walkInv, pt_val hz, hz]
  | succ f ih =>
    intro k z hk hz
    by_cases h0 : k = 0
    · subst h0; simp [treeEl, walkInv, pt_val hz, hz]
    · have hl := T.lab k hk h0
      have hl' := xor1_lt _ hl
      have hz' := F.bnd _ hl' z hz
      have := ih (PAR k) (LJ (LAB k ^^^ 1) z) (T.par k hk h0) hz'
      have e : (treeEl PAR LAB (f + 1) k)⁻¹ (pt z) =
          (treeEl PAR LAB f (PAR k))⁻¹ (pt (LJ (LAB k ^^^ 1) z)) := by
        simp only [treeEl, h0, if_false, mul_inv_rev, Equiv.Perm.mul_apply]
        rw [← lp_inv _ hl, lp_apply F hl' hz]
      rw [e]
      simpa [walkInv, h0] using this

theorem treeEl_val (F : Facts) {PAR LAB Ok} (T : TreeOk PAR LAB Ok) :
    ∀ f k z, Ok k → z < 1140000 →
      ((treeEl PAR LAB f k) (pt z)).val = walkFwd PAR LAB f k z ∧ walkFwd PAR LAB f k z < 1140000 := by
  intro f
  induction f with
  | zero => intro k z _ hz; simp [treeEl, walkFwd, pt_val hz, hz]
  | succ f ih =>
    intro k z hk hz
    by_cases h0 : k = 0
    · subst h0; simp [treeEl, walkFwd, pt_val hz, hz]
    · have hl := T.lab k hk h0
      obtain ⟨h1, h2⟩ := ih (PAR k) z (T.par k hk h0) hz
      have e : (treeEl PAR LAB (f + 1) k) (pt z) =
          pt (LJ (LAB k) (walkFwd PAR LAB f (PAR k) z)) := by
        simp only [treeEl, h0, if_false, Equiv.Perm.mul_apply]
        rw [eq_pt_of_val h1, lp_apply F hl h2]
      rw [e]
      have hb := F.bnd _ hl _ h2
      simp only [walkFwd, h0, if_false]
      exact ⟨pt_val hb, hb⟩

theorem treeEl_mem {PAR LAB Ok} (T : TreeOk PAR LAB Ok) (H : Subgroup (Equiv.Perm X))
    (hH : ∀ k, Ok k → k ≠ 0 → lp (LAB k) ∈ H) :
    ∀ f k, Ok k → treeEl PAR LAB f k ∈ H := by
  intro f
  induction f with
  | zero => intro k _; exact H.one_mem
  | succ f ih =>
    intro k hk
    by_cases h0 : k = 0
    · subst h0; simp [treeEl]
    · simp only [treeEl, h0, if_false]
      exact H.mul_mem (hH k hk h0) (ih _ (T.par k hk h0))

theorem treeEl_fix {PAR LAB Ok} (T : TreeOk PAR LAB Ok) (b : X)
    (hb : ∀ k, Ok k → k ≠ 0 → lp (LAB k) b = b) :
    ∀ f k, Ok k → treeEl PAR LAB f k b = b := by
  intro f
  induction f with
  | zero => intro k _; rfl
  | succ f ih =>
    intro k hk
    by_cases h0 : k = 0
    · subst h0; simp [treeEl]
    · simp only [treeEl, h0, if_false, Equiv.Perm.mul_apply]
      rw [ih _ (T.par k hk h0), hb k hk h0]

theorem walkFwd_pts {PAR LAB Ok} (T : TreeOk PAR LAB Ok) (PTS : ℕ → ℕ) (r : ℕ) (hr : PTS 0 = r)
    (hstep : ∀ k, Ok k → k ≠ 0 → LJ (LAB k) (PTS (PAR k)) = PTS k) :
    ∀ f k, Ok k → iterP PAR f k = 0 → walkFwd PAR LAB f k r = PTS k := by
  intro f
  induction f with
  | zero => intro k _ h; simp only [iterP] at h; subst h; simpa [walkFwd] using hr.symm
  | succ f ih =>
    intro k hk h
    by_cases h0 : k = 0
    · subst h0; simpa [walkFwd] using hr.symm
    · simp only [walkFwd, h0, if_false]
      rw [ih _ (T.par k hk h0) h]
      exact hstep k hk h0

/-! ## the three trees -/

theorem tree0 (F : Facts) : TreeOk PAR0 LAB0 (fun k => k < 1140000) where
  lab k hk h0 := by
    rcases F.t0 k hk with h | ⟨_, h2, _⟩
    · exact absurd h h0
    · omega
  par k hk h0 := by
    rcases F.t0 k hk with h | ⟨_, _, h3, _⟩
    · exact absurd h h0
    · exact h3

theorem tree1 (F : Facts) : TreeOk PAR1 LAB1 (fun k => k < 362880) where
  lab k hk h0 := by have := (F.t1 k hk).2.2.2 h0; omega
  par k hk h0 := by have := (F.t1 k hk).2.2.2 h0; omega

theorem tree2 (F : Facts) : TreeOk PAR2 LAB2 (fun k => k < 660) where
  lab k hk h0 := by have := (F.t2 k hk).2.2.2 h0; omega
  par k hk h0 := by have := (F.t2 k hk).2.2.2 h0; omega

theorem pt_zero : pt 0 = x0 := Fin.ext rfl

theorem pt_inj {a b : ℕ} (ha : a < 1140000) (hb : b < 1140000) (h : pt a = pt b) : a = b := by
  have := congrArg Fin.val h
  rwa [pt_val ha, pt_val hb] at this

theorem lab0_mem (F : Facts) : ∀ k, k < 1140000 → k ≠ 0 → lp (LAB0 k) ∈ PH := fun k hk h0 =>
  lp_mem _ ((tree0 F).lab k hk h0)

theorem regular (F : Facts) :
    (∀ g ∈ stb (stb (stb PH x0) (pt 1)) (pt 3), g = 1) ∧
    (∀ g ∈ stb PH x0, ∃ j < 362880, g (pt 1) = pt (PTS1 j)) ∧
    (∀ g ∈ stb (stb PH x0) (pt 1), ∃ j < 660, g (pt 3) = pt (PTS2 j)) := by
  have hlp1 : ∀ k, k < 362880 → k ≠ 0 → lp (LAB1 k) ∈ stb PH x0 := by
    intro k hk h0
    have := (F.t1 k hk).2.2.2 h0
    exact mem_stb.2 ⟨lp_mem _ (by omega), lp_fix0 F (by omega) (by omega)⟩
  have hlp2 : ∀ k, k < 660 → k ≠ 0 → lp (LAB2 k) ∈ stb (stb PH x0) (pt 1) := by
    intro k hk h0
    have := (F.t2 k hk).2.2.2 h0
    exact mem_stb.2 ⟨mem_stb.2 ⟨lp_mem _ (by omega), lp_fix0 F (by omega) (by omega)⟩,
      lp_fix1 F (by omega) (by omega)⟩
  have hP1 : ∀ j < 362880, PTS1 j < 1140000 := fun j hj => (F.t1 j hj).1
  have hP2 : ∀ j < 660, PTS2 j < 1140000 := fun j hj => (F.t2 j hj).1
  refine chain_regular PH x0 (pt 1) (pt 3) 362880 660 (by norm_num) (by norm_num)
    (by rw [card_stb_x0]) (fun j => pt (PTS1 j)) (fun j => pt (PTS2 j)) ?_ ?_ ?_ ?_
  · intro j hj
    refine ⟨treeEl PAR1 LAB1 100 j, treeEl_mem (tree1 F) _ hlp1 _ _ hj, ?_⟩
    have := treeEl_val F (tree1 F) 100 j 1 hj (by norm_num)
    rw [eq_pt_of_val this.1, walkFwd_pts (tree1 F) PTS1 1 ((F.t1 0 (by norm_num)).2.2.1 rfl) ?_ 100 j hj (F.d1 j hj)]
    intro k hk h0; exact ((F.t1 k hk).2.2.2 h0).2.2.2
  · intro i hi j hj h
    have := pt_inj (hP1 i hi) (hP1 j hj) h
    rw [← (F.t1 i hi).2.1, ← (F.t1 j hj).2.1, this]
  · intro j hj
    refine ⟨treeEl PAR2 LAB2 100 j, treeEl_mem (tree2 F) _ hlp2 _ _ hj, ?_⟩
    have := treeEl_val F (tree2 F) 100 j 3 hj (by norm_num)
    rw [eq_pt_of_val this.1, walkFwd_pts (tree2 F) PTS2 3 ((F.t2 0 (by norm_num)).2.2.1 rfl) ?_ 100 j hj (F.d2 j hj)]
    intro k hk h0; exact ((F.t2 k hk).2.2.2 h0).2.2.2
  · intro i hi j hj h
    have := pt_inj (hP2 i hi) (hP2 j hj) h
    rw [← (F.t2 i hi).2.1, ← (F.t2 j hj).2.1, this]

end CFSG.LeanEval.Ore.HNK
