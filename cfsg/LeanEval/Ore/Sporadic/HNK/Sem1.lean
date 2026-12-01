module

public import LeanEval.Ore.Sporadic.HNK.Facts
public import LeanEval.Ore.Sporadic.HNK.ChkSpec
public import LeanEval.Ore.Sporadic.HNFix.Word
public import CFSG.Sporadic.HNSchreier.Order

/-!
# HN chain: the 12 letters as permutations of `X`, and `LJ` as their pointwise action
-/

public section

namespace CFSG.LeanEval.Ore.HNK

open CFSG.Sporadic.HNSchreier CFSG.Sporadic.HNSchreier.Native CFSG.Sporadic.F5 CFSG.Sporadic.F5.Native

set_option maxRecDepth 100000

theorem hnN : hnsData.n = 1140000 := rfl

theorem arch_a0 (x : X) :
    (a0 x : ℕ) = (Ore.HNFix.gN >>> (8 * (12 + 8 * (x : ℕ)))) % 4294967296 := by
  have hx : (x : ℕ) < 1140000 := x.isLt
  rw [a0_apply, f0_eq hx, ← (arch_eq_parts x hx).1, Ore.HNFix.le32_eq _ (by omega)]
  norm_num

theorem arch_a1 (x : X) :
    (a1 x : ℕ) = (Ore.HNFix.gN >>> (8 * (12 + 8 * (x : ℕ) + 4))) % 4294967296 := by
  have hx : (x : ℕ) < 1140000 := x.isLt
  rw [a1_apply, f1_eq hx, ← (arch_eq_parts x hx).2, Ore.HNFix.le32_eq _ (by omega)]
  norm_num

/-- level-1 letters `4..7`: words over the archive letters; level-2 letters `8..11`: words over `4..7` -/
@[expose] noncomputable def lp0 (l : ℕ) : Equiv.Perm X := Ore.HNFix.letter l

@[expose] noncomputable def lp1 : ℕ → Equiv.Perm X
  | 4 => ((wordOf 4).map lp0).prod
  | 5 => (((wordOf 4).map lp0).prod)⁻¹
  | 6 => ((wordOf 6).map lp0).prod
  | 7 => (((wordOf 6).map lp0).prod)⁻¹
  | l => lp0 l

@[expose] noncomputable def lp : ℕ → Equiv.Perm X
  | 8 => ((wordOf 8).map lp1).prod
  | 9 => (((wordOf 8).map lp1).prod)⁻¹
  | 10 => ((wordOf 10).map lp1).prod
  | 11 => (((wordOf 10).map lp1).prod)⁻¹
  | l => lp1 l

theorem lp_lt4 {l : ℕ} (hl : l < 4) : lp l = lp0 l := by
  rcases l with _ | _ | _ | _ | l <;> first | rfl | omega


theorem lp1_lt4 {l : ℕ} (hl : l < 4) : lp1 l = lp0 l := by
  rcases l with _ | _ | _ | _ | l <;> first | rfl | omega

theorem lp_lt8 {l : ℕ} (hl : l < 8) : lp l = lp1 l := by
  rcases l with _ | _ | _ | _ | _ | _ | _ | _ | l <;> first | rfl | omega

/-- inverse tables give inverse permutations -/
theorem inv_sem (F : Facts) {l l' : ℕ} (hl : l < 12) (hl' : l' < 12) {σ : Equiv.Perm X}
    (hσ : ∀ x : X, LJ l x.val = (σ x).val)
    (h1 : ∀ x < 1140000, LJ l (LJ l' x) = x) :
    ∀ x : X, LJ l' x.val = (σ⁻¹ x).val := by
  intro x
  have hx : (x : ℕ) < 1140000 := x.isLt
  have hz : LJ l' x.val < 1140000 := F.bnd l' hl' x.val hx
  have h := hσ ⟨LJ l' x.val, hz⟩
  have h2 : LJ l (LJ l' x.val) = x.val := h1 x.val hx
  have : σ ⟨LJ l' x.val, hz⟩ = x := Fin.ext (by rw [← h]; exact h2)
  have h3 : σ.symm x = ⟨LJ l' x.val, hz⟩ := (σ.symm_apply_eq).2 this.symm
  rw [Equiv.Perm.inv_def, h3]


theorem wA_sem {L : ℕ → Equiv.Perm X} {w : List ℕ}
    (hL : ∀ l ∈ w, ∀ x : X, LJ l x.val = (L l x).val) :
    ∀ x : X, wA w x.val = ((w.map L).prod x).val := by
  induction w with
  | nil => intro x; rfl
  | cons l w ih =>
    intro x
    have ih' := ih (fun l' hl' => hL l' (List.mem_cons_of_mem _ hl'))
    show LJ l (wA w x.val) = ((L l * (w.map L).prod) x).val
    rw [ih' x]
    exact hL l List.mem_cons_self _

theorem words_ok : (∀ l ∈ wordOf 4, l < 4) ∧ (∀ l ∈ wordOf 6, l < 4) ∧
    (∀ l ∈ wordOf 8, 4 ≤ l ∧ l < 8) ∧ (∀ l ∈ wordOf 10, 4 ≤ l ∧ l < 8) := by
  decide +kernel

theorem LJ_sem (F : Facts) : ∀ l < 12, ∀ x : X, LJ l x.val = (lp l x).val := by
  have hx : ∀ x : X, (x : ℕ) < 1140000 := fun x => x.isLt
  have s0 : ∀ x : X, LJ 0 x.val = (lp 0 x).val := fun x => by
    rw [(F.arch x.val (hx x)).1]; exact (arch_a0 x).symm
  have s2 : ∀ x : X, LJ 2 x.val = (lp 2 x).val := fun x => by
    rw [(F.arch x.val (hx x)).2.2]; exact (arch_a1 x).symm
  have s1 : ∀ x : X, LJ 1 x.val = (lp 1 x).val := fun x => by
    have := inv_sem F (l := 0) (l' := 1) (by norm_num) (by norm_num) (σ := lp 0) s0
      (fun y hy => (F.inv y hy).2.2.2.2.2.2.1)
    exact this x
  have s3 : ∀ x : X, LJ 3 x.val = (lp 3 x).val := fun x => by
    have := inv_sem F (l := 2) (l' := 3) (by norm_num) (by norm_num) (σ := lp 2) s2
      (fun y hy => (F.inv y hy).2.2.2.2.2.2.2.1)
    exact this x
  have base : ∀ l < 4, ∀ x : X, LJ l x.val = (lp l x).val := by
    intro l hl x
    rcases l with _ | _ | _ | _ | l
    · exact s0 x
    · exact s1 x
    · exact s2 x
    · exact s3 x
    · omega
  have s4 : ∀ x : X, LJ 4 x.val = (lp 4 x).val := fun x => by
    rw [F.word 4 (Or.inl rfl) x.val (hx x)]
    exact wA_sem (L := lp0) (fun l hl y => by
      have := base l (words_ok.1 l hl) y
      rwa [lp_lt4 (words_ok.1 l hl)] at this) x
  have s5 : ∀ x : X, LJ 5 x.val = (lp 5 x).val := fun x => by
    have := inv_sem F (l := 4) (l' := 5) (by norm_num) (by norm_num) (σ := lp 4) s4
      (fun y hy => (F.inv y hy).2.2.2.2.2.2.2.2.1)
    exact this x
  have s6 : ∀ x : X, LJ 6 x.val = (lp 6 x).val := fun x => by
    rw [F.word 6 (Or.inr (Or.inl rfl)) x.val (hx x)]
    exact wA_sem (L := lp0) (fun l hl y => by
      have := base l (words_ok.2.1 l hl) y
      rwa [lp_lt4 (words_ok.2.1 l hl)] at this) x
  have s7 : ∀ x : X, LJ 7 x.val = (lp 7 x).val := fun x => by
    have := inv_sem F (l := 6) (l' := 7) (by norm_num) (by norm_num) (σ := lp 6) s6
      (fun y hy => (F.inv y hy).2.2.2.2.2.2.2.2.2.1)
    exact this x
  have mid : ∀ l, 4 ≤ l → l < 8 → ∀ x : X, LJ l x.val = (lp1 l x).val := by
    intro l h1 h2 x
    have := (show ∀ l < 8, 4 ≤ l → ∀ x : X, LJ l x.val = (lp l x).val by
      intro l hl h4 x
      rcases l with _ | _ | _ | _ | _ | _ | _ | _ | l
      all_goals first | omega | skip
      · exact s4 x
      · exact s5 x
      · exact s6 x
      · exact s7 x) l h2 h1 x
    rwa [lp_lt8 h2] at this
  have s8 : ∀ x : X, LJ 8 x.val = (lp 8 x).val := fun x => by
    rw [F.word 8 (Or.inr (Or.inr (Or.inl rfl))) x.val (hx x)]
    exact wA_sem (L := lp1) (fun l hl y => mid l (words_ok.2.2.1 l hl).1 (words_ok.2.2.1 l hl).2 y) x
  have s9 : ∀ x : X, LJ 9 x.val = (lp 9 x).val := fun x => by
    have := inv_sem F (l := 8) (l' := 9) (by norm_num) (by norm_num) (σ := lp 8) s8
      (fun y hy => (F.inv y hy).2.2.2.2.2.2.2.2.2.2.1)
    exact this x
  have s10 : ∀ x : X, LJ 10 x.val = (lp 10 x).val := fun x => by
    rw [F.word 10 (Or.inr (Or.inr (Or.inr rfl))) x.val (hx x)]
    exact wA_sem (L := lp1) (fun l hl y => mid l (words_ok.2.2.2 l hl).1 (words_ok.2.2.2 l hl).2 y) x
  have s11 : ∀ x : X, LJ 11 x.val = (lp 11 x).val := fun x => by
    have := inv_sem F (l := 10) (l' := 11) (by norm_num) (by norm_num) (σ := lp 10) s10
      (fun y hy => (F.inv y hy).2.2.2.2.2.2.2.2.2.2.2)
    exact this x
  intro l hl x
  rcases l with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | l
  · exact s0 x
  · exact s1 x
  · exact s2 x
  · exact s3 x
  · exact s4 x
  · exact s5 x
  · exact s6 x
  · exact s7 x
  · exact s8 x
  · exact s9 x
  · exact s10 x
  · exact s11 x
  · omega

end CFSG.LeanEval.Ore.HNK
