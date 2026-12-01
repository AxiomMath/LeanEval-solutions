module

public import LeanEval.Ore.Sporadic.Fi24Big.Net
public import LeanEval.Ore.Sporadic.Fi24Big.Label

/-!
# Fi24' compact tables: the instance `fi24Tab : Fi24Tables`

Relabelling `π` = the five swaps `(i, chainBase i)`; letter tables, trees and `pos` come from the
binary data (`Data`, `Lookup`); the agreement with the corpus is the kernel check `chkLetter`
(letters vs. Benes networks) and the local node checks `chkNode` (`Checks`).
-/

public section

namespace CFSG.LeanEval.Ore.Fi24S

open Equiv CFSG.KC.Enum CFSG.LeanEval.Ore.CertKitBig CFSG.Sporadic.Fi24 CFSG.Sporadic.Th
  CFSG.Sporadic.Th.Native CFSG.Perm CFSG.Perm.Native CFSG.Sporadic.Fi24.Native

attribute [-instance] instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

theorem nIf_beq (a b t e : Nat) :
    (Bool.rec (motive := fun _ => Nat) e t (Nat.beq a b)) = if a = b then t else e := by
  cases hb : Nat.beq a b
  · rw [if_neg]; exact Nat.ne_of_beq_eq_false hb
  · rw [if_pos]; exact Nat.eq_of_beq_eq_true hb

def piI (y : Nat) : Nat :=
  if y = 1 then 305530 else if y = 305530 then 1 else
  if y = 2 then 5604 else if y = 5604 then 2 else
  if y = 3 then 221549 else if y = 221549 then 3 else
  if y = 4 then 266275 else if y = 266275 then 4 else
  if y = 5 then 186844 else if y = 186844 then 5 else y

theorem piF_eq (y : Nat) : piF y = piI y := by
  unfold piF piI
  simp only [nIf_beq]

theorem piI_gen {y : Nat} (h1 : y ≠ 1) (h2 : y ≠ 305530) (h3 : y ≠ 2) (h4 : y ≠ 5604)
    (h5 : y ≠ 3) (h6 : y ≠ 221549) (h7 : y ≠ 4) (h8 : y ≠ 266275) (h9 : y ≠ 5) (h10 : y ≠ 186844) :
    piI y = y := by
  unfold piI
  rw [if_neg h1, if_neg h2, if_neg h3, if_neg h4, if_neg h5, if_neg h6, if_neg h7, if_neg h8,
    if_neg h9, if_neg h10]

theorem piI_invol (y : Nat) : piI (piI y) = y := by
  rcases (by omega : y = 1 ∨ y = 305530 ∨ y = 2 ∨ y = 5604 ∨ y = 3 ∨ y = 221549 ∨ y = 4 ∨
      y = 266275 ∨ y = 5 ∨ y = 186844 ∨ (y ≠ 1 ∧ y ≠ 305530 ∧ y ≠ 2 ∧ y ≠ 5604 ∧ y ≠ 3 ∧
      y ≠ 221549 ∧ y ≠ 4 ∧ y ≠ 266275 ∧ y ≠ 5 ∧ y ≠ 186844)) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩
  all_goals first
    | (rw [piI_gen h1 h2 h3 h4 h5 h6 h7 h8 h9 h10, piI_gen h1 h2 h3 h4 h5 h6 h7 h8 h9 h10])
    | decide

theorem piI_lt {y : Nat} (hy : y < 306936) : piI y < 306936 := by
  unfold piI
  split_ifs <;> omega

def piFin (y : Fin 306936) : Fin 306936 := ⟨piI y.val, piI_lt y.2⟩

theorem piFin_invol : Function.Involutive piFin := fun y => Fin.ext (piI_invol y.val)

noncomputable def piP : Perm (Fin 306936) := piFin_invol.toPerm piFin

theorem app_piP {y : Nat} (hy : y < 306936) : app piP y = piI y := by
  unfold app
  rw [dif_pos hy]
  rfl

theorem piP_inv : piP⁻¹ = piP := by
  ext y
  rfl

theorem hπ_ok : ∀ i < 6, app piP (chainBase[i]!) = i := by
  intro i hi
  have h : ∀ j < 6, chainBase[j]! = [0, 305530, 5604, 221549, 266275, 186844][j]! := by
    intro j hj; interval_cases j <;> decide
  rw [h i hi]
  have hlt : [0, 305530, 5604, 221549, 266275, 186844][i]! < 306936 := by
    interval_cases i <;> decide
  rw [app_piP hlt]
  interval_cases i <;> decide

/-- **The Fi24' tables**, given the kernel check of the letters against the Benes networks. -/
@[expose] noncomputable def fi24Tab (hL : ∀ l < 26, chkLetter l = true) (D0 : ℕ → ℕ)
    (hD0 : ∀ r < 306936, D0 r = app piP (tNat (app piP⁻¹ r))) : Fi24Tables where
  π := piP
  hπ := hπ_ok
  Lt := Ltf
  cnt := cntF
  par := fun i k => Nat.shiftRight (PLf i k) 5
  lab := fun i k => Nat.land (PLf i k) 31
  pos := POSf
  D0 := D0
  h_D0 := hD0
  h_letter := by
    intro l hl x hx
    have hx' : piI x < 306936 := piI_lt hx
    have e1 : app piP⁻¹ x = piI x := by rw [piP_inv, app_piP hx]
    rw [e1]
    have e2 : ap CFSG.Sporadic.Fi24.letters[l]! (piI x) = Lc l (piI x) := by
      rw [(CertificateChecks.KernelFi24OrbL.letters_LN l hl (piI x) hx'),
        (Lc_eq hl (hL l hl) hx').symm]
    rw [e2]
    have e3 : Lc l (piI x) < 306936 := by
      rw [Lc_eq hl (hL l hl) hx']; exact CFSG.KD.Fi24Base.LN_lt hl hx'
    rw [app_piP e3]
    simp only [Ltf, piF_eq]
  hcnt := by
    intro i hi
    interval_cases i <;> decide

theorem blt_true {a b : Nat} (h : Nat.blt a b = true) : a < b := by
  rw [Nat.blt_eq] at h; exact h

theorem recF (e t : Bool) : (Bool.rec (motive := fun _ => Bool) e t false) = e := rfl

theorem recT (e t : Bool) : (Bool.rec (motive := fun _ => Bool) e t true) = t := rfl

theorem chkNode_spec {i k : Nat} (h : chkNode i k = true) :
    (k = 0 → PTf i k = i) ∧
    (0 < k → Nat.shiftRight (PLf i k) 5 < k ∧ Nat.land (PLf i k) 31 < 26 ∧
      PTf i k = Ltf (Nat.land (PLf i k) 31) (PTf i (Nat.shiftRight (PLf i k) 5)) ∧
      POSf i (PTf i k) = k ∧ ∀ j < i, Ltf (Nat.land (PLf i k) 31) j = j) := by
  unfold chkNode at h
  refine ⟨fun hk => ?_, fun hk => ?_⟩
  · subst hk
    rw [show Nat.beq 0 0 = true from rfl] at h
    dsimp only at h
    exact Nat.eq_of_beq_eq_true h
  · have hb : Nat.beq k 0 = false := by
      cases e : Nat.beq k 0
      · rfl
      · exact absurd (Nat.eq_of_beq_eq_true e) (by omega)
    rw [hb] at h
    dsimp only at h
    obtain ⟨a, h4⟩ := bAnd_true h
    obtain ⟨b, h5⟩ := bAnd_true h4
    obtain ⟨c, h6⟩ := bAnd_true h5
    obtain ⟨d, h7⟩ := bAnd_true h6
    refine ⟨blt_true a, blt_true b, Nat.eq_of_beq_eq_true c, Nat.eq_of_beq_eq_true d, ?_⟩
    intro j hj
    exact Nat.eq_of_beq_eq_true (allN_true h7 j hj)

theorem pos_root : ∀ i < 6, POSf i i = 0 := by decide +kernel

section
variable (hL : ∀ l < 26, chkLetter l = true) (key : ∀ i < 6, ∀ k < cntF i, chkNode i k = true)
  (D0 : ℕ → ℕ) (hD0 : ∀ r < 306936, D0 r = app piP (tNat (app piP⁻¹ r)))
include key

theorem tab_shape : ∀ i < 6, ∀ k < cntF i, 0 < k → Nat.shiftRight (PLf i k) 5 < k ∧
    Nat.land (PLf i k) 31 < 26 := fun i hi k hk hk0 => by
  obtain ⟨_, h⟩ := chkNode_spec (key i hi k hk)
  exact ⟨(h hk0).1, (h hk0).2.1⟩

theorem tab_rec : ∀ i < 6, ∀ k < cntF i, 0 < k → ∀ x,
    (fi24Tab hL D0 hD0).tree.tev i k x = Ltf (Nat.land (PLf i k) 31)
      ((fi24Tab hL D0 hD0).tree.tev i (Nat.shiftRight (PLf i k) 5) x) := by
  intro i hi k hk hk0 x
  exact tree_tev_pos (fi24Tab hL D0 hD0).tree i
    (fun k hk h0 => (tab_shape key i hi k hk h0).1) hk hk0 x

/-- the node points of the tables are the packed ones -/
theorem tab_PT : ∀ i < 6, ∀ k < cntF i, (fi24Tab hL D0 hD0).PT i k = PTf i k := by
  intro i hi k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro hk
    by_cases h0 : k = 0
    · subst h0
      exact ((chkNode_spec (key i hi 0 hk)).1 rfl).symm
    · obtain ⟨hp, _⟩ := tab_shape key i hi k hk (by omega)
      obtain ⟨_, h⟩ := chkNode_spec (key i hi k hk)
      show (fi24Tab hL D0 hD0).tree.tev i k i = _
      rw [tab_rec hL key D0 hD0 i hi k hk (by omega)]
      have := ih _ hp (by omega)
      change (fi24Tab hL D0 hD0).tree.tev i _ i = _ at this
      rw [this]
      exact (h (by omega)).2.2.1.symm

end

theorem checks_of_chk (hL : ∀ l < 26, chkLetter l = true)
    (key : ∀ i < 6, ∀ k < cntF i, chkNode i k = true) (D0 : ℕ → ℕ)
    (hD0 : ∀ r < 306936, D0 r = app piP (tNat (app piP⁻¹ r))) : (fi24Tab hL D0 hD0).Checks := by
  have shape := tab_shape key
  have hrec := tab_rec hL key D0 hD0
  refine ⟨?_, ?_, ?_⟩
  · intro i hi k hk hk0
    exact shape i hi k hk hk0
  · intro i hi k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro hk j hj
      by_cases h0 : k = 0
      · subst h0; rfl
      · obtain ⟨hp, _⟩ := shape i hi k hk (by omega)
        obtain ⟨_, h⟩ := chkNode_spec (key i hi k hk)
        rw [hrec i hi k hk (by omega), ih _ hp (by omega) j hj]
        exact (h (by omega)).2.2.2.2 j hj
  · intro i hi k hk
    show POSf i ((fi24Tab hL D0 hD0).PT i k) = k
    rw [tab_PT hL key D0 hD0 i hi k hk]
    by_cases h0 : k = 0
    · subst h0
      rw [(chkNode_spec (key i hi 0 hk)).1 rfl]; exact pos_root i hi
    · exact ((chkNode_spec (key i hi k hk)).2 (by omega)).2.2.2.1

end CFSG.LeanEval.Ore.Fi24S
