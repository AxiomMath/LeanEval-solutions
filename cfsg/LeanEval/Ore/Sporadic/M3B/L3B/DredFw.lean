module

public import LeanEval.Ore.Sporadic.M3B.L3B.L3Bres9NF5Reps
public import LeanEval.Ore.Sporadic.M3B.L3B.L3Bres9NF5Hy
public import LeanEval.Ore.Sporadic.M3B.L3B.H9Cert

/-!
# Framework for the `Dred` leaf: tree certificates for subgroup orders

A *tree certificate* lists `N` elements `E 0, …, E (N-1)` (packed matrix codes) generated from the
root `r` by `stepC` along a spanning tree (`par`, `lab`), together with a permutation `perm` listing
them in strictly increasing order of code (hence they are pairwise distinct).  The elements are
stored in chunks of `32` (`eltAt`) and are recomputed in the kernel (`buildTab`).

Applications:
* `tree_K`: if all steps stay in a subgroup `S`, then `N ≤ |S|`, and `S` is exactly the list when
  `|S| ≤ N`;
* `tree_orbit`: conjugates of `A` by `Hy` give `N · |C_{Hy}(A)| ≤ |Hy|`.
-/

@[expose] public section

set_option linter.unusedSectionVars false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

attribute [-instance] instCommGroupOfIsSimpleGroupOfIsNilpotent
  instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

namespace CFSG.LeanEval.Ore.M

open CFSG.Monster.Generated CFSG.Monster.Existence CFSG.AGLEmbedding.Norton.MON5_7 CFSG.Open
  CFSG.HardMathSupport.Timmesfeld.SporadicBalance.ThreeBNF CFSG.LeanEval.Ore.M3B
open scoped Matrix
open CFSG.LeanEval.Ore.M3B.N3

/-- base of the matrix codes -/
def EB : ℕ := 2 ^ 1008

/-- base-`8192` digit -/
def dg (T j : ℕ) : ℕ := CFSG.LeanEval.Ore.Sporadic.digit 8192 T j

/-- element `j` of a chunked table (chunks of `32` elements) -/
def eltAt (L : List ℕ) (j : ℕ) : ℕ :=
  CFSG.LeanEval.Ore.Sporadic.digit EB (L.getD (j / 32) 0) (j % 32)

/-- compute the chunked table of the tree with root `r`, step `stepC`, parents `P` and labels `Lb`
(packed base-`8192` digits) -/
def buildTab (r : ℕ) (stepC : ℕ → ℕ → ℕ) (P Lb N : ℕ) : List ℕ :=
  let st := (List.range N).foldl (fun (st : List ℕ × ℕ) n =>
    let get := fun j => if j / 32 < st.1.length then
        CFSG.LeanEval.Ore.Sporadic.digit EB (st.1.getD (j / 32) 0) (j % 32)
      else CFSG.LeanEval.Ore.Sporadic.digit EB st.2 (j % 32)
    let e := if n = 0 then r else stepC (get (dg P n)) (dg Lb n)
    let cur := st.2 + e * EB ^ (n % 32)
    if n % 32 = 31 then (st.1 ++ [cur], 0) else (st.1, cur)) ([], 0)
  st.1 ++ [st.2]

/-- the tree certificate -/
def TreeChk (r : ℕ) (stepC : ℕ → ℕ → ℕ) (nl N : ℕ) (E par lab perm : ℕ → ℕ) : Prop :=
  E 0 = r ∧ (∀ n < N, 0 < n → par n < n ∧ lab n < nl ∧ E n = stepC (E (par n)) (lab n)) ∧
  (∀ i < N, perm i < N) ∧ ∀ i < N - 1, E (perm i) < E (perm (i + 1))

instance (r : ℕ) (stepC : ℕ → ℕ → ℕ) (nl N : ℕ) (E par lab perm : ℕ → ℕ) :
    Decidable (TreeChk r stepC nl N E par lab perm) := by
  unfold TreeChk; infer_instance

theorem tree_reach {Q : GLt → Prop} {stepF : GLt → ℕ → GLt} {stepC : ℕ → ℕ → ℕ} {r nl N : ℕ}
    {E par lab perm : ℕ → ℕ}
    (hroot : ∃ x, Q x ∧ cMat (x : Mat) = r)
    (hstep : ∀ l < nl, ∀ x, Q x →
      Q (stepF x l) ∧ cMat ((stepF x l : GLt) : Mat) = stepC (cMat (x : Mat)) l)
    (h : TreeChk r stepC nl N E par lab perm) :
    ∀ n < N, ∃ x, Q x ∧ cMat (x : Mat) = E n := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn
    rcases Nat.eq_zero_or_pos n with rfl | h0
    · rw [h.1]; exact hroot
    · obtain ⟨hp, hl, he⟩ := h.2.1 n hn h0
      obtain ⟨x, hx, hxc⟩ := ih _ hp (by omega)
      obtain ⟨hq, hc⟩ := hstep _ hl x hx
      exact ⟨stepF x (lab n), hq, by rw [hc, hxc, he]⟩

theorem tree_mono {N : ℕ} {f : ℕ → ℕ} (h : ∀ i < N - 1, f i < f (i + 1)) :
    ∀ a b, a < b → b < N → f a < f b := by
  intro a b hab hb
  induction b, hab using Nat.le_induction with
  | base => exact h a (by omega)
  | succ b hab ih => exact (ih (by omega)).trans (h b (by omega))

/-- a tree certificate gives an injective family of `N` elements with the listed codes -/
theorem tree_inj {Q : GLt → Prop} {stepF : GLt → ℕ → GLt} {stepC : ℕ → ℕ → ℕ} {r nl N : ℕ}
    {E par lab perm : ℕ → ℕ}
    (hroot : ∃ x, Q x ∧ cMat (x : Mat) = r)
    (hstep : ∀ l < nl, ∀ x, Q x →
      Q (stepF x l) ∧ cMat ((stepF x l : GLt) : Mat) = stepC (cMat (x : Mat)) l)
    (h : TreeChk r stepC nl N E par lab perm) :
    ∃ g : Fin N → GLt, (∀ i, Q (g i)) ∧ (∀ i : Fin N, cMat ((g i : GLt) : Mat) = E (perm i)) ∧
      Function.Injective g := by
  have hr := tree_reach hroot hstep h
  choose! f hfQ hfc using hr
  have hp := h.2.2.1
  have hmono := tree_mono h.2.2.2
  refine ⟨fun i => f (perm i), fun i => hfQ _ (hp i i.2), fun i => hfc _ (hp i i.2), ?_⟩
  intro a b hab
  have h1 : f (perm a) = f (perm b) := hab
  have h2 : E (perm a) = E (perm b) := by
    rw [← hfc _ (hp a a.2), ← hfc _ (hp b b.2), h1]
  by_contra hne
  rcases lt_or_gt_of_ne (fun h => hne (Fin.ext h) : (a : ℕ) ≠ b) with h3 | h3
  · exact absurd h2 (ne_of_lt (hmono a b h3 b.2))
  · exact absurd h2 (ne_of_gt (hmono b a h3 a.2))

/-- tree certificate for a subgroup `S`: `N ≤ |S|`, every listed code is attained in `S`, and if
`|S| ≤ N` then every element of `S` is listed. -/
theorem tree_K {S : Subgroup GLt} {stepC : ℕ → ℕ → ℕ} {stepF : GLt → ℕ → GLt} {nl N : ℕ}
    {E par lab perm : ℕ → ℕ}
    (hstep : ∀ l < nl, ∀ x, x ∈ S →
      stepF x l ∈ S ∧ cMat ((stepF x l : GLt) : Mat) = stepC (cMat (x : Mat)) l)
    (h : TreeChk cId stepC nl N E par lab perm) :
    (∀ n < N, ∃ x ∈ S, cMat (x : Mat) = E n) ∧ N ≤ Nat.card S ∧
      (Nat.card S ≤ N → ∀ x ∈ S, ∃ n < N, cMat (x : Mat) = E n) := by
  have hroot : ∃ x, x ∈ S ∧ cMat (x : Mat) = cId :=
    ⟨1, S.one_mem, by rw [Units.val_one]; exact cId_ok⟩
  refine ⟨tree_reach hroot hstep h, ?_⟩
  obtain ⟨g, hgS, hgc, hginj⟩ := tree_inj hroot hstep h
  let g' : Fin N → S := fun i => ⟨g i, hgS i⟩
  have hinj : Function.Injective g' := fun a b hab => hginj (congrArg Subtype.val hab)
  refine ⟨by simpa using Nat.card_le_card_of_injective g' hinj, fun hc x hx => ?_⟩
  have hbij := hinj.bijective_of_nat_card_le (by simpa using hc)
  obtain ⟨i, hi⟩ := hbij.2 ⟨x, hx⟩
  refine ⟨perm i, h.2.2.1 i i.2, ?_⟩
  have : (g i : GLt) = x := congrArg Subtype.val hi
  rw [← this, hgc]

end CFSG.LeanEval.Ore.M
