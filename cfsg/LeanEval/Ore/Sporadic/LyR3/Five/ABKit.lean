module

public import LeanEval.Ore.Sporadic.LyR3.Kit
public import Certificates.Kernel.SporSch.Ly.Five8130
public import CFSG.RankThree.PartOne.KS.LyFiveY
import CFSG.Certificates.Kernel.Common.Harness

/-!
# Ly 5: a word-check layer over the alphabet `A, B, V0..V3` of `M = <A,B>`

Letters `1, 2` are `lyFiveAJ, lyFiveBJ`, letters `3..6` are `lyFiveVJ 0..3`; negative letters are inverses.
`evP w` is the packed `111 × 111` matrix of the word, `evJ w : J` the group element.
-/

public section

set_option maxRecDepth 400000

namespace CFSG.LeanEval.Ore.LyR3.AB

open CFSG.KC.Enum CFSG.KS CFSG.KC.Ord CFSG.KS.SporSch.LyM CFSG.KD.OrdLy
open CFSG.Sporadic.LySchreier.Native CFSG.Sporadic.He.Native CFSG.Sporadic.Ly.Native
open CertificateChecks.KernelSporSch CertificateChecks.KernelSporSch.LyBS
open CertificateChecks.KernelSporSch.LyBSF
open CertificateChecks.KernelSporSch.LyFL
open CFSG.Sporadic.Ly CFSG.Sporadic.LySchreier CFSG.RankThree.Native CFSG.RankThree.PartOne.LyFive

local notation "U" X:max => unpackL 111 12 1332 X

/-- packed matrix of a letter -/
@[expose] noncomputable def lp (l : Int) : Nat :=
  if l = 1 then D.AA else if l = -1 then D.AI else if l = 2 then D.BB else if l = -2 then D.BI
  else if l = 3 then D.V0 else if l = 4 then D.V1 else if l = 5 then D.V2 else if l = 6 then D.V3
  else if l = -3 then pw D.V0 4 else if l = -4 then pw D.V1 4 else if l = -5 then pw D.V2 4
  else if l = -6 then pw D.V3 4 else ONE

/-- group element of a letter -/
@[expose] noncomputable def lv (l : Int) : J :=
  if l = 1 then lyFiveAJ else if l = -1 then lyFiveAJ⁻¹ else if l = 2 then lyFiveBJ
  else if l = -2 then lyFiveBJ⁻¹ else if l = 3 then lyFiveVJ 0 else if l = 4 then lyFiveVJ 1
  else if l = 5 then lyFiveVJ 2 else if l = 6 then lyFiveVJ 3 else if l = -3 then (lyFiveVJ 0)⁻¹
  else if l = -4 then (lyFiveVJ 1)⁻¹ else if l = -5 then (lyFiveVJ 2)⁻¹
  else if l = -6 then (lyFiveVJ 3)⁻¹ else 1

@[expose] noncomputable def evP (w : List Int) : Nat := w.foldl (fun acc l => mul acc (lp l)) ONE

@[expose] noncomputable def evJ (w : List Int) : J := (w.map lv).prod

theorem repM_V (i : Fin 4) : RepM (U (V i.val)) (lyFiveVJ i) ∧ vld (V i.val) = true := by
  obtain ⟨e, v⟩ := v_eq i
  refine ⟨?_, v⟩
  rw [← e]
  exact (lyMatHom_VJ i).symm

theorem repM_A : RepM (U D.AA) lyFiveAJ := by
  have : RepM lyFiveAArr lyFiveAJ := (lyMatHom_AJ).symm
  rwa [aa_eq] at this

theorem repM_B : RepM (U D.BB) lyFiveBJ := by
  have : RepM lyFiveBArr lyFiveBJ := (lyMatHom_BJ).symm
  rwa [bb_eq] at this

theorem repM_pow {X : Mat} {g : J} (hX : RepM X g) (n : ℕ) : RepM (powM 5 111 X n) (g ^ n) := by
  unfold RepM at *
  rw [toMat_powM, hX, mat_pow']

theorem repM_Ai : RepM (U D.AI) lyFiveAJ⁻¹ := by
  have h := repM_pow repM_A 24
  rw [(powE vAA 24).1, pw_ai, ← lyFiveAJ_inv] at h
  exact h

theorem repM_Bi : RepM (U D.BI) lyFiveBJ⁻¹ := by
  have h := repM_pow repM_B 7
  rw [(powE vBB 7).1, pw_bi, ← lyFiveBJ_inv] at h
  exact h

theorem vAI : vld D.AI = true := by
  have := (powE vAA 24).2
  rwa [pw_ai] at this

theorem vBI : vld D.BI = true := by
  have := (powE vBB 7).2
  rwa [pw_bi] at this

theorem V_inv (i : Fin 4) : (lyFiveVJ i)⁻¹ = lyFiveVJ i ^ 4 := by
  have h := lyFiveQRelJ.v5 i
  rw [inv_eq_iff_mul_eq_one, ← pow_succ']
  exact h

theorem repM_Vi (i : Fin 4) :
    RepM (U (pw (V i.val) 4)) (lyFiveVJ i)⁻¹ ∧ vld (pw (V i.val) 4) = true := by
  obtain ⟨h, v⟩ := repM_V i
  have h4 := repM_pow h 4
  rw [(powE v 4).1, ← V_inv] at h4
  exact ⟨h4, (powE v 4).2⟩

/-- the valid letters -/
@[expose] def validL : List Int := [1, -1, 2, -2, 3, -3, 4, -4, 5, -5, 6, -6]

theorem lp_rep {l : Int} (hl : l ∈ validL) : RepM (U (lp l)) (lv l) ∧ vld (lp l) = true := by
  have hl' : l = 1 ∨ l = -1 ∨ l = 2 ∨ l = -2 ∨ l = 3 ∨ l = -3 ∨ l = 4 ∨ l = -4 ∨ l = 5 ∨ l = -5 ∨
      l = 6 ∨ l = -6 := by simpa [validL] using hl
  rcases hl' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨repM_A, vAA⟩
  · exact ⟨repM_Ai, vAI⟩
  · exact ⟨repM_B, vBB⟩
  · exact ⟨repM_Bi, vBI⟩
  · exact repM_V 0
  · exact repM_Vi 0
  · exact repM_V 1
  · exact repM_Vi 1
  · exact repM_V 2
  · exact repM_Vi 2
  · exact repM_V 3
  · exact repM_Vi 3

theorem evP_rep {w : List Int} (hw : ∀ l ∈ w, l ∈ validL) :
    RepM (U (evP w)) (evJ w) ∧ vld (evP w) = true := by
  unfold evP evJ
  suffices H : ∀ (w : List Int), (∀ l ∈ w, l ∈ validL) → ∀ (X : Nat) (g : J), RepM (U X) g →
      vld X = true →
      RepM (U (w.foldl (fun acc l => mul acc (lp l)) X)) (g * (w.map lv).prod) ∧
        vld (w.foldl (fun acc l => mul acc (lp l)) X) = true by
    have h1 : RepM (U ONE) 1 := by rw [← idE]; exact repM_id
    have := H w hw ONE 1 h1 vOne
    rwa [one_mul] at this
  intro w
  induction w with
  | nil => intro _ X g hX vX; rw [List.foldl_nil, List.map_nil, List.prod_nil, mul_one]; exact ⟨hX, vX⟩
  | cons l w ih =>
    intro hw X g hX vX
    obtain ⟨hl, vl⟩ := lp_rep (hw l (List.mem_cons_self ..))
    have := ih (fun l' hl' => hw l' (List.mem_cons_of_mem _ hl')) (mul X (lp l)) (g * lv l)
      (by rw [← mulE vX vl]; exact RepM.mul hX hl) (mulV vX vl)
    rw [List.foldl_cons, List.map_cons, List.prod_cons, ← mul_assoc]
    exact this

theorem evJ_eq_of_beq {w₁ w₂ : List Int} (h₁ : ∀ l ∈ w₁, l ∈ validL) (h₂ : ∀ l ∈ w₂, l ∈ validL)
    (h : Nat.beq (evP w₁) (evP w₂) = true) : evJ w₁ = evJ w₂ := by
  have a1 := evP_rep h₁
  have a2 := evP_rep h₂
  rw [Nat.eq_of_beq_eq_true h] at a1
  exact a1.1.unique a2.1

theorem evJ_ne_of_beq {w₁ w₂ : List Int} (h₁ : ∀ l ∈ w₁, l ∈ validL) (h₂ : ∀ l ∈ w₂, l ∈ validL)
    (h' : Bool.not (Nat.beq (evP w₁) (evP w₂)) = true) : evJ w₁ ≠ evJ w₂ := by
  have h : Nat.beq (evP w₁) (evP w₂) = false := by simpa using h'
  intro heq
  have a1 := evP_rep h₁
  have a2 := evP_rep h₂
  have hd := diffMod5_eq consts (hv a1.2) (hv a2.2)
  rw [h] at hd
  simp only [Bool.not_false] at hd
  have hm : toMat 5 111 (U (evP w₁)) = toMat 5 111 (U (evP w₂)) := by
    rw [a1.1, a2.1, heq]
  unfold diffMod5 at hd
  simp only [List.any_eq_true, List.mem_range, bne_iff_ne, ne_eq] at hd
  obtain ⟨r, hr, c, hc, hne⟩ := hd
  have := congrFun (congrFun hm ⟨r, hr⟩) ⟨c, hc⟩
  simp only [toMat_apply] at this
  have h3 := (ZMod.natCast_eq_natCast_iff' _ _ 5).1 this
  exact hne (by simpa using h3)

theorem evJ_append (w₁ w₂ : List Int) : evJ (w₁ ++ w₂) = evJ w₁ * evJ w₂ := by
  simp [evJ, List.map_append, List.prod_append]

theorem evJ_nil : evJ [] = 1 := by simp [evJ]

theorem lv_neg {l : Int} (hl : l ∈ validL) : lv (-l) = (lv l)⁻¹ := by
  have hl' : l = 1 ∨ l = -1 ∨ l = 2 ∨ l = -2 ∨ l = 3 ∨ l = -3 ∨ l = 4 ∨ l = -4 ∨ l = 5 ∨ l = -5 ∨
      l = 6 ∨ l = -6 := by simpa [validL] using hl
  rcases hl' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    first | rfl | exact (inv_inv _).symm

end CFSG.LeanEval.Ore.LyR3.AB
