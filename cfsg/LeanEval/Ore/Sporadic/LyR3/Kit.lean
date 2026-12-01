module

public import Certificates.Kernel.SporSch.Ly.Seven2189
public import CFSG.Sporadic.Schreier.LySevenProofBase
public import CFSG.Sporadic.Ly
public import LeanEval.Ore.Sporadic.Local.Absorb

/-!
# Ly: a word-check layer for `J` over the `K = G2(5)` alphabet

Letters `1..7` are `a, b, aStar 2, …, aStar 6` (the corpus generators of `lyH`), negative letters are inverses.
`pk w` is the packed `111 × 111` matrix of the word `w` (kernel arithmetic, `quickRfl`), `wd w : J` the group element.
Two words with equal packed matrices give equal elements; a word whose packed matrix differs from the identity is `≠ 1`.
-/

public section

set_option maxRecDepth 400000

namespace CFSG.LeanEval.Ore.LyR3.Kit

open CFSG.KC.Enum CFSG.KS CFSG.KC.Ord CFSG.KS.SporSch.LyM CFSG.KD.OrdLy
open CFSG.Sporadic.LySchreier.Native CFSG.Sporadic.He.Native CFSG.Sporadic.Ly.Native
open CertificateChecks.KernelSporSch CertificateChecks.KernelSporSch.LyBS
open CertificateChecks.KernelSporSch.LyBSF CertificateChecks.KernelSporSch.LySv
open CertificateChecks.KernelSporSch.LySvF
open CFSG.Sporadic.Ly CFSG.Sporadic.LySchreier

local notation "U" X:max => unpackL 111 12 1332 X

/-- packed matrix of a word over the `K`-alphabet -/
@[expose] noncomputable def pk (w : List Int) : Nat :=
  wordR 5 12 1332 111 8 L H CM RM (AFx 7) (AIx 7) ONE w

/-- the group element of a word over the `K`-alphabet -/
@[expose] noncomputable def wd (w : List Int) : J := evalWord aStar w

theorem repM_aStar_pair (j : ℕ) :
    RepM (U (AFx 7 j)) (aStar j) ∧ RepM (U (AIx 7 j)) (aStar j)⁻¹ := by
  have h := repM_asArr j
  have e : asArr = aStarArr (U B4) := by
    unfold asArr; rw [← b4_eq]
  rw [e] at h
  have hp := pairAt_rep7 as_rep j
  rw [hp] at h
  exact h

theorem pk_rep (w : List Int) : RepM (U (pk w)) (wd w) ∧ vld (pk w) = true := by
  have hg : ∀ i, (pairAt (aStarArr (U B4)) i).1 = U (AFx 7 i) := fun i => by
    rw [pairAt_rep7 as_rep i]
  have hgi : ∀ i, (pairAt (aStarArr (U B4)) i).2 = U (AIx 7 i) := fun i => by
    rw [pairAt_rep7 as_rep i]
  have hJ := repM_evalWordM (g := fun i => (pairAt (aStarArr (U B4)) i).1)
    (gi := fun i => (pairAt (aStarArr (U B4)) i).2) (gJ := aStar)
    (fun k => by rw [hg]; exact (repM_aStar_pair k).1)
    (fun k => by rw [hgi]; exact (repM_aStar_pair k).2) w
  have hW := wordFromM_eq (G := AFx 7) (GI := AIx 7)
    (g := fun i => (pairAt (aStarArr (U B4)) i).1) (gi := fun i => (pairAt (aStarArr (U B4)) i).2)
    consts (fun i => ⟨hg i, (vAFx le_rfl i).1⟩) (fun i => ⟨hgi i, (vAFx le_rfl i).2⟩) (hv vOne) w
  have e : evalWordM (fun i => (pairAt (aStarArr (U B4)) i).1)
      (fun i => (pairAt (aStarArr (U B4)) i).2) w =
      wordFromM (fun i => (pairAt (aStarArr (U B4)) i).1)
        (fun i => (pairAt (aStarArr (U B4)) i).2) (U ONE) w := by
    unfold evalWordM; rw [idE]
  refine ⟨?_, hW.2⟩
  rw [e, hW.1] at hJ
  exact hJ

theorem wd_eq_of_pk {w₁ w₂ : List Int} (h : Nat.beq (pk w₁) (pk w₂) = true) : wd w₁ = wd w₂ := by
  have h1 := pk_rep w₁
  have h2 := pk_rep w₂
  rw [Nat.eq_of_beq_eq_true h] at h1
  exact h1.1.unique h2.1

theorem wd_ne_of_pk {w₁ w₂ : List Int} (h' : Bool.not (Nat.beq (pk w₁) (pk w₂)) = true) :
    wd w₁ ≠ wd w₂ := by
  have h : Nat.beq (pk w₁) (pk w₂) = false := by simpa using h'
  intro heq
  have h1 := pk_rep w₁
  have h2 := pk_rep w₂
  have hd := diffMod5_eq consts (hv h1.2) (hv h2.2)
  rw [h] at hd
  simp only [Bool.not_false] at hd
  have hm : toMat 5 111 (U (pk w₁)) = toMat 5 111 (U (pk w₂)) := by
    rw [h1.1, h2.1, heq]
  unfold diffMod5 at hd
  simp only [List.any_eq_true, List.mem_range, bne_iff_ne, ne_eq] at hd
  obtain ⟨r, hr, c, hc, hne⟩ := hd
  have := congrFun (congrFun hm ⟨r, hr⟩) ⟨c, hc⟩
  simp only [toMat_apply] at this
  have h3 := (ZMod.natCast_eq_natCast_iff' _ _ 5).1 this
  exact hne (by simpa using h3)

/-! ### Word algebra -/

theorem wd_nil : wd [] = 1 := by simp [wd, evalWord]

theorem wd_append (w₁ w₂ : List Int) : wd (w₁ ++ w₂) = wd w₁ * wd w₂ := by
  simp [wd, evalWord, List.map_append, List.prod_append]

theorem letterVal_neg (g : ℕ → J) {l : Int} (hl : l ≠ 0) : letterVal g (-l) = (letterVal g l)⁻¹ := by
  unfold letterVal
  rcases lt_or_gt_of_ne hl with h | h
  · have h1 : ¬ 0 < l := by omega
    have h2 : 0 < -l := by omega
    rw [if_pos h2, if_neg h1, inv_inv]
  · have h1 : 0 < l := h
    have h2 : ¬ 0 < -l := by omega
    rw [if_neg h2, if_pos h1, neg_neg]

theorem wd_single (l : Int) : wd [l] = letterVal aStar l := by simp [wd, evalWord]

/-- inverse word -/
@[expose] def invW (w : List Int) : List Int := (w.reverse).map (fun l => -l)

theorem wd_invW (w : List Int) (hw : ∀ l ∈ w, l ≠ 0) : wd (invW w) = (wd w)⁻¹ := by
  induction w with
  | nil => simp [invW, wd_nil]
  | cons l w ih =>
    have hl : l ≠ 0 := hw l (by simp)
    have hw' : ∀ l ∈ w, l ≠ 0 := fun l' h => hw l' (by simp [h])
    have e : invW (l :: w) = invW w ++ [-l] := by simp [invW]
    have e2 : wd (l :: w) = wd [l] * wd w := by
      rw [← wd_append]; rfl
    rw [e, wd_append, ih hw', wd_single, letterVal_neg _ hl, e2, mul_inv_rev, wd_single]

theorem wd_replicate (l : Int) (n : ℕ) : wd (List.replicate n l) = (wd [l]) ^ n := by
  induction n with
  | zero => simp [wd_nil]
  | succ n ih =>
    rw [List.replicate_succ, show l :: List.replicate n l = [l] ++ List.replicate n l from rfl,
      wd_append, ih, pow_succ']

theorem orderOf_wd_of_prime {p : ℕ} (hp : p.Prime) {l : Int}
    (hpow : Nat.beq (pk (List.replicate p l)) (pk []) = true)
    (hne : Bool.not (Nat.beq (pk [l]) (pk [])) = true) : orderOf (wd [l]) = p := by
  haveI : Fact p.Prime := ⟨hp⟩
  refine orderOf_eq_prime ?_ ?_
  · rw [← wd_replicate]; rw [wd_eq_of_pk hpow, wd_nil]
  · intro h
    exact wd_ne_of_pk hne (by rw [h, wd_nil])

end CFSG.LeanEval.Ore.LyR3.Kit
