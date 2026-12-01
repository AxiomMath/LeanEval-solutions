module

public import LeanEval.Ore.Sporadic.MHmat.MCo1Grp
public import LeanEval.Ore.Sporadic.MHmat.Elem
public import LeanEval.Ore.Sporadic.Local.XClassTab

/-!
# M H-Hmat: signed words in the generators of `xdataM0`, their images in Co1, and the assembly of `H_Hmat`
-/

public section

attribute [-instance] instCommGroupOfIsSimpleGroupOfIsNilpotent
  instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 1000000
set_option maxRecDepth 100000

namespace CFSG.LeanEval.Ore.M

open CFSG.Blueprint CFSG.Monster.Generated CFSG.LeanEval.Ore.Sporadic.Local.XCalc
  CFSG.LeanEval.Ore.Sporadic.Local

local notation "Mt" => Matrix (Fin 24) (Fin 24) (ZMod 2)

@[expose] noncomputable def letterC : ℕ → NativeSporadic.Co1
  | 0 => seedA
  | 1 => seedA⁻¹
  | 2 => seedB
  | 3 => seedB⁻¹
  | _ => 1

/-- evaluation of a word (codes `0 = A`, `1 = A⁻¹`, `2 = B`, `3 = B⁻¹`) in the native `Co1` -/
@[expose] noncomputable def evalWordCo1 (L : List ℕ) : NativeSporadic.Co1 := (L.map letterC).prod

theorem seedA_inv : seedA⁻¹ = seedA := inv_eq_of_mul_eq_one_right seedA_sq

theorem seedB_inv : seedB⁻¹ = seedB * seedB := inv_eq_of_mul_eq_one_right seedB_cube

theorem coe_epsC_letter (l : ℕ) : ((epsC (letterC l) : GL (Fin 24) (ZMod 2)) : Mt) =
    bitM24 (letterL24 l) := by
  match l with
  | 0 =>
    show (seedA : Mt) = _
    rw [coe_seedA, aMat_eq]; rfl
  | 1 =>
    show (((seedA⁻¹ : NativeSporadic.Co1)) : Mt) = _
    rw [seedA_inv, coe_seedA, aMat_eq]; rfl
  | 2 =>
    show (seedB : Mt) = _
    rw [coe_seedB, bMat_eq]; rfl
  | 3 =>
    show ((seedB⁻¹ : NativeSporadic.Co1) : Mt) = _
    rw [seedB_inv]
    show (seedB : Mt) * (seedB : Mt) = _
    rw [coe_seedB, bMat_eq, ← bitM_mulL24 _ _ len_B24]; rfl
  | n + 4 => exact (bitM_id24).symm

theorem coe_epsC_eval (L : List ℕ) :
    ((epsC (evalWordCo1 L) : GL (Fin 24) (ZMod 2)) : Mt) = bitM24 (wordL24 L) := by
  rw [bitM24_wordL24]
  induction L with
  | nil => simp [evalWordCo1]
  | cons l L ih =>
    simp only [evalWordCo1, List.map_cons, List.prod_cons, map_mul, Units.val_mul] at ih ⊢
    rw [ih, coe_epsC_letter]

theorem evalWordCo1_eq_of_wordL {L L' : List ℕ} (h : wordL24 L = wordL24 L') :
    evalWordCo1 L = evalWordCo1 L' := by
  apply epsC_injective
  apply Units.ext
  rw [coe_epsC_eval, coe_epsC_eval, h]

/-- the Co1-word of a signed word in the generators of `xdataM0` -/
@[expose] def flatM (w : SW 2) : List ℕ :=
  w.flatMap fun x => if (x.1 : ℕ) = 0 then [if x.2 then 1 else 0] else [if x.2 then 3 else 2]

theorem letter_memM (x : Fin 2 × Bool) : xdataM0.letter x ∈ HmatG := by
  unfold XData.letter
  split_ifs
  · exact HmatG.inv_mem (gHM_mem x.1)
  · exact gHM_mem x.1

theorem eval_memM (w : SW 2) : xdataM0.eval w ∈ HmatG := by
  induction w with
  | nil => exact HmatG.one_mem
  | cons x w ih =>
    simp only [XData.eval, List.map_cons, List.prod_cons] at ih ⊢
    exact HmatG.mul_mem (letter_memM x) ih

theorem letter_false (k : Fin 2) :
    (⟨xdataM0.letter (k, false), letter_memM (k, false)⟩ : HmatG) = ⟨xdataM0.gH k, gHM_mem k⟩ :=
  Subtype.ext (by simp [XData.letter])

theorem letter_true (k : Fin 2) :
    (⟨xdataM0.letter (k, true), letter_memM (k, true)⟩ : HmatG) =
      (⟨xdataM0.gH k, gHM_mem k⟩ : HmatG)⁻¹ :=
  Subtype.ext (by simp [XData.letter])

theorem eval_flat_00 : evalWordCo1 (flatM [((0 : Fin 2), false)]) = seedA := by
  simp [flatM, evalWordCo1, letterC]

theorem eval_flat_01 : evalWordCo1 (flatM [((0 : Fin 2), true)]) = seedA⁻¹ := by
  simp [flatM, evalWordCo1, letterC]

theorem eval_flat_10 : evalWordCo1 (flatM [((1 : Fin 2), false)]) = seedB := by
  simp [flatM, evalWordCo1, letterC]

theorem eval_flat_11 : evalWordCo1 (flatM [((1 : Fin 2), true)]) = seedB⁻¹ := by
  simp [flatM, evalWordCo1, letterC]

theorem thetaM_letter (x : Fin 2 × Bool) :
    thetaM ⟨xdataM0.letter x, letter_memM x⟩ = evalWordCo1 (flatM [x]) := by
  obtain ⟨k, b⟩ := x
  cases b
  · rw [letter_false]
    match k with
    | 0 => rw [eval_flat_00]; exact thetaM_gHM_zero
    | 1 => rw [eval_flat_10]; exact thetaM_gHM_one
  · rw [letter_true, map_inv]
    match k with
    | 0 => rw [eval_flat_01, thetaM_gHM_zero]
    | 1 => rw [eval_flat_11, thetaM_gHM_one]

theorem thetaM_eval (w : SW 2) :
    thetaM ⟨xdataM0.eval w, eval_memM w⟩ = evalWordCo1 (flatM w) := by
  induction w with
  | nil =>
    have : (⟨xdataM0.eval [], eval_memM []⟩ : HmatG) = 1 := rfl
    rw [this, map_one]; rfl
  | cons x w ih =>
    have e : (⟨xdataM0.eval (x :: w), eval_memM (x :: w)⟩ : HmatG) =
        ⟨xdataM0.letter x, letter_memM x⟩ * ⟨xdataM0.eval w, eval_memM w⟩ := by
      apply Subtype.ext
      show ((x :: w).map xdataM0.letter).prod = _
      rw [List.map_cons, List.prod_cons]; rfl
    rw [e, map_mul, ih, thetaM_letter]
    have : flatM (x :: w) = flatM [x] ++ flatM w := by
      simp [flatM, List.flatMap_cons]
    rw [this]
    simp [evalWordCo1, List.map_append, List.prod_append]

@[expose] def flip24 : ℕ → ℕ
  | 0 => 1
  | 1 => 0
  | 2 => 3
  | 3 => 2
  | l => l

/-- the inverse of a word -/
@[expose] def invW24 (L : List ℕ) : List ℕ := L.reverse.map flip24

theorem letterC_flip (l : ℕ) : letterC (flip24 l) = (letterC l)⁻¹ := by
  match l with
  | 0 => simp [flip24, letterC]
  | 1 => simp [flip24, letterC]
  | 2 => simp [flip24, letterC]
  | 3 => simp [flip24, letterC]
  | n + 4 => simp [flip24, letterC]

theorem evalWordCo1_append (L L' : List ℕ) :
    evalWordCo1 (L ++ L') = evalWordCo1 L * evalWordCo1 L' := by
  simp [evalWordCo1, List.map_append, List.prod_append]

theorem evalWordCo1_invW24 (L : List ℕ) : evalWordCo1 (invW24 L) = (evalWordCo1 L)⁻¹ := by
  simp only [evalWordCo1, invW24, List.map_reverse, List.map_map, Function.comp_def, letterC_flip]
  rw [List.prod_inv_reverse]
  simp [List.map_map, Function.comp_def]

/-- a conjugacy in `Co1` certified by row bitmasks -/
theorem conj_of_wordL24 (tw W R : List ℕ) (h : wordL24 (tw ++ W ++ invW24 tw) = wordL24 R) :
    IsConj (evalWordCo1 W) (evalWordCo1 R) := by
  refine isConj_iff.2 ⟨evalWordCo1 tw, ?_⟩
  have e : evalWordCo1 tw * evalWordCo1 W * (evalWordCo1 tw)⁻¹ =
      evalWordCo1 (tw ++ W ++ invW24 tw) := by
    rw [evalWordCo1_append, evalWordCo1_append, evalWordCo1_invW24]
  rw [e]
  exact evalWordCo1_eq_of_wordL h

/-- the Co1 side of the assembly: representatives of (all) classes and the cover -/
structure Co1Inputs (N : ℕ) where
  rep : Fin N → NativeSporadic.Co1
  cover : ∀ g : NativeSporadic.Co1, ∃ i, IsConj (rep i) g

/-- **HH-4 interface.** `θ[x,y]` is conjugate to `evalWordCo1 repW`, certified by row bitmasks. -/
theorem theta_conj_of_check (x y : SW 2) (tw repW : List ℕ)
    (h : wordL24 (tw ++ flatM (XData.wordC x y) ++ invW24 tw) = wordL24 repW) :
    ∃ hm : xdataM0.eval (XData.wordC x y) ∈ HmatG,
      IsConj (thetaM ⟨_, hm⟩) (evalWordCo1 repW) :=
  ⟨eval_memM _, by rw [thetaM_eval]; exact conj_of_wordL24 tw _ repW h⟩

/-- **HH-5.** Every element of `Hmat` is a commutator of `Gmat`, given per-class words. -/
theorem H_Hmat_of_classes {N : ℕ} (C : Co1Inputs N) (x y : Fin N → SW 2)
    (hconj : ∀ i, ∃ h : xdataM0.eval (XData.wordC (x i) (y i)) ∈ HmatG,
      IsConj (thetaM ⟨_, h⟩) (C.rep i))
    (hcls : ∀ i, ∀ v ∈ xdataM0.E, xdataM0.eval (XData.wordC (x i) (y i)) * v ∈
      commutatorSet Gmat) :
    ∀ g : HmatG, (g : Gmat) ∈ commutatorSet Gmat := by
  refine elem_mem_commutatorSet HmatG QmatG QmatG_le_HmatG thetaM thetaM_surjective thetaM_eq_one
    (fun i => ⟨xdataM0.eval (XData.wordC (x i) (y i)), eval_memM _⟩) (fun i v hv => hcls i v hv) ?_
  intro h
  obtain ⟨i, hi⟩ := C.cover (thetaM h)
  obtain ⟨hm, hc⟩ := hconj i
  exact ⟨i, hc.trans hi⟩

end CFSG.LeanEval.Ore.M
