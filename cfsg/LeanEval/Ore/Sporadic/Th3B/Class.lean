module

public import LeanEval.Ore.Sporadic.Th3B.Gens

/-!
# Th, 3B: the centraliser upper bound from distinct conjugates

For `g = ev LX gw` with `g^e = zJ`: if `cj` lists conjugator words (encoded as sentinel-coded naturals) whose
conjugates `T g T⁻¹` have strictly increasing keys (images of the base points `PS`), then
`cj.length * |C_J(g)| ≤ 472392`.
-/

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

public section

namespace CFSG.LeanEval.Ore.Th3B

open CertificateChecks.KernelThCent CFSG.Sporadic.Th CFSG.Sporadic.Th.Kernel CFSG.KC.Th CFSG.KC.Th.BigS CFSG.KC.ThCent
  CFSG.KC.Th.Spec CFSG.KC.Th.Spec.FwdRel CFSG.SectionRank.Native CFSG.HardMathSupport.Timmesfeld.SporadicBalance
  CFSG.HardMathSupport.Timmesfeld.SporadicBalance.ThSlp CFSG.KD

local notation "𝕄" g:max =>
  ((Subtype.val g : GL (Fin 248) (ZMod 2)) : Matrix (Fin 248) (Fin 248) (ZMod 2))

/-- the word coded by `n`: letters are the bits below the top (sentinel) bit -/
@[expose] def decW (n : Nat) : List Nat := (List.range (Nat.log2 n)).map fun i => (n >>> i) &&& 1

theorem decW_lt (n : Nat) : ∀ l ∈ decW n, l < 2 := by
  intro l hl
  simp only [decW, List.mem_map] at hl
  obtain ⟨i, -, rfl⟩ := hl
  have : (n >>> i) &&& 1 ≤ 1 := Nat.and_le_right
  omega

@[expose] def PS : List Nat := [0, 1, 2, 4]

@[expose] def TP (l p : Nat) : Nat := look (PT l) p
@[expose] def TQ (l p : Nat) : Nat := look (QT l) p

@[expose] def cfun (TG n p : Nat) : Nat := Act.ap TQ (decW n).reverse (look TG (Act.ap TP (decW n) p))

@[expose] def packK (l : List Nat) : Nat := l.foldr (fun x a => x + 1024 * a) 0

@[expose] def keyOf (TG n : Nat) : Nat := packK (PS.map (cfun TG n))

@[expose] def incr : List Nat → Bool
  | a :: b :: t => Nat.blt a b && incr (b :: t)
  | _ => true

theorem incr_lt : ∀ (t : List Nat) (a : Nat), incr (a :: t) = true → ∀ x ∈ t, a < x
  | [], a, _, x, hx => by simp at hx
  | b :: t, a, h, x, hx => by
    simp only [incr, Bool.and_eq_true, Nat.blt_eq] at h
    rcases List.mem_cons.1 hx with rfl | hx
    · exact h.1
    · exact lt_trans h.1 (incr_lt t b h.2 x hx)

theorem incr_pairwise : ∀ (l : List Nat), incr l = true → l.Pairwise (· < ·)
  | [], _ => List.Pairwise.nil
  | a :: t, h => by
    refine List.Pairwise.cons (incr_lt t a h) (incr_pairwise t ?_)
    cases t with
    | nil => rfl
    | cons b t => simp only [incr, Bool.and_eq_true] at h; exact h.2

theorem ev_comm_z (w : List Nat) (hw : ∀ l ∈ w, l < 2) :
    Act.ev cJ w * ThCent.zJ = ThCent.zJ * Act.ev cJ w := by
  induction w with
  | nil => simp [Act.ev]
  | cons l w ih =>
    rw [Act.ev_cons, mul_assoc, ih (fun l' hl' => hw l' (List.mem_cons_of_mem _ hl')),
      ← mul_assoc, comm_cz l (hw l List.mem_cons_self), mul_assoc]

theorem ev_LX_lt : ∀ w : List Nat, (∀ l ∈ w, l < 2) → True := fun _ _ => trivial

theorem pow_eq_zJ (gw : List Nat) (e : Nat) (he : e < 64)
    (hpow : Nat.beq (powS (evN gw) e ThS.ONE) ZN = true) :
    Act.ev LX gw ^ e = ThCent.zJ := by
  apply M_inj
  have h := pkMat_powS (evN gw) e ThS.ONE
  rw [pkMat_one hkC, Matrix.one_mul, Nat.eq_of_beq_eq_true hpow] at h
  rw [mat_pow, mat_ev, mat_zJ', ← h]

theorem class_upper (gw : List Nat) (e : Nat) (TG : Nat) (cj : List Nat)
    (he : e < 64) (he0 : 0 < e)
    (hpow : Nat.beq (powS (evN gw) e ThS.ONE) ZN = true)
    (hTG : chkAct VL (evN gw) TG = true)
    (hinc : incr (cj.map (keyOf TG)) = true) :
    cj.length * Nat.card (Subgroup.centralizer ({Act.ev LX gw} : Set J)) ≤ 472392 := by
  set g := Act.ev LX gw with hgdef
  have hgz : g ^ e = ThCent.zJ := pow_eq_zJ gw e he hpow
  have hrg := rel_of_chk VL VOK_VL g (evN gw) TG (mat_ev gw) hTG
  refine Act.card_cent_le (Subgroup.centralizer ({ThCent.zJ} : Set J)) 472392
    Certificates.certificate13651 g ?_ cj.length (fun k => Act.ev cJ (decW (cj.getD k 0))) ?_ ?_
  · intro x hx
    have h1 := comm_pow hx e
    rw [hgz] at h1
    exact Subgroup.mem_centralizer_singleton_iff.2 h1
  · intro k hk
    rw [Subgroup.mem_centralizer_singleton_iff]
    have hmem : cj.getD k 0 ∈ cj := by
      rw [List.getD_eq_getElem _ _ hk]; exact List.getElem_mem hk
    exact ev_comm_z _ (decW_lt _)
  · have hP := incr_pairwise _ hinc
    rw [List.pairwise_iff_getElem] at hP
    refine Act.conj_inj JA g cj.length (fun k => Act.ev cJ (decW (cj.getD k 0))) PS
      (fun k p => cfun TG (cj.getD k 0) p) packK ?_ ?_
    · intro k hk p hp
      have hmem : cj.getD k 0 ∈ cj := by
        rw [List.getD_eq_getElem _ _ hk]; exact List.getElem_mem hk
      have hp' : JA.dom p := by
        simp only [PS, List.mem_cons, List.not_mem_nil, or_false] at hp
        show p < VL.length
        rw [len_VL]; omega
      exact Act.conj_rel JA cJ TP TQ 2 hT hQ g (look TG) hrg (decW (cj.getD k 0)) (decW_lt _) p hp'
    · intro k hk l hl h
      by_contra hne
      have hk' : k < (cj.map (keyOf TG)).length := by simpa using hk
      have hl' : l < (cj.map (keyOf TG)).length := by simpa using hl
      have e1 : (cj.map (keyOf TG))[k] = packK (PS.map (cfun TG (cj.getD k 0))) := by
        rw [List.getElem_map, List.getD_eq_getElem _ _ hk]; rfl
      have e2 : (cj.map (keyOf TG))[l] = packK (PS.map (cfun TG (cj.getD l 0))) := by
        rw [List.getElem_map, List.getD_eq_getElem _ _ hl]; rfl
      rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
      · have := hP k l hk' hl' hlt
        rw [e1, e2] at this
        exact absurd h (ne_of_lt this)
      · have := hP l k hl' hk' hlt
        rw [e1, e2] at this
        exact absurd h.symm (ne_of_lt this)

theorem zJ_cube : ThCent.zJ ^ 3 = 1 := by
  have h : Nat.beq (powB ThS.c ThS.rm ThS.ONE ZN 3 2) ThS.ONE = true := by decide +kernel
  apply M_inj
  rw [mat_pow, mat_zJ', mat_one, ← pkMat_powB hkC ZN 3 2 (by norm_num), Nat.eq_of_beq_eq_true h,
    pkMat_one hkC]

theorem zJ_ne_one : ThCent.zJ ≠ 1 := by
  have h : Nat.beq (vecB ThS.rm (vecAt VL 0) ZN) (vecAt VL 0) = false := by decide +kernel
  intro hz
  have h1 : Matrix.vecMul (pkVec (vecAt VL 0)) (𝕄 ThCent.zJ) = pkVec (vecAt VL 0) := by
    rw [hz, mat_one, Matrix.vecMul_one]
  rw [mat_zJ', ← pkVec_vecB hkC] at h1
  have h2 := pkVec_inj (vecB_lt hkC _ _) (VOK_VL.2 _ (vecAt_mem (by rw [len_VL]; norm_num))) h1
  rw [h2] at h
  simp at h

theorem orderOf_of_pow (g : J) (k : Nat) (hg : g ^ (3 ^ k) = ThCent.zJ) : orderOf g = 3 ^ (k + 1) := by
  haveI : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  refine orderOf_eq_prime_pow (p := 3) (n := k) ?_ ?_
  · rw [hg]; exact zJ_ne_one
  · rw [pow_succ, pow_mul, hg]; exact zJ_cube

theorem orderOf_of_pow' (g : J) (e k o : Nat) (he : e = 3 ^ k) (ho : o = 3 ^ (k + 1))
    (hg : g ^ e = ThCent.zJ) : orderOf g = o := by
  subst he ho
  exact orderOf_of_pow g k hg

end CFSG.LeanEval.Ore.Th3B
