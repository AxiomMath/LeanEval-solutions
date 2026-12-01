module

public import LeanEval.Ore.Sporadic.HN5b.KSide
public import LeanEval.Ore.Sporadic.HNC2A.ClassFinal
public import LeanEval.Ore.Sporadic.HNCls.Interface
public import LeanEval.Ore.Sporadic.HND.Comm13

/-!
# HN-5b, K-side: `|Kp| ≥ 177408000` and `|C_Kp(x)| ≤ 2000`, transported from the C(2A) block (HNC2A, 920ff84b)

`HNC2A.Kp ≤ PH` is the image of `Kp ≤ JH` under `jEquivP`.
-/

public section

set_option maxRecDepth 1000000

namespace HN5b

open CFSG.Sporadic.HNSchreier CFSG.LeanEval.Ore.HNCls

theorem coe_jEquivP_letter (l : ℕ) :
    ((jEquivP (letterJ l) : PH) : Equiv.Perm X) = _root_.Ore.HNFix.letter l := by
  rcases l with _ | _ | _ | _ | l
  · exact CFSG.LeanEval.Ore.HND.coe_jEquivP_aJ
  · simp [letterJ, _root_.Ore.HNFix.letter, CFSG.LeanEval.Ore.HND.coe_jEquivP_aJ]
  · exact CFSG.LeanEval.Ore.HND.coe_jEquivP_bJ
  · simp [letterJ, _root_.Ore.HNFix.letter, CFSG.LeanEval.Ore.HND.coe_jEquivP_bJ]
  · simp [letterJ, _root_.Ore.HNFix.letter]

theorem wordPH_ev (w : List ℕ) : wordPH w = jEquivP (ev w) := by
  apply Subtype.ext
  rw [coe_wordPH]
  unfold _root_.Ore.HNFix.wordPerm ev
  induction w with
  | nil => simp
  | cons l w ih =>
    simp only [List.map_cons, List.prod_cons, map_mul, Subgroup.coe_mul]
    rw [coe_jEquivP_letter, ih]

theorem h2a : Nat.card (Subgroup.centralizer ({wordPH [0]} : Set PH)) ≤ 177408000 := by
  have h := cent_fusion 1 (by decide)
  have e : repW 1 = [0] := by decide
  rw [e] at h
  exact h.trans (by decide)

/-- the image of `Kp` under `jEquivP` is the `Kp` of the C(2A) block -/
theorem map_Kp : Kp.map (jEquivP : JH →* PH) = CFSG.LeanEval.Ore.HNC2A.Kp := by
  unfold Kp CFSG.LeanEval.Ore.HNC2A.Kp
  rw [MonoidHom.map_closure, Set.image_pair]
  have e1 : (jEquivP : JH →* PH) k1 = CFSG.LeanEval.Ore.HNC2A.kk1 := (wordPH_ev _).symm
  have e2 : (jEquivP : JH →* PH) k2 = CFSG.LeanEval.Ore.HNC2A.kk2 := (wordPH_ev _).symm
  rw [e1, e2]

/-- the isomorphism `Kp ≃ HNC2A.Kp` -/
@[expose] noncomputable def eK : Kp ≃* CFSG.LeanEval.Ore.HNC2A.Kp :=
  (Subgroup.equivMapOfInjective Kp (jEquivP : JH →* PH) jEquivP.injective).trans
    (MulEquiv.subgroupCongr map_Kp)

theorem eK_coe (g : Kp) : ((eK g : CFSG.LeanEval.Ore.HNC2A.Kp) : PH) = jEquivP (g : JH) := by
  simp [eK]

theorem cent_card_equiv {G H : Type*} [Group G] [Group H] (e : G ≃* H) (g : G) :
    Nat.card (Subgroup.centralizer ({e g} : Set H)) = Nat.card (Subgroup.centralizer ({g} : Set G)) := by
  refine Nat.card_congr (Equiv.subtypeEquiv e.symm.toEquiv (fun x => ?_))
  obtain ⟨y, rfl⟩ := e.surjective x
  simp only [Subgroup.mem_centralizer_iff, Set.mem_singleton_iff, forall_eq, MulEquiv.toEquiv_eq_coe,
    EquivLike.coe_coe, MulEquiv.symm_apply_apply]
  rw [← map_mul, ← map_mul]
  exact e.injective.eq_iff

theorem cent_card_equiv' {G H : Type*} [Group G] [Group H] (e : G ≃* H) (g : G) (g' : H) (h : e g = g') :
    Nat.card (Subgroup.centralizer ({g'} : Set H)) = Nat.card (Subgroup.centralizer ({g} : Set G)) := by
  subst h; exact cent_card_equiv e g

theorem cent_le_of_equiv {G H : Type*} [Group G] [Group H] (e : G ≃* H) {g : G} {g' : H} (h : e g = g') {n : ℕ}
    (hn : Nat.card (Subgroup.centralizer ({g'} : Set H)) ≤ n) :
    Nat.card (Subgroup.centralizer ({g} : Set G)) ≤ n := by
  rw [← cent_card_equiv' e g g' h]; exact hn

theorem cent_le_of_equiv_sub {A B : Type*} [Group A] [Group B] {K : Subgroup A} {L : Subgroup B}
    (e : K ≃* L) {g : K} {g' : L} (h : e g = g') {n : ℕ}
    (hn : Nat.card (Subgroup.centralizer ({g'} : Set L)) ≤ n) :
    Nat.card (Subgroup.centralizer ({g} : Set K)) ≤ n :=
  cent_le_of_equiv e h hn

theorem Kp_card_ge : 177408000 ≤ Nat.card Kp := by
  have h := (CFSG.LeanEval.Ore.HNC2A.c2a_final h2a).2.1
  rwa [← Nat.card_congr eK.toEquiv] at h

end HN5b
