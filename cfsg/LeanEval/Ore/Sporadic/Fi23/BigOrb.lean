module

public import LeanEval.Ore.Sporadic.Fi23.BigAsm
public import LeanEval.Ore.Sporadic.CertKitBig.Orb

/-!
# Fi23 × CertKitBig: orbit-reduced centraliser bound

`cent_le_of_orb k A R F Ys …` is the right disjunct of `Asm.HclsOr` from orbit-reduced data:
generators `Ys i` (path codes of elements of `C(rep_k)` fixing the first `i` base points, checked on
the six base points only), the forest `F i` of dead candidates, and the search only for the dead
representatives `R i`.
-/

set_option maxRecDepth 100000

public noncomputable section

namespace CFSG.LeanEval.Ore.Fi23S

open CFSG.LeanEval.Ore.CertKitBig Fi23Tables CFSG.Sporadic.Fi23 CFSG.KD.Fi23K CFSG.KC.Fi23K

namespace Asm

open Wit

/-- the code `y` commutes with `g` (on the base points) and fixes the first `i` base points -/
@[expose] def chkY (g y : List PA) (i : ℕ) : Bool :=
  chkValid y &&
    (List.range 6).all (fun j => Fi23Tab.fast.path.ev y (Fi23Tab.fast.path.ev g j) ==
      Fi23Tab.fast.path.ev g (Fi23Tab.fast.path.ev y j)) &&
    (List.range i).all (fun j => Fi23Tab.fast.path.ev y j == j)

/-- If `chkY g y i` succeeds then the code `y` evaluates as an element of `Cset Gp g i`. -/
theorem chkY_sound {g y : List PA} {i : ℕ} (hi : i ≤ 6) (hg : Fi23Tab.fast.path.Valid g)
    (h : chkY g y i = true) :
    ∃ σ ∈ Cset Gp (Fi23Tab.fast.path.perm g) i, ∀ v < 31671,
      Fi23Tab.fast.path.ev y v = app σ v := by
  unfold chkY at h
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range, beq_iff_eq] at h
  obtain ⟨⟨hv, hc⟩, hf⟩ := h
  have hvy : Fi23Tab.fast.path.Valid y := chkValid_sound hv
  set P := Fi23Tab.fast.path with hP
  have hyG : P.perm y ∈ Gp := P.perm_mem y hvy
  have hgG : P.perm g ∈ Gp := P.perm_mem g hg
  have hgj : ∀ j < 6, P.ev g j = app (P.perm g) j := fun j hj => P.ev_eq g hg j (by omega)
  have hyj : ∀ j < 6, P.ev y j = app (P.perm y) j := fun j hj => P.ev_eq y hvy j (by omega)
  have hglt : ∀ j < 6, P.ev g j < 31671 := fun j hj => by
    rw [hgj j hj]; exact app_lt _ (by omega)
  have hylt : ∀ j < 6, P.ev y j < 31671 := fun j hj => by
    rw [hyj j hj]; exact app_lt _ (by omega)
  refine ⟨P.perm y, ?_, fun v hv' => P.ev_eq y hvy v hv'⟩
  rw [mem_Cset]
  refine ⟨hyG, ?_, fun j hj => ?_⟩
  · have hb : (P.perm y * P.perm g)⁻¹ * (P.perm g * P.perm y) = 1 := by
      apply fi23_base _ (Gp.mul_mem (Gp.inv_mem (Gp.mul_mem hyG hgG)) (Gp.mul_mem hgG hyG))
      intro j hj
      have e1 : app (P.perm y * P.perm g) j = P.ev y (P.ev g j) := by
        rw [app_mul, P.ev_eq y hvy _ (hglt j hj), hgj j hj]
      have e2 : app (P.perm g * P.perm y) j = P.ev g (P.ev y j) := by
        rw [app_mul, P.ev_eq g hg _ (hylt j hj), hyj j hj]
      rw [app_mul, e2, ← hc j hj, ← e1]
      exact app_inv_app _ _
    exact inv_mul_eq_one.1 hb
  · rw [← hyj j (by omega)]
    exact hf j hj

/-- Every element of `forcedTs` is a one-letter code `[(false, i, k)]` with `k < CNT i`. -/
theorem forcedTs_shape (T : Fi23Tables) (cg2 : List PA) (frc : ℕ → Option (ℕ × ℕ)) {i : ℕ}
    (hi : i < 6) {t : List PA} (ht : t ∈ forcedTs T.path cg2 frc T.pos i []) :
    ∃ k < CNT i, t = [(false, i, k)] := by
  unfold forcedTs at ht
  cases h : frc i with
  | none =>
    rw [h] at ht
    simp only [Option.elim] at ht
    obtain ⟨k, hk, rfl⟩ := List.mem_map.1 ht
    exact ⟨k, List.mem_range.1 hk, rfl⟩
  | some p =>
    rw [h] at ht
    simp only [Option.elim] at ht
    split_ifs at ht with hc
    · rw [List.mem_singleton] at ht
      exact ⟨_, hc, ht⟩
    · simp at ht

/-- the representative check (Prop): the search for the candidate with image `r` fails -/
@[expose] def RepOK (k : Fin 97) (i r : ℕ) : Prop :=
  ¬ Fi23Tab.fast.pos i r < CNT i ∨
    (cfgK k).condK i [] [(false, i, Fi23Tab.fast.pos i r)] = false ∨
      (cfgK k).sub (6 - 1 - i) (i + 1) [(false, i, Fi23Tab.fast.pos i r)] = 0

/-- the candidate of the representative `r` at level `i` -/
@[expose] def repT (i r : ℕ) : List PA := [(false, i, Fi23Tab.fast.pos i r)]

/-- The representative check `RepOK` follows from the vanishing of the candidate count `subT` for the representative candidate. -/
theorem repOK_of_subT (k : Fin 97) (i r : ℕ)
    (h : (cfgK k).subT (6 - 1 - i) i [] (repT i r) = 0) : RepOK k i r := by
  unfold RepOK
  right
  unfold Cfg.subT at h
  by_cases hc : (cfgK k).condK i [] (repT i r) = true
  · right
    rw [if_pos hc] at h
    exact h
  · left
    have h2 : (cfgK k).condK i [] (repT i r) = false := by simpa using hc
    exact h2

/-- Boolean version of `RepOK` -/
@[expose] def repBool (k : Fin 97) (i r : ℕ) : Bool :=
  decide (¬ Fi23Tab.fast.pos i r < CNT i) ||
    ((cfgK k).condK i [] [(false, i, Fi23Tab.fast.pos i r)] == false ||
      (cfgK k).sub (6 - 1 - i) (i + 1) [(false, i, Fi23Tab.fast.pos i r)] == 0)

/-- Soundness of the Boolean representative check: `repBool k i r = true` implies `RepOK k i r`. -/
theorem repBool_sound {k : Fin 97} {i r : ℕ} (h : repBool k i r = true) : RepOK k i r := by
  unfold repBool at h
  simp only [Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  unfold RepOK
  tauto

/-- `RepOK` follows from chunkwise vanishing of `subT` over a covering list of chunks of the candidate list. -/
theorem repOK_of_cover (k : Fin 97) (i : ℕ) (hi : i < 5) (r : ℕ) (ws : List (ℕ × ℕ))
    (hcov : coverOK ws ((cfgK k).Ts (i + 1) (repT i r)).length = true)
    (h : ∀ p ∈ ws, ((((cfgK k).Ts (i + 1) (repT i r)).drop p.1).take p.2).all
      (fun t => (cfgK k).subT (4 - i) (i + 1) (repT i r) t == 0) = true) : RepOK k i r := by
  right; right
  have e : 6 - 1 - i = 4 - i + 1 := by omega
  rw [e]
  exact Cfg.sub_zero_of_cover (cfgK k) (4 - i) (i + 1) (repT i r) ws hcov h

/-- the scan test of the orbit-reduced `hcls` -/
@[expose] def clsTo (k : Fin 97) (A V : List ℕ) (i : ℕ) (t : List PA) : Bool :=
  decide (Fi23Tab.fast.path.ev t i ∈ A) || !((cfgK k).condK i [] t) ||
    decide (Fi23Tab.fast.path.ev t i ∈ V) || ((cfgK k).sub (6 - 1 - i) (i + 1) t == 0)

/-- The orbit-reduced class-scan property follows from a chunkwise check of `clsTo` over a covering list of chunks. -/
theorem hA_of_cover (k : Fin 97) (A V : List ℕ) (i : ℕ) (ws : List (ℕ × ℕ))
    (hcov : coverOK ws (forcedTs Fi23Tab.fast.path (cs k) (frc k) Fi23Tab.fast.pos i []).length = true)
    (h : ∀ p ∈ ws, (((forcedTs Fi23Tab.fast.path (cs k) (frc k) Fi23Tab.fast.pos i []).drop p.1).take
      p.2).all (clsTo k A V i) = true) :
    ∀ t ∈ forcedTs Fi23Tab.fast.path (cs k) (frc k) Fi23Tab.fast.pos i [],
      Fi23Tab.fast.path.ev t i ∈ A ∨ (cfgK k).condK i [] t = false ∨
        (cfgK k).sub (6 - 1 - i) (i + 1) t = 0 ∨ Fi23Tab.fast.path.ev t i ∈ V := by
  intro t ht
  have := List.all_eq_true.1 (all_of_cover _ _ ws hcov h) t ht
  unfold clsTo at this
  simp only [Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true', beq_iff_eq] at this
  tauto

/-- **Orbit-reduced centraliser bound of Fi23 class `k`.** -/
theorem cent_le_of_orb (k : Fin 97) (A : ℕ → List ℕ) (R : ℕ → List ℕ)
    (F : ℕ → List (ℕ × ℕ × ℕ)) (Ys : ℕ → List (List PA))
    (hY : ∀ i < 6, ∀ y ∈ Ys i, chkY (cs k) y i = true)
    (hF : ∀ i < 6, forestGo 31671 (Ys i).length
      (fun j v => Fi23Tab.fast.path.ev ((Ys i).getD j []) v) (R i) (F i) = true)
    (hR : ∀ i < 6, ∀ r ∈ R i, RepOK k i r)
    (hA : ∀ i < 6, ∀ t ∈ forcedTs Fi23Tab.fast.path (cs k) (frc k) Fi23Tab.fast.pos i [],
      Fi23Tab.fast.path.ev t i ∈ A i ∨ (cfgK k).condK i [] t = false ∨
        (cfgK k).sub (6 - 1 - i) (i + 1) t = 0 ∨
        Fi23Tab.fast.path.ev t i ∈ R i ++ (F i).map (fun e => e.1)) :
    Nat.card (Subgroup.centralizer ({(⟨Fi23Tab.fast.path.perm (cs k),
      Fi23Tab.fast.path.perm_mem _ (hvc k)⟩ : Gp)} : Set Gp)) ≤ Nprod A 0 6 := by
  have S := Fi23Tab.fast.setupF ordP FXsP [] (frc k) (hvc k) (hvc k) (hfrc k) (hFX0 k k)
  refine cent_card_le_orb (Fi23Tab.fast.path.perm_mem _ (hvc k)) (c := cfgK k) S A R F
    (fun i => (Ys i).length) (fun i j v => Fi23Tab.fast.path.ev ((Ys i).getD j []) v)
    ?_ hF ?_ hA
  · intro i hi j hj
    have hy := hY i hi ((Ys i).getD j []) (by
      rw [List.getD_eq_getElem _ _ hj]; exact List.getElem_mem hj)
    exact chkY_sound (by omega) (hvc k) hy
  · intro i hi t ht hr
    obtain ⟨k', hk', rfl⟩ := forcedTs_shape Fi23Tab.fast (cs k) (frc k) hi ht
    have hev : Fi23Tab.fast.path.ev [(false, i, k')] i = Fi23Tab.fast.tev i k' i := rfl
    change Fi23Tab.fast.path.ev [(false, i, k')] i ∈ R i at hr
    rw [hev] at hr
    have hpos := Fi23Tab.fast.pos_eq i hi k' hk'
    have h := hR i hi _ hr
    unfold RepOK at h
    rw [hpos] at h
    rcases h with h | h | h
    · exact absurd hk' h
    · exact Or.inl h
    · exact Or.inr h

end Asm

end CFSG.LeanEval.Ore.Fi23S
