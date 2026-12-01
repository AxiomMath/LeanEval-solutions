module

public import LeanEval.Ore.Sporadic.HNE.Cls4
public import LeanEval.Ore.Sporadic.CertKitBig.Assembly

set_option maxRecDepth 100000

/-!
# `C(2B)`: non-conjugacy of representatives with the same `z`-power, by a transporter search in `Gp`
-/

public section

namespace CFSG.LeanEval.Ore.HNE

open CFSG.LeanEval.Ore.Sporadic CFSG.LeanEval.Ore.CertKitBig CFSG.Sporadic.HNSchreier
  CFSG.LeanEval.Ore.HNW CFSG.LeanEval.Ore.HNData CFSG.Sporadic.LySchreier

/-- the search condition for a single level-0 node of the transporter search -/
@[expose] noncomputable def nodeZero (ord : ℕ) (cs1 cs2 : List PA) (k : ℕ) : Prop :=
  (cfg4 ord cs1 cs2).condK 0 [] [(false, 0, k)] = false ∨
    (cfg4 ord cs1 cs2).sub 2 1 [(false, 0, k)] = 0

noncomputable instance (ord : ℕ) (cs1 cs2 : List PA) (k : ℕ) : Decidable (nodeZero ord cs1 cs2 k) := by
  unfold nodeZero; infer_instance

/-- a range of level-0 nodes -/
@[expose] noncomputable def zeroRange (ord : ℕ) (cs1 cs2 : List PA) (lo n : ℕ) : Bool :=
  (List.range' lo n).all fun k => decide (nodeZero ord cs1 cs2 k)

theorem zeroRange_spec {ord : ℕ} {cs1 cs2 : List PA} {lo n : ℕ}
    (h : zeroRange ord cs1 cs2 lo n = true) :
    ∀ k, lo ≤ k → k < lo + n → nodeZero ord cs1 cs2 k := by
  intro k h1 h2
  unfold zeroRange at h
  rw [List.all_eq_true] at h
  exact of_decide_eq_true (h k (List.mem_range'.2 ⟨k - lo, by omega, by omega⟩))

theorem sub_zero_of_nodes {ord : ℕ} {cs1 cs2 : List PA}
    (h : ∀ k < 1920, nodeZero ord cs1 cs2 k) : (cfg4 ord cs1 cs2).sub 3 0 [] = 0 := by
  show ((pathTs pd4 0).map fun t => if (cfg4 ord cs1 cs2).condK 0 [] t then
    (cfg4 ord cs1 cs2).sub 2 1 ([] ++ t) else 0).sum = 0
  apply List.sum_eq_zero
  intro x hx
  obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hx
  obtain ⟨k, hk, rfl⟩ := List.mem_map.1 ht
  have hk' : k < 1920 := List.mem_range.1 hk
  rcases h k hk' with h1 | h2
  · simp [h1]
  · simp only [List.nil_append]
    split_ifs
    · exact h2
    · rfl

/-- `ρ r` coded by `cs` -/
theorem phi_eq (w : List ℤ) (hw : ∀ l ∈ w, okLetter l) {cs : List PA} (hv : pd4.Valid cs)
    (hb : ∀ j < 3, pd4.ev cs j = wordEv w j) :
    (⟨rho4 (evalWord hE w), rho4_mem _⟩ : Gp4) = ⟨pd4.perm cs, pd4.perm_mem cs hv⟩ := by
  refine Subtype.ext (perm_eq_of_base4 (rho4_mem _) (pd4.perm_mem cs hv) fun j hj => ?_)
  rw [app_word w hw j (by omega), ← hb j hj, pd4.ev_eq cs hv j (by omega)]

theorem zJ_eq_pow (w : List ℤ) (k : ℕ) (hk : powE (PW Gh GhI w) k = PZ) :
    zJ = (evalWord hg4 w) ^ k := by
  have hpow : PR PZ ((evalWord hg4 w) ^ k) := by
    have := PR_powE (PR_PW PR_Gh PR_GhI w) k
    rwa [hk] at this
  exact PR.unique PR_PZ hpow

/-- **Twin non-conjugacy for `C(2B)`.** -/
theorem not_isConj_twin (w1 w2 : List ℤ) (hw1 : ∀ l ∈ w1, okLetter l) (hw2 : ∀ l ∈ w2, okLetter l)
    (k : ℕ) (hk1 : powE (PW Gh GhI w1) k = PZ) (hk2 : powE (PW Gh GhI w2) k = PZ)
    {cs1 cs2 : List PA} (hv1 : pd4.Valid cs1) (hv2 : pd4.Valid cs2)
    (hb1 : ∀ j < 3, pd4.ev cs1 j = wordEv w1 j) (hb2 : ∀ j < 3, pd4.ev cs2 j = wordEv w2 j)
    (ord : ℕ) (hz : ∀ k < 1920, nodeZero ord cs1 cs2 k) :
    ¬ IsConj (evalWord hg4 w1 : JH) (evalWord hg4 w2 : JH) := by
  intro hconj
  obtain ⟨c, hc⟩ := isConj_iff.1 hconj
  have z1 := zJ_eq_pow w1 k hk1
  have z2 := zJ_eq_pow w2 k hk2
  have hcz : c * zJ * c⁻¹ = zJ := by
    have h1 : c * zJ * c⁻¹ = (c * evalWord hg4 w1 * c⁻¹) ^ k := by rw [conj_pow, ← z1]
    rw [h1, hc, ← z2]
  have hcE : c ∈ E4 := by
    rw [E4_eq_cent_inj.1, Subgroup.mem_centralizer_iff]
    intro h hh
    rw [Set.mem_singleton_iff] at hh
    subst hh
    have := hcz
    calc zJ * c = (c * zJ * c⁻¹) * c := by rw [hcz]
      _ = c * zJ := by group
  set c' : E4 := ⟨c, hcE⟩
  set r1 : E4 := evalWord hE w1
  set r2 : E4 := evalWord hE w2
  have hr : c' * r1 * c'⁻¹ = r2 := by
    apply Subtype.ext
    simp only [Subgroup.coe_mul, Subgroup.coe_inv]
    show c * ((r1 : E4) : JH) * c⁻¹ = ((r2 : E4) : JH)
    rw [show ((r1 : E4) : JH) = evalWord hg4 w1 from coe_evalWord w1,
      show ((r2 : E4) : JH) = evalWord hg4 w2 from coe_evalWord w2]
    exact hc
  let φ : E4 →* Gp4 := rho4.codRestrict Gp4 rho4_mem
  have hconj' : IsConj (φ r1) (φ r2) := by
    refine isConj_iff.2 ⟨φ c', ?_⟩
    rw [← map_mul, ← map_inv, ← map_mul, hr]
  have e1 : φ r1 = ⟨pd4.perm cs1, pd4.perm_mem cs1 hv1⟩ := phi_eq w1 hw1 hv1 hb1
  have e2 : φ r2 = ⟨pd4.perm cs2, pd4.perm_mem cs2 hv2⟩ := phi_eq w2 hw2 hv2 hb2
  rw [e1, e2] at hconj'
  exact not_conj_of_sub (pd4.perm_mem cs1 hv1) (pd4.perm_mem cs2 hv2) (setup4 ord hv1 hv2)
    (sub_zero_of_nodes hz) hconj'

end CFSG.LeanEval.Ore.HNE
