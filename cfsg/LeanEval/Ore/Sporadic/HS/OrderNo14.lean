module

public import LeanEval.Ore.Sporadic.HS.HSFinal
public import LeanEval.Ore.Sporadic.HS.Chain

/-!
# HS has no element of order 14

Every element of `G0 ≅ HS` is trivial or conjugate to one of the 23 class representatives `repG k`
(`class_cover`, as in `ore_G0`).  For each representative the kernel finds an exponent
`n ∈ {2,3,4,5,6,7,8,10,11,12,15,20}` with `repG k ^ n = 1` (the permutation `powC F n` fixes the
three base points, and the base is trivial in the stabiliser chain), so the order is not 14.
-/

public section

namespace CFSG.LeanEval.Ore.HS

open CFSG.Sporadic.SmallF2 CFSG.Sporadic.SmallF2.Native Matrix CFSG.LeanEval.Ore.Class

/-- Candidate exponents: all prime-power-free divisors-of-orders, none divisible by 14. -/
@[expose] def ordCand : List ℕ := [2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 15, 20]

-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0 in
theorem ord_rep_check : ∀ k < 23, ordCand.any (fun n =>
    (List.range 3).all fun x => ev (powC (repTE k).F n) x == x) = true := by
  decide +kernel

theorem base_trivial (h : G0) (hh : ∀ i < 3, h • PV i = PV i) : h = 1 := by
  obtain ⟨C, hm, -, -, hL⟩ := chain_data chainChecks
  have := C.last h (by rw [hm, hL, mem_chainL]; exact hh)
  exact this

theorem repG_pow_eq_one (k : ℕ) (hk : k < 23) : ∃ n ∈ ordCand, repG k ^ n = 1 := by
  obtain ⟨n, hn, hall⟩ := List.any_eq_true.1 (ord_rep_check k hk)
  refine ⟨n, hn, base_trivial _ fun i hi => ?_⟩
  have hx := List.all_eq_true.1 hall i (List.mem_range.2 hi)
  have hev : ev (powC (repTE k).F n) i = i := by simpa using hx
  obtain ⟨-, hv⟩ := (Act.pow (act_repG k) n) i (by omega)
  rw [hv, hev]

theorem orderOf_repG_ne_14 (k : ℕ) (hk : k < 23) : orderOf (repG k) ≠ 14 := by
  obtain ⟨n, hn, h1⟩ := repG_pow_eq_one k hk
  intro h14
  have : 14 ∣ n := h14 ▸ orderOf_dvd_of_pow_eq_one h1
  simp only [ordCand, List.mem_cons, List.not_mem_nil, or_false] at hn
  omega

theorem cover_G0 : ∀ x : G0, x = 1 ∨ ∃ k : Fin 23, IsConj (repG k.val) x := by
  classical
  refine class_cover (G := G0) (m := 23) (fun k => repG k.val) (fun k => CCL.getD k.val 0)
    (fun k => repG_ne_one k.val k.2) (fun k => cent_bound k.val k.2)
    (fun j k hjk h => by
      rcases lt_or_gt_of_ne (fun e : j.val = k.val => hjk (Fin.ext e)) with h1 | h1
      · exact notconj_pair j.val k.val h1 k.2 h
      · exact notconj_pair k.val j.val h1 j.2 h.symm)
    (by
      have hc : Fintype.card G0 = 44352000 := by
        rw [← Nat.card_eq_fintype_card]; exact card_G0
      rw [hc]; exact sumOK)

/-- No element of order 14 (as a predicate on groups, so that transport only unifies `Group`
instances). -/
@[expose] def NoOrder14 (G : Type*) [Group G] : Prop := ∀ x : G, orderOf x ≠ 14

theorem noOrder14_G0 : NoOrder14 G0 := by
  intro x
  rcases cover_G0 x with rfl | ⟨k, hk⟩
  · simp
  · obtain ⟨c, hc⟩ := isConj_iff.1 hk
    have h1 := MulEquiv.orderOf_eq (MulAut.conj c) (repG k.val)
    simp only [MulAut.conj_apply] at h1
    rw [← hc, h1]; exact orderOf_repG_ne_14 k.val k.2

theorem NoOrder14.of_equiv {G H : Type*} [Group G] [Group H] (e : G ≃* H) (h : NoOrder14 H) :
    NoOrder14 G := by
  intro x
  rw [← MulEquiv.orderOf_eq e x]; exact h _

theorem noOrder14_HS : NoOrder14 CFSG.Blueprint.NativeSporadic.HS :=
  @NoOrder14.of_equiv CFSG.Blueprint.NativeSporadic.HS G0 _ _ nativeEquivG0 noOrder14_G0

theorem HS_no_order_14 (x : CFSG.Blueprint.NativeSporadic.HS) : orderOf x ≠ 14 :=
  noOrder14_HS x

end CFSG.LeanEval.Ore.HS
