module

public import LeanEval.Ore.Sporadic.BFive.Fuse25
public import LeanEval.Ore.Sporadic.BFive.Main

/-!
# Elements of order 25 in the Baby Monster are conjugate

From the verified fusion table (`f25_all`, `Fuse25`) every order-25 element of the pc model of `P`
is conjugate (by elements of `P` or by the three normaliser words) to the representative `f25R0`
(`good25`, by strong induction on the table depth).  Combined with Sylow conjugacy this gives
`B_order25_conj`: any two elements of order 25 of `B` are conjugate.
-/

public section

namespace CFSG.KC.BM.PcFive

variable {G : Type*} [Group G] {x : G} {q : Fin 4 → G} {z : G}

/-- One verified fusion step: the element of index `i` is conjugate to that of index `p`. -/
theorem f25_step_conj (H : PcHyp x q z) (hφ : phiOK () = true)
    (hN : ∀ j < 3, ∃ g, AutRel x q z g (autAt j)) {i a p : ℕ} (hab : 0 < a) (ha : a < 10)
    (h : f25Step i a p = true) : IsConj (psi x q z (dec i)) (psi x q z (dec p)) := by
  unfold f25Step at h
  by_cases h7 : Nat.blt a 7 = true
  · rw [h7] at h
    simp only [cond_true] at h
    have e := congrArg (psi x q z) (V6.beq_eq h)
    rw [← H.psi_mul hφ (dec_red _) (dec_red _), ← H.psi_mul hφ (dec_red _) (dec_red _)] at e
    refine isConj_iff.2 ⟨psi x q z (dec (nth gens6 (a - 1))), ?_⟩
    rw [e]
    group
  · have h7' : Nat.blt a 7 = false := Bool.eq_false_iff.2 h7
    rw [h7'] at h
    simp only [cond_false] at h
    have hj : a - 7 < 3 := by omega
    obtain ⟨g, hx, h0, h1, h2, h3, h5⟩ := hN (a - 7) hj
    have e := H.conj_alpha hφ hx h0 h1 h2 h3 h5 (dec i)
    refine isConj_iff.2 ⟨g, ?_⟩
    rw [e, V6.beq_eq h]

/-- Every order-25 element of the pc model (index `i < 15625`) is conjugate to the representative `f25R0`. -/
theorem good25 (H : PcHyp x q z) (hφ : phiOK () = true)
    (hN : ∀ j < 3, ∃ g, AutRel x q z g (autAt j)) :
    ∀ d i : ℕ, i < 15625 → (f25Dep >>> (4 * i)) % 16 = d → ord5 (dec i) = false →
      IsConj (psi x q z (dec i)) (psi x q z (dec f25R0)) := by
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    intro i hi hd h5
    have hr := f25_all i hi
    unfold f25Row at hr
    simp only [h5, Bool.false_or, Bool.or_eq_true, Bool.and_eq_true, Nat.blt_eq,
      Bool.not_eq_true', Nat.beq_eq] at hr
    rcases hr with hr | ⟨⟨⟨⟨⟨ha0, ha10⟩, hp⟩, hp5⟩, hdep⟩, hstep⟩
    · rw [hr]
    · refine (f25_step_conj H hφ hN ha0 ha10 hstep).trans ?_
      exact ih _ (hd ▸ hdep) _ hp rfl hp5

end CFSG.KC.BM.PcFive

namespace CFSG.LeanEval.Ore.BFive

open CFSG.KC.BM.PcFive CFSG.Blueprint CFSG.Blueprint.NativeSporadic CFSG.Monster.B.Pinned

/-- All elements of order 25 of the Baby Monster are conjugate. -/
theorem B_order25_conj {s s' : B} (hs : orderOf s = 25) (hs' : orderOf s' = 25) : IsConj s s' := by
  obtain ⟨R, F⟩ := Certificates.certificate13625
  obtain ⟨-, hφ⟩ := Certificates.certificate13624
  have hfin : Finite B :=
    Nat.finite_of_card_ne_zero (by rw [CFSG.RankThree.OddKernel.card_B_eq]; norm_num)
  have hcard : Nat.card B = 5 ^ 6 * 265906014798491276235365154816 := by
    rw [CFSG.RankThree.OddKernel.card_B_eq]
    norm_num
  have hm : ¬ 5 ∣ 265906014798491276235365154816 := by norm_num
  have hN : ∀ j < 3, ∃ g, AutRel xFive (qW xFive hFive) (zW xFive hFive) g (autAt j) :=
    fun j hj => ⟨_, F.2.2.2.1 j hj⟩
  have key : ∀ t : B, orderOf t = 25 →
      IsConj t (psi xFive (qW xFive hFive) (zW xFive hFive) (dec f25R0)) := by
    intro t ht
    have hpg : IsPGroup 5 (Subgroup.zpowers t) :=
      IsPGroup.of_card (n := 2) (by rw [Nat.card_zpowers, ht]; norm_num)
    obtain ⟨g, hg⟩ := CFSG.LeanEval.Ore.exists_conj_mem_of_isPGroup (by norm_num) _
      (card_P R.pcHyp R.z1) hcard hm hpg
    obtain ⟨i, hi, hie⟩ := mem_P_psi R.pcHyp hφ hg
    have ho : orderOf (psi xFive (qW xFive hFive) (zW xFive hFive) (dec i)) = 25 := by
      rw [hie]
      have : g⁻¹ * t * g = (MulAut.conj g⁻¹) t := by simp [MulAut.conj_apply]
      rw [this, MulEquiv.orderOf_eq, ht]
    have h5 : ord5 (dec i) = false := by
      by_contra hb
      have hb' : ord5 (dec i) = true := by simpa using hb
      have e := R.pcHyp.psi_pow hφ (dec_red i) 5
      rw [ord5_spec hb', psi_one] at e
      have := orderOf_dvd_of_pow_eq_one e
      rw [ho] at this
      omega
    have hc := good25 R.pcHyp hφ hN _ i hi rfl h5
    rw [hie] at hc
    exact (isConj_iff.2 ⟨g⁻¹, by group⟩ : IsConj t (g⁻¹ * t * g)).trans hc
  exact (key s hs).trans (key s' hs').symm

end CFSG.LeanEval.Ore.BFive
