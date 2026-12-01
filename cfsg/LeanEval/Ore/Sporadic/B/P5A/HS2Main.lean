module

public import LeanEval.Ore.Sporadic.B.P5A.HS2Final

public section

namespace CFSG.LeanEval.Ore.P5A

open CFSG.RankThree.Native

theorem hs100R_class_cover (hT : ∀ c ∈ hs100R,
    c * pperm (Xk 15) * c⁻¹ ≠ pperm (Xk 16)) :
    ∀ r : hs100R, (r : Equiv.Perm (Fin 100)) ∉ hs100P →
      ∃ (k : Fin 18) (c : hs100R), c * r * c⁻¹ = ⟨pperm (Xk k), (Xk_mem k).1⟩ := by
  classical
  haveI : Fintype hs100R := Fintype.ofFinite _
  obtain ⟨-, -, -, -, -, -, hnormal, -, -, hidx, -⟩ :=
    CTUC_HS_McL_full_automorphism_permutation_models.1
  haveI : (hs100P.subgroupOf hs100R).Normal := hnormal
  set H := hs100P.subgroupOf hs100R with hH
  have hcardG : Fintype.card hs100R = 88704000 := by
    rw [Fintype.card_eq_nat_card]; exact card_hs100R
  have hcardH : Nat.card H * 2 = Fintype.card hs100R := by
    have := Subgroup.card_mul_index H
    rw [hidx] at this
    rw [Fintype.card_eq_nat_card]; exact this
  have hH' : Nat.card H = 44352000 := by omega
  have key := outer_cover H hcardH (m := 18)
    (fun k => (⟨pperm (Xk k), (Xk_mem k).1⟩ : hs100R)) (fun k => 2 * centTab.getD k 1)
    (fun k => by simpa [hH, Subgroup.mem_subgroupOf] using (Xk_mem k).2)
    (fun k => card_cent_R_le (Xk_mem k).1 (Xk_mem k).2 (Xk_cent k) hidx)
    (fun j k hjk => nc_R_of_perm (Xk_nc (fun h => hjk h) hT))
    (by
      rw [hH', hcardG]
      have h1 : ∀ k : Fin 18, 88704000 / (2 * centTab.getD k 1) = 44352000 / centTab.getD k 1 := by
        intro k
        rw [show (88704000 : ℕ) = 2 * 44352000 by norm_num]
        exact Nat.mul_div_mul_left _ _ (by norm_num)
      simp only [h1]
      rw [Fin.sum_univ_eq_sum_range (fun i => 44352000 / centTab.getD i 1) 18, centTab_sum])
  intro r hr
  obtain ⟨k, hk⟩ := key r (by simpa [hH, Subgroup.mem_subgroupOf] using hr)
  obtain ⟨c, hc⟩ := isConj_iff.1 hk
  exact ⟨k, c⁻¹, by rw [← hc]; group⟩

/-- indices (in the table of 18) of the eight classes `2c 2d 4d 4e 4f 8c 8d 14a` -/
@[expose] def idx8 : Fin 8 → Fin 18 := ![0, 1, 2, 3, 4, 8, 9, 13]

theorem idx8_cover : ∀ k : Fin 18, ¬ 3 ∣ ordTab.getD k 0 → ¬ 5 ∣ ordTab.getD k 0 →
    ∃ i : Fin 8, idx8 i = k := by decide +kernel

theorem idx8_ord : ∀ i : Fin 8, ordTab.getD (idx8 i) 0 = ![2, 2, 4, 4, 4, 8, 8, 14] i := by
  decide +kernel

theorem orderOf_conj_eq {G : Type*} [Group G] (c a : G) : orderOf (c * a * c⁻¹) = orderOf a := by
  have := orderOf_injective (MulAut.conj c).toMonoidHom (MulAut.conj c).injective a
  simpa using this

/-- the eight explicit representatives (classes `2c 2d 4d 4e 4f 8c 8d 14a`) -/
@[expose] noncomputable def repRfin (i : Fin 8) : hs100R :=
  ⟨pperm (Xk (idx8 i)), (Xk_mem (idx8 i)).1⟩

/-- **The outer-coset class cover of `hs100R`**, for the explicit representatives `repRfin`. -/
theorem hs100R_outer_cert_explicit (hT : ∀ c ∈ hs100R,
    c * pperm (Xk 15) * c⁻¹ ≠ pperm (Xk 16)) :
      (∀ k, (repRfin k : Equiv.Perm (Fin 100)) ∉ hs100P) ∧
      (∀ k, orderOf (repRfin k) = ![2, 2, 4, 4, 4, 8, 8, 14] k) ∧
      ∀ r : hs100R, (r : Equiv.Perm (Fin 100)) ∉ hs100P → ¬ 3 ∣ orderOf r → ¬ 5 ∣ orderOf r →
        ∃ (k : Fin 8) (c : hs100R) (n : ℕ), c * r * c⁻¹ = repRfin k ^ n := by
  refine ⟨fun i => (Xk_mem (idx8 i)).2, fun i => ?_, fun r hr h3 h5 => ?_⟩
  · rw [← idx8_ord i, ← Xk_order (idx8 i)]
    exact Subgroup.orderOf_mk _ _
  · obtain ⟨k, c, hk⟩ := hs100R_class_cover hT r hr
    have hord : orderOf r = ordTab.getD k 0 := by
      rw [← orderOf_conj_eq c r, hk, Subgroup.orderOf_mk, Xk_order]
    obtain ⟨i, hi⟩ := idx8_cover k (by rw [← hord]; exact h3) (by rw [← hord]; exact h5)
    refine ⟨i, c, 1, ?_⟩
    rw [pow_one, hk]
    subst hi
    rfl

/-- **The outer-coset class cover of `hs100R`** (interface `HS2Cert`). -/
theorem hs100R_outer_cert (hT : ∀ c ∈ hs100R,
    c * pperm (Xk 15) * c⁻¹ ≠ pperm (Xk 16)) :
    ∃ repR : Fin 8 → hs100R,
      (∀ k, (repR k : Equiv.Perm (Fin 100)) ∉ hs100P) ∧
      (∀ k, orderOf (repR k) = ![2, 2, 4, 4, 4, 8, 8, 14] k) ∧
      ∀ r : hs100R, (r : Equiv.Perm (Fin 100)) ∉ hs100P → ¬ 3 ∣ orderOf r → ¬ 5 ∣ orderOf r →
        ∃ (k : Fin 8) (c : hs100R) (n : ℕ), c * r * c⁻¹ = repR k ^ n :=
  ⟨repRfin, hs100R_outer_cert_explicit hT⟩

end CFSG.LeanEval.Ore.P5A
