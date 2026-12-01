module

public import LeanEval.Ore.Sporadic.J4Two.PM4

/-!
# J4-2: every 2-element of `Hj` is `Hj`-conjugate to some `η_t * ⁅a_c, b_c⁆`
-/

public section

namespace CFSG.LeanEval.Ore.J4Two

open CFSG.Sporadic.J4 CFSG.Sporadic.J4.QT CertificateChecks.KernelJ4Count.Stars

attribute [local instance] commutatorElement

/-- the word of the class representative `⁅a_c, b_c⁆` -/
@[expose] def wc (c : Nat) : List ℤ :=
  dw (pairA.getD c []) ++ dw (pairB.getD c []) ++ invWord (dw (pairA.getD c [])) ++
    invWord (dw (pairB.getD c []))

theorem wc_letters (c : Nat) : ∀ ℓ ∈ wc c, ℓ ∈ letters := by
  intro ℓ h
  unfold wc at h
  simp only [List.mem_append] at h
  rcases h with ((h | h) | h) | h
  · exact dw_letters _ ℓ h
  · exact dw_letters _ ℓ h
  · exact invWord_letters (dw_letters _) ℓ h
  · exact invWord_letters (dw_letters _) ℓ h

/-- the class representative as an element of `Hj` -/
@[expose] noncomputable def repH (c : Nat) : Hj := ⟨wordProd xJ (wc c), wordProd_mem_Hj (wc_letters c)⟩

theorem repH_eq (c : Nat) :
    ((repH c : Hj) : J) = ⁅wordProd xJ (dw (pairA.getD c [])), wordProd xJ (dw (pairB.getD c []))⁆ := by
  rw [commutatorElement_def]
  show wordProd xJ (wc c) = _
  unfold wc
  rw [wordProd_append, wordProd_append, wordProd_append,
    wordProd_invWord (dw_letters _), wordProd_invWord (dw_letters _)]

theorem tl_repH (c : Nat) : tl (starHom (repH c)) = Rtab c := starHom_word _ (wc_letters c)

/-- the conjugator element of the `k`-th element of `P_M` -/
@[expose] noncomputable def yH (k : Nat) : Hj :=
  ⟨wordProd xJ (dw (Yw k)), wordProd_mem_Hj (dw_letters _)⟩

theorem tl_yH (k : Nat) : tl (starHom (yH k)) = pw (dw (Yw k)) := starHom_word _ (dw_letters _)

theorem orderOf_starHom_two_pow {g : Hj} {k : Nat} (hk : orderOf (g : J) = 2 ^ k) :
    ∃ k', orderOf (starHom g) = 2 ^ k' := by
  have h1 : orderOf (starHom g) ∣ orderOf g := orderOf_map_dvd starHom g
  have h2 : orderOf g = 2 ^ k := by rw [← hk]; exact (Subgroup.orderOf_coe g).symm
  rw [h2] at h1
  obtain ⟨k', _, hk'⟩ := (Nat.dvd_prime_pow Nat.prime_two).1 h1
  exact ⟨k', hk'⟩

theorem two_cover (g : Hj) (hg : ∃ k, orderOf (g : J) = 2 ^ k) :
    ∃ (h : Hj) (c : Nat) (t : Nat), c < 7 ∧ t < 2048 ∧
      (h : J) * (g : J) * (h : J)⁻¹ = eta uJ 11 t * ((repH c : Hj) : J) := by
  obtain ⟨k0, hk0⟩ := hg
  obtain ⟨k1, hk1⟩ := orderOf_starHom_two_pow hk0
  obtain ⟨x, hx, hxm⟩ := PM_conj ⟨g, rfl⟩ hk1
  obtain ⟨x', rfl⟩ := hx
  -- g1 = x' g x'⁻¹ lies over P_M
  set g1 : Hj := x' * g * x'⁻¹ with hg1
  have hπ1 : starHom g1 ∈ PM := by rw [hg1, map_mul, map_mul, map_inv]; exact hxm
  obtain ⟨k, hk, hkt⟩ := PM_tl_mem _ hπ1
  have hY := chkY_true
  have hY' := all_of hY hk
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hY'
  obtain ⟨hc7, hconj⟩ := hY'
  set c := Cdat.getD k 0 with hc
  have hπ : starHom (yH k) * starHom g1 = starHom (repH c) * starHom (yH k) := by
    apply tl_injective
    rw [tl_mul, tl_mul, tl_yH, tl_repH, hkt]
    exact hconj
  set g2 : Hj := yH k * g1 * (yH k)⁻¹ with hg2
  have hπ2 : starHom g2 = starHom (repH c) := by
    rw [hg2, map_mul, map_mul, map_inv, hπ, mul_assoc, mul_inv_cancel, mul_one]
  have hker : g2 * (repH c)⁻¹ ∈ starHom.ker := by
    rw [MonoidHom.mem_ker, map_mul, map_inv, hπ2, mul_inv_cancel]
  rw [ker_starHom, Subgroup.mem_subgroupOf] at hker
  obtain ⟨t, ht, hte⟩ := (mem_Eg_iff (elem_uJ j4Facts.mat)).1 hker
  refine ⟨yH k * x', c, t, hc7, by simpa using ht, ?_⟩
  have e1 : ((g2 * (repH c)⁻¹ : Hj) : J) = (g2 : J) * ((repH c : Hj) : J)⁻¹ := rfl
  rw [e1] at hte
  have e2 : (g2 : J) = eta uJ 11 t * ((repH c : Hj) : J) := by
    rw [← mul_inv_eq_iff_eq_mul]; exact hte
  have e3 : ((yH k * x' : Hj) : J) * (g : J) * ((yH k * x' : Hj) : J)⁻¹ = (g2 : J) := by
    simp [hg2, hg1, mul_assoc]
  rw [e3, e2]

end CFSG.LeanEval.Ore.J4Two
