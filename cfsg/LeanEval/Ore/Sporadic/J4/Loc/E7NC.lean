module

public import LeanEval.Ore.Sporadic.J4.Loc.E7Rel
public import LeanEval.Ore.Sporadic.J4.Loc.E7M24
public import LeanEval.Ore.Sporadic.Local.Cyclic

/-!
# `x7` is not conjugate to `x7⁻¹` in `Hj`

Image in `M24 = G24`: `ξ = τ₁ τ₂⁻¹` has `|C_{M24}(ξ)| = 42` (`≤ 42` by `card_cent_xi7_le`; `2 · 3 · 7` divide it
through the images of `y`, `z`, `ξ`).  Sylow: `42 · e · i = |M24|`, `e ∣ 6`, `i ≡ 1 mod 7`; a conjugation
`ξ ↦ ξ⁻¹` would force `2 ∣ e`, impossible for `e ∈ {2, 6}`.
-/

public section

namespace CFSG.LeanEval.Ore.J4Loc

open CFSG.Sporadic.J4 CFSG.Sporadic.J4.QT CFSG.Sporadic.J4.QT2 CertificateChecks.KernelJ4Count
  CertificateChecks.KernelJ4Count.Five CFSG.LeanEval.Ore.Cyclic CFSG.QuasithinUnique.Vol2Native.L239.J4Pairs
  CFSG.KC.J4Five Equiv Subgroup

theorem card_G24 : Nat.card ↥G24 = 244823040 := by
  rw [← range_eq, ← Nat.card_congr (QuotientGroup.quotientKerEquivRange Stars.starHom).toEquiv,
    Stars.ker_starHom, Stars.card_Hj_quotient]

@[expose] noncomputable def phi : ↥Hj →* ↥G24 :=
  Stars.starHom.codRestrict G24 (fun g => by rw [← range_eq]; exact ⟨g, rfl⟩)

theorem phi_coe (g : ↥Hj) : (phi g : Perm (Fin 24)) = Stars.starHom g := rfl

theorem x7_eq_xJ : x7 = xJ 1 * (xJ 2)⁻¹ := by
  unfold x7 wordProd
  simp

theorem phi_x7 : (phi ⟨x7, x7_mem_Hj⟩ : Perm (Fin 24)) = xi7 := by
  rw [phi_coe]
  have e : (⟨x7, x7_mem_Hj⟩ : Hj) =
      ⟨xJ 1, xJ_mem (by norm_num)⟩ * ⟨xJ 2, xJ_mem (by norm_num)⟩⁻¹ := Subtype.ext x7_eq_xJ
  rw [e, map_mul, map_inv, Stars.starHom_xJ (by norm_num), Stars.starHom_xJ (by norm_num)]

theorem xi7_ne_one : xi7 ≠ 1 := by
  intro h
  have h1 : pf xi7 1 = pf 1 1 := by rw [h]
  rw [pf_xi7 1 (by norm_num), pf_one (by norm_num)] at h1
  revert h1; decide +kernel

theorem xi7_mem : xi7 ∈ G24 := by
  rw [← range_eq]; exact ⟨⟨x7, x7_mem_Hj⟩, phi_x7⟩

theorem phi_ne_one {g : J} (hg : g ∈ Hj) (hm : ¬ (g * eta uJ 11 1 = eta uJ 11 1 * g)) :
    phi ⟨g, hg⟩ ≠ 1 := by
  intro h
  apply hm
  have h1 : Stars.starHom ⟨g, hg⟩ = 1 := by
    have := congrArg (fun x : ↥G24 => (x : Perm (Fin 24))) h
    exact this
  have h2 : (⟨g, hg⟩ : ↥Hj) ∈ Stars.starHom.ker := h1
  rw [Stars.ker_starHom, Subgroup.mem_subgroupOf] at h2
  exact Eg_comm (elem_uJ CertificateChecks.KernelJ4Q.matFacts) h2 (eta_mem_Eg 11 le_rfl 1)

theorem not_conj_x7_inv : ¬ ∃ h ∈ Hj, h * x7 * h⁻¹ = x7⁻¹ := by
  rintro ⟨h, hh, hx⟩
  have hfin : Finite ↥G24 := inferInstance
  set ξ' : ↥G24 := phi ⟨x7, x7_mem_Hj⟩ with hξ'
  have h7 : ξ' ^ 7 = 1 := by
    rw [hξ', ← map_pow]
    have : (⟨x7, x7_mem_Hj⟩ : ↥Hj) ^ 7 = 1 := Subtype.ext (by simpa using x7_pow CertificateChecks.KernelJ4Q.matFacts)
    rw [this, map_one]
  have hne : ξ' ≠ 1 := by
    intro e
    apply xi7_ne_one
    rw [← phi_x7, hξ'] at *
    exact congrArg (fun x : ↥G24 => (x : Perm (Fin 24))) e
  have hord : orderOf ξ' = 7 := by
    have : Fact (Nat.Prime 7) := ⟨by norm_num⟩
    exact orderOf_eq_prime h7 hne
  -- the conjugating element
  have hconj : phi ⟨h, hh⟩ * ξ' * (phi ⟨h, hh⟩)⁻¹ = ξ' ^ 6 := by
    have e : (⟨h, hh⟩ : ↥Hj) * ⟨x7, x7_mem_Hj⟩ * (⟨h, hh⟩ : ↥Hj)⁻¹ = ⟨x7, x7_mem_Hj⟩ ^ 6 := by
      apply Subtype.ext
      have : (x7 : J) ^ 7 = 1 := x7_pow CertificateChecks.KernelJ4Q.matFacts
      have h6 : x7⁻¹ = x7 ^ 6 := by
        rw [inv_eq_iff_mul_eq_one, ← pow_succ']; exact this
      simpa [hx, h6] using hx.trans h6
    rw [hξ', ← map_mul, ← map_inv, ← map_mul, e, map_pow]
  -- centraliser of `ξ'` in `G24`
  set C : Subgroup ↥G24 := Subgroup.centralizer ({ξ'} : Set ↥G24) with hC
  have hCle : Nat.card C ≤ 42 := by
    refine le_trans (Nat.card_le_card_of_injective
      (fun g : C => (⟨(g : ↥G24).1, ?_⟩ : ↥(G24 ⊓ Subgroup.centralizer ({xi7} : Set (Perm (Fin 24))))))
      ?_) card_cent_xi7_le
    · refine ⟨(g : ↥G24).2, ?_⟩
      have h1 := congrArg (fun x : ↥G24 => (x : Perm (Fin 24)))
        (Subgroup.mem_centralizer_singleton_iff.1 g.2)
      simp only [Subgroup.coe_mul] at h1
      rw [hξ', phi_x7] at h1
      exact Subgroup.mem_centralizer_singleton_iff.2 h1
    · intro a b e
      have e1 : ((a : ↥G24) : Perm (Fin 24)) = ((b : ↥G24) : Perm (Fin 24)) := congrArg (fun x : ↥(G24 ⊓ Subgroup.centralizer ({xi7} : Set (Perm (Fin 24)))) => (x : Perm (Fin 24))) e
      exact Subtype.ext (Subtype.ext e1)
  have hdvd : ∀ g : ↥G24, g ∈ C → orderOf g ∣ Nat.card C := fun g hg => by
    have := Subgroup.orderOf_dvd_natCard C hg
    exact this
  -- elements of orders 2, 3, 7 in `C`
  have hY := phi_ne_one yE_mem yE_move
  have hZ := phi_ne_one zE_mem zE_move
  have hYC : phi ⟨yE, yE_mem⟩ ∈ C := by
    rw [hC, Subgroup.mem_centralizer_singleton_iff, hξ', ← map_mul, ← map_mul]
    exact congrArg phi (Subtype.ext yE_comm)
  have hZC : phi ⟨zE, zE_mem⟩ ∈ C := by
    rw [hC, Subgroup.mem_centralizer_singleton_iff, hξ', ← map_mul, ← map_mul]
    exact congrArg phi (Subtype.ext zE_comm)
  have hξC : ξ' ∈ C := by
    rw [hC, Subgroup.mem_centralizer_singleton_iff]
  have o2 : orderOf (phi ⟨yE, yE_mem⟩) = 2 := by
    have : Fact (Nat.Prime 2) := ⟨by norm_num⟩
    refine orderOf_eq_prime ?_ hY
    have hyy : (⟨yE, yE_mem⟩ : ↥Hj) * ⟨yE, yE_mem⟩ = 1 := Subtype.ext yE_sq
    rw [pow_two, ← map_mul, hyy, map_one]
  have o3 : orderOf (phi ⟨zE, zE_mem⟩) = 3 := by
    have : Fact (Nat.Prime 3) := ⟨by norm_num⟩
    refine orderOf_eq_prime ?_ hZ
    have hzz : (⟨zE, zE_mem⟩ : ↥Hj) * (⟨zE, zE_mem⟩ * ⟨zE, zE_mem⟩) = 1 :=
      Subtype.ext (by show zE * (zE * zE) = 1; rw [← mul_assoc]; exact zE_cube)
    rw [pow_three, ← map_mul, ← map_mul, hzz, map_one]
  have d2 := hdvd _ hYC
  have d3 := hdvd _ hZC
  have d7 := hdvd _ hξC
  rw [o2] at d2
  rw [o3] at d3
  rw [hord] at d7
  have hpos : 0 < Nat.card C := Nat.card_pos
  have hC42 : Nat.card C = 42 := by omega
  have hnd : ¬ 7 ^ 2 ∣ Nat.card ↥G24 := by rw [card_G24]; norm_num
  obtain ⟨e, i, he, hke, hcard, hi⟩ :=
    sylow_normalizer_arith (by norm_num : (7 : ℕ).Prime) hord hnd (x := phi ⟨h, hh⟩) (k := 6) hconj
  have h6 : orderOf ((6 : ℕ) : ZMod 7) = 2 := by
    have : Fact (Nat.Prime 2) := ⟨by norm_num⟩
    exact orderOf_eq_prime (by decide) (by decide)
  rw [h6] at hke
  have hcard' : 42 * e * i = 244823040 := by
    rw [← card_G24, ← hcard, ← hC42]
  have he6 : e ≤ 6 := Nat.le_of_dvd (by norm_num) he
  interval_cases e <;> omega

end CFSG.LeanEval.Ore.J4Loc
