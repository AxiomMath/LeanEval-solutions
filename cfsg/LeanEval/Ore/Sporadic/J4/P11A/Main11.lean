module

public import LeanEval.Ore.Sporadic.J4.P11A.Chk11
public import LeanEval.Ore.Sporadic.J4.P11A.Gen11
public import LeanEval.Ore.Sporadic.J4.P11A.Data
public import LeanEval.Ore.Sporadic.J4D.Odd11
public import LeanEval.Ore.Sporadic.J4.P.P11
import CFSG.Certificates.Kernel.Common.Harness

/-!
# J4, `p = 11` (class 11A): instantiation of `cover11` for `qz`
-/

public section

namespace CFSG.LeanEval.Ore.J4P11A

open CFSG.Sporadic.J4 CFSG.Sporadic.J4Schreier CFSG.Sporadic.GLQ CFSG.Sporadic.SmallF2
  CFSG.Sporadic.SmallF2.Native CertificateChecks.KernelSporSch.J4E7 CFSG.KC.J4Q CFSG.KD.J4Q
  CFSG.KS.SporSch.J4B CFSG.KC.Loop

attribute [local irreducible] el

/-- the corpus element `qz` is the word `zW` -/
theorem qz_eq : qz = el zW := by
  have pu := pair_word (w := zW) (by decide)
  have e : QZn.1 = (wordP H1n H2n zW).1 :=
    enc_inj hQZ.1.1 pu.1.1 (by
      rw [hQZ.1.2, pu.1.2]
      exact Nat.eq_of_beq_eq_true (by quickRfl : Nat.beq (V 5).1 (Fw zW) = true))
  refine eq_of_rep_check rep_qz (rep_el zW) ?_
  change (QZn.1 == (wordP H1n H2n zW).1) = true
  rw [e]; exact beq_self_eq_true _

theorem comm_of_eq {H : Type*} [Group H] {X Y G : H} (h : G * Y * X = X * Y) :
    G ∈ commutatorSet H := by
  refine ⟨X, Y, ?_⟩
  rw [commutatorElement_def]
  calc X * Y * X⁻¹ * Y⁻¹ = (G * Y * X) * X⁻¹ * Y⁻¹ := by rw [h]
    _ = G := by group

theorem comm_word {x y g : List Int} (hx : okL x = true) (hy : okL y = true) (hg : okL g = true)
    (h : Nat.beq (Fw (g ++ y ++ x)) (Fw (x ++ y)) = true) : el g ∈ commutatorSet J := by
  have hok : ∀ {u v : List Int}, okL u = true → okL v = true → okL (u ++ v) = true := by
    intro u v hu hv
    simp only [okL, List.all_append, Bool.and_eq_true] at hu hv ⊢
    exact ⟨hu, hv⟩
  have e := el_eq_Fw (hok (hok hg hy) hx) (hok hx hy) h
  rw [el_append, el_append, el_append] at e
  exact comm_of_eq e

theorem wit_z : qz ∈ commutatorSet J := by
  rw [qz_eq]; exact comm_word (x := xzW) (y := yzW) (by decide) (by decide) (by decide) (by quickRfl)

/-- `ε = i²` -/
theorem wit_22 : qz * (el iW * el iW) ∈ commutatorSet J := by
  have := comm_word (x := x22W) (y := y22W) (g := zW ++ iW ++ iW) (by decide) (by decide) (by decide)
    (by quickRfl)
  rw [el_append, el_append, ← qz_eq, mul_assoc] at this
  exact this

theorem wit_44 : qz * el iW ∈ commutatorSet J := by
  have := comm_word (x := x44W) (y := y44W) (g := zW ++ iW) (by decide) (by decide) (by decide)
    (by quickRfl)
  rw [el_append, ← qz_eq] at this
  exact this

theorem eqW {u v : List Int} (hu : okL u = true) (hv : okL v = true)
    (h : Nat.beq (Fw u) (Fw v) = true) : el u = el v := el_eq_Fw hu hv h

theorem cent_i : el iW * qz = qz * el iW := by
  rw [qz_eq, ← el_append, ← el_append]
  exact eqW (by decide) (by decide) (by quickRfl)

theorem cent_j : el jW * qz = qz * el jW := by
  rw [qz_eq, ← el_append, ← el_append]
  exact eqW (by decide) (by decide) (by quickRfl)

theorem pow4_i : (el iW) ^ 4 = 1 := by
  have e : el (iW ++ iW ++ iW ++ iW) = el [] := eqW (by decide) (by decide) (by quickRfl)
  rw [el_append, el_append, el_append, el_nil] at e
  rw [show (4 : ℕ) = 1 + 1 + 1 + 1 from rfl, pow_succ, pow_succ, pow_succ, pow_one]
  exact e

theorem sq_j : (el jW) ^ 2 = (el iW) ^ 2 := by
  have e : el (jW ++ jW) = el (iW ++ iW) := eqW (by decide) (by decide) (by quickRfl)
  rw [el_append, el_append] at e
  rw [pow_two, pow_two]; exact e

theorem conj_ji : el jW * el iW * (el jW)⁻¹ = (el iW)⁻¹ := by
  have e : el (jW ++ iW) = el (iW ++ iW ++ iW ++ jW) := eqW (by decide) (by decide) (by quickRfl)
  rw [el_append, el_append, el_append, el_append] at e
  have h4 := pow4_i
  have hinv : (el iW)⁻¹ = el iW * el iW * el iW := by
    apply inv_eq_of_mul_eq_one_right
    rw [← h4]
    simp only [pow_succ, pow_zero, one_mul, mul_assoc]
  rw [e, hinv]
  simp only [mul_assoc, mul_inv_cancel, mul_one]

theorem ne_i2 : (el iW) ^ 2 ≠ 1 := by
  have h := el_ne_one (u := iW ++ iW) (by decide) (by quickRfl)
  rw [el_append] at h
  rw [pow_two]; exact h

theorem el_pow_word (w : List Int) (n : ℕ) : (el w) ^ n = el (List.replicate n w).flatten := by
  induction n with
  | zero => simp [el_nil]
  | succ n ih =>
    rw [pow_succ, ih, List.replicate_succ', List.flatten_append, List.flatten_singleton, el_append]

@[expose] def sW (a b : ℕ) : List Int := (List.replicate a iW).flatten ++ (List.replicate b jW).flatten

theorem el_sW (a b : ℕ) : el (sW a b) = (el iW) ^ a * (el jW) ^ b := by
  rw [sW, el_append, el_pow_word, el_pow_word]

theorem hU_of (a b : ℕ) (uw rw' : List Int) (hu : okL uw = true) (hr : okL rw' = true)
    (hs : okL (sW a b) = true)
    (hc : Nat.beq (Fw (uw ++ zW)) (Fw (zW ++ uw)) = true)
    (he : Nat.beq (Fw (uw ++ rw')) (Fw (sW a b ++ uw)) = true) :
    ∃ u : J, u * qz = qz * u ∧ u * el rw' * u⁻¹ = (el iW) ^ a * (el jW) ^ b := by
  have hok : ∀ {u v : List Int}, okL u = true → okL v = true → okL (u ++ v) = true := by
    intro u v hu hv
    simp only [okL, List.all_append, Bool.and_eq_true] at hu hv ⊢
    exact ⟨hu, hv⟩
  refine ⟨el uw, ?_, ?_⟩
  · have := eqW (hok hu (by decide)) (hok (by decide) hu) hc
    rw [el_append, el_append, ← qz_eq] at this
    exact this
  · have := eqW (hok hu hr) (hok hs hu) he
    rw [el_append, el_append, el_sW] at this
    exact mul_inv_eq_iff_eq_mul.2 this

theorem rmem_one : el ([] : List Int) ∈ ({1, (el iW) ^ 2, el iW} : Set J) := by
  rw [el_nil]; exact Or.inl rfl

theorem rmem_i : el iW ∈ ({1, (el iW) ^ 2, el iW} : Set J) := Or.inr (Or.inr rfl)

theorem rmem_i2 : el (iW ++ iW) ∈ ({1, (el iW) ^ 2, el iW} : Set J) := by
  rw [el_append, ← pow_two]; exact Or.inr (Or.inl rfl)

theorem hU_J : ∀ a b : ℕ, a < 4 → b < 2 → ∃ u : J, u * qz = qz * u ∧
    ∃ r ∈ ({1, (el iW) ^ 2, el iW} : Set J), u * r * u⁻¹ = (el iW) ^ a * (el jW) ^ b := by
  intro a b ha hb
  interval_cases a <;> interval_cases b
  · obtain ⟨u, h1, h2⟩ := hU_of 0 0 [] [] (by decide) (by decide) (by decide) (by quickRfl) (by quickRfl)
    exact ⟨u, h1, _, rmem_one, h2⟩
  · obtain ⟨u, h1, h2⟩ := hU_of 0 1 u1W iW (by decide) (by decide) (by decide) (by quickRfl) (by quickRfl)
    exact ⟨u, h1, _, rmem_i, h2⟩
  · obtain ⟨u, h1, h2⟩ := hU_of 1 0 [] iW (by decide) (by decide) (by decide) (by quickRfl) (by quickRfl)
    exact ⟨u, h1, _, rmem_i, h2⟩
  · obtain ⟨u, h1, h2⟩ := hU_of 1 1 u2W iW (by decide) (by decide) (by decide) (by quickRfl) (by quickRfl)
    exact ⟨u, h1, _, rmem_i, h2⟩
  · obtain ⟨u, h1, h2⟩ := hU_of 2 0 [] (iW ++ iW) (by decide) (by decide) (by decide) (by quickRfl)
      (by quickRfl)
    exact ⟨u, h1, _, rmem_i2, h2⟩
  · obtain ⟨u, h1, h2⟩ := hU_of 2 1 u3W iW (by decide) (by decide) (by decide) (by quickRfl) (by quickRfl)
    exact ⟨u, h1, _, rmem_i, h2⟩
  · obtain ⟨u, h1, h2⟩ := hU_of 3 0 jW iW (by decide) (by decide) (by decide) (by quickRfl) (by quickRfl)
    exact ⟨u, h1, _, rmem_i, h2⟩
  · obtain ⟨u, h1, h2⟩ := hU_of 3 1 u4W iW (by decide) (by decide) (by decide) (by quickRfl) (by quickRfl)
    exact ⟨u, h1, _, rmem_i, h2⟩

theorem hR_J : ∀ r ∈ ({1, (el iW) ^ 2, el iW} : Set J), qz * r ∈ commutatorSet J := by
  intro r hr
  rcases hr with rfl | rfl | rfl
  · rw [mul_one]; exact wit_z
  · rw [pow_two]; exact wit_22
  · exact wit_44

theorem el_one_eq : el [1] = nrm₁ := by simp [el, signedWord, letter]

theorem el_two_eq : el [2] = nrm₂ := by simp [el, signedWord, letter]

theorem nrm1_cent : nrm₁ * qz = qz * nrm₁ := by
  have h := nrm₁_qz
  calc nrm₁ * qz = (nrm₁ * qz * nrm₁⁻¹) * nrm₁ := by group
    _ = qz * nrm₁ := by rw [h]

theorem nrm1_pow3 : nrm₁ ^ 3 = 1 := by
  have e : el ([1] ++ [1] ++ [1]) = el [] := eqW (by decide) (by decide) (by quickRfl)
  rw [el_append, el_append, el_nil, el_one_eq] at e
  rw [show (3 : ℕ) = 1 + 1 + 1 from rfl, pow_succ, pow_succ, pow_one]
  exact e

theorem nrm1_ne : nrm₁ ≠ 1 := by
  rw [← el_one_eq]
  exact el_ne_one (u := [1]) (by decide) (by quickRfl)

theorem card_cent_qz (hle : Nat.card (Subgroup.centralizer ({qz} : Set J)) ≤ 31944) :
    Nat.card (Subgroup.centralizer ({qz} : Set J)) = 31944 := by
  haveI : Finite J := CertificateChecks.KernelJ4Hub.finite_J
  set C := Subgroup.centralizer ({qz} : Set J) with hCdef
  have hQ : Q11 ≤ C := fun g hg => by
    rw [hCdef, Subgroup.mem_centralizer_singleton_iff]
    exact (CFSG.LeanEval.Ore.J4D.central_of center_Q11 g hg).symm
  have h1331 : 1331 ∣ Nat.card C := by
    have := Subgroup.card_dvd_of_le hQ
    rwa [card_Q11, show (11 : ℕ) ^ 3 = 1331 by norm_num] at this
  have hiC : el iW ∈ C := Subgroup.mem_centralizer_singleton_iff.2 cent_i
  have hjC : el jW ∈ C := Subgroup.mem_centralizer_singleton_iff.2 cent_j
  have hRC : Subgroup.closure ({el iW, el jW} : Set J) ≤ C := by
    rw [Subgroup.closure_le]
    rintro y (rfl | rfl)
    · exact hiC
    · exact hjC
  have h8 : 8 ∣ Nat.card C := by
    have := Subgroup.card_dvd_of_le hRC
    rwa [q8_card pow4_i sq_j conj_ji ne_i2] at this
  have h3 : 3 ∣ Nat.card C := by
    have hm : nrm₁ ∈ C := Subgroup.mem_centralizer_singleton_iff.2 nrm1_cent
    have h := orderOf_dvd_natCard (⟨nrm₁, hm⟩ : C)
    haveI : Fact (Nat.Prime 3) := ⟨by norm_num⟩
    rwa [Subgroup.orderOf_mk, orderOf_eq_prime nrm1_pow3 nrm1_ne] at h
  have h31944 : 31944 ∣ Nat.card C := by
    have h1 : 1331 * 8 ∣ Nat.card C :=
      Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) h1331 h8
    have h2 : 1331 * 8 * 3 ∣ Nat.card C :=
      Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) h1 h3
    simpa using h2
  exact Nat.le_antisymm hle (Nat.le_of_dvd Nat.card_pos h31944)

theorem data11 (hle : Nat.card (Subgroup.centralizer ({qz} : Set J)) ≤ 31944) :
    Data11 qz nrm₂ (el iW) (el jW) :=
  { ht := orderOf_qz
    hn := mul_inv_eq_iff_eq_mul.2 (by have := nrm₂_qz; exact mul_inv_eq_iff_eq_mul.1 this)
    hC := card_cent_qz hle
    hi := cent_i
    hj := cent_j
    hi4 := pow4_i
    hj2 := sq_j
    hji := conj_ji
    hi2 := ne_i2
    hU := hU_J
    hR := hR_J
    h121 := fun g => by
      have := CFSG.LeanEval.Ore.J4P.no_order_121 g
      simpa using this }

/-- **the covering for 11A**, given `|C(qz)| ≤ 31944` -/
theorem hodd_11A_of_bound (hle : Nat.card (Subgroup.centralizer ({qz} : Set J)) ≤ 31944) :
    ∀ g ∈ Subgroup.centralizer ({qz} : Set J), qz ∈ Subgroup.zpowers g →
      (∀ q, q.Prime → q ≠ 2 → q < 11 → ¬ q ∣ orderOf g) → g ∈ commutatorSet J := by
  haveI : Finite J := CertificateChecks.KernelJ4Hub.finite_J
  exact cover11 (data11 hle)

end CFSG.LeanEval.Ore.J4P11A