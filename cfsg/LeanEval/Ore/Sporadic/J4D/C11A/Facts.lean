module

public import LeanEval.Ore.Sporadic.J4D.Odd11
public import LeanEval.Ore.Sporadic.Local.Cyclic
public import CFSG.LocalAnalysis.RankFourTheoremC.PEmpty.SimsSporJ4Cent

/-!
# J4, 11A: local facts about `Q = Q11 = ⟨qx, qy⟩` and `qz = [qx, qy]`

* `conj_qx_of_noncentral`: every `q ∈ Q ∖ ⟨qz⟩` is conjugate to `qx` (the non-central branch of
  `Ext11.classify`), hence `|C(q)| = 242` (`card_cent_noncentral`);
* `no_inv_cent_Q`: no involution centralises `Q` (`|C(2A)|`, `|C(2B)|` have 11-part 11);
* `comm_mem_Z`: commutators of elements of `Q` lie in `⟨qz⟩`.
-/

public section

namespace CFSG.LeanEval.Ore.J4D.C11A

open CFSG.Sporadic.J4 CFSG.Sporadic.J4Schreier CFSG.LeanEval.Ore.J4D Subgroup

theorem hcen : ∀ g ∈ Q11, qz * g = g * qz := central_of center_Q11

theorem qz11 : qz ^ 11 = 1 := ext11.z11

/-- the non-central branch of `Ext11.classify` -/
theorem conj_qx_of_noncentral {q : J} (hq : q ∈ Q11) (hqZ : q ∉ zpowers qz) :
    ∃ g : J, g * qx * g⁻¹ = q := by
  have H := ext11
  have a1 : CFSG.LeanEval.Ore.J4D.Ext11.Acts qx qy qz nrm₁ !![7, 3; 3, 3] :=
    H.acts_gen (P1 := 7) (P2 := 3) (Q1 := 3) (Q2 := 3) (R1 := 2) (R2 := 9) (k := 1)
      (by rw [nrm₁_qx]; rfl) (by rw [nrm₁_qy]; rfl) (by rw [nrm₁_qz, pow_one])
  have a2 : CFSG.LeanEval.Ore.J4D.Ext11.Acts qx qy qz nrm₂ !![8, 10; 6, 5] :=
    H.acts_gen (P1 := 8) (P2 := 6) (Q1 := 10) (Q2 := 5) (R1 := 3) (R2 := 8) (k := 2)
      (by rw [nrm₂_qx]; rfl) (by rw [nrm₂_qy]; rfl) nrm₂_qz
  obtain ⟨a, b, c, rfl⟩ := H.normal_form hq
  have hv : (![a, b] : Fin 2 → ZMod 11) ≠ 0 := by
    intro hv
    have ha : a = 0 := by simpa using congrFun hv 0
    have hb : b = 0 := by simpa using congrFun hv 1
    subst ha hb
    apply hqZ
    have : Ee qx qy qz 0 0 c = qz ^ c.val := by simp [Ee]
    rw [this]; exact Subgroup.npow_mem_zpowers _ _
  obtain ⟨g, hg, hgv⟩ := matAB_transitive ![a, b] ![1, 0] hv (by
    intro h; have := congrFun h 0; simp at this; exact absurd this (by decide))
  obtain ⟨h, hh⟩ := H.acts_closure a1 a2 hg
  obtain ⟨c', hc'⟩ := hh ![a, b] c
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons] at hc'
  rw [hgv] at hc'
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons] at hc'
  have hx : Ee qx qy qz 1 0 c' = qx * qz ^ c'.val := by
    unfold Ee; rw [val_one']; simp
  rw [hx] at hc'
  obtain ⟨k, hk⟩ : ∃ k : ℕ, qz ^ (10 * k) = qz ^ c'.val := by
    refine ⟨(10 * c').val, ?_⟩
    rw [pvn H.z11 (10 * (10 * c').val)]
    congr 2
    push_cast
    simp [ZMod.natCast_zmod_val]
    have h : (100 : ZMod 11) = 1 := by decide
    calc (10 : ZMod 11) * (10 * c') = 100 * c' := by ring
      _ = c' := by rw [h, one_mul]
  refine ⟨h⁻¹ * qy ^ k, ?_⟩
  have hy := H.y_conj_x k
  rw [hk] at hy
  calc h⁻¹ * qy ^ k * qx * (h⁻¹ * qy ^ k)⁻¹ = h⁻¹ * (qy ^ k * qx * (qy ^ k)⁻¹) * h := by group
    _ = h⁻¹ * (qx * qz ^ c'.val) * h := by rw [hy]
    _ = h⁻¹ * (h * Ee qx qy qz a b c * h⁻¹) * h := by rw [hc']
    _ = Ee qx qy qz a b c := by group

theorem card_cent_noncentral {q : J} (hq : q ∈ Q11) (hqZ : q ∉ zpowers qz) :
    Nat.card (centralizer ({q} : Set J)) = 242 := by
  obtain ⟨g, hg⟩ := conj_qx_of_noncentral hq hqZ
  obtain ⟨h, hh⟩ := isConj_iff.1 pJ_conj_qx
  rw [← hg, CFSG.LeanEval.Ore.Cyclic.card_centralizer_conj, ← CFSG.LeanEval.Ore.Cyclic.card_centralizer_conj h,
    hh, CFSG.LeanEval.Ore.J4P.card_cent_pJ]

theorem no_inv_cent_Q {t : J} (ht : orderOf t = 2) : ¬ (Q11 ≤ centralizer ({t} : Set J)) := by
  intro hle
  haveI : Finite J := CertificateChecks.KernelJ4Hub.finite_J
  have hd := Subgroup.card_dvd_of_le hle
  rw [card_Q11] at hd
  have hsq : t * t = 1 := by
    have h2 := pow_orderOf_eq_one t
    rw [ht] at h2
    rw [← sq]; exact h2
  have hne : t ≠ 1 := by rintro rfl; rw [orderOf_one] at ht; omega
  rcases CFSG.Sporadic.J4.QT.inv_conj_root CFSG.Sporadic.J4.j4Facts hsq hne with h | h
  · rw [← CFSG.LocalAnalysis.RankFourTheoremC.PEmpty.SimsSporJ4.card_centralizer_eq_of_isConj h,
      CFSG.QuasithinUnique.A5.card_centralizer_eta_one] at hd
    norm_num at hd
  · rw [← CFSG.LocalAnalysis.RankFourTheoremC.PEmpty.SimsSporJ4.card_centralizer_eq_of_isConj h,
      CFSG.Sporadic.J4.QT2.card_centralizer_eta_three] at hd
    norm_num at hd

/-- commutators in `Q` are powers of `qz` -/
theorem comm_Q {g q : J} (hg : g ∈ Q11) (hq : q ∈ Q11) : ∃ k : ℕ, g * q = q * g * qz ^ k := by
  have H := ext11
  obtain ⟨a, b, c, rfl⟩ := H.normal_form hg
  obtain ⟨a', b', c', rfl⟩ := H.normal_form hq
  refine ⟨(10 * (a' * b) - 10 * (a * b')).val, ?_⟩
  have hz : qz ^ (10 * (a' * b) - 10 * (a * b')).val =
      Ee qx qy qz 0 0 (10 * (a' * b) - 10 * (a * b')) := by simp [Ee]
  rw [hz, H.Ee_mul, H.Ee_mul, H.Ee_mul]
  exact H.Ee_congr (by ring) (by ring) (by ring)

theorem orderOf_of_Q {q : J} (hq : q ∈ Q11) (h1 : q ≠ 1) : orderOf q = 11 := by
  haveI : Fact (Nat.Prime 11) := ⟨by norm_num⟩
  exact orderOf_eq_prime (pow_of_exponent exponent_Q11 q hq) h1

end CFSG.LeanEval.Ore.J4D.C11A
