module

public import LeanEval.FiveTransitive.Hyp
public import LeanEval.FiveTransitive.LieAClass
public import LeanEval.FiveTransitive.LieAIndex
public import CFSG.Open.OrderForm
public import LeanEval.FiveTransitive.ClassSize
public import CFSG.Adapters.LinearCatalog
public import CFSG.Permutation.FiveTransitive.HighDegreeManningSupport
public import LeanEval.FiveTransitive.AltNumeric

public section

namespace CFSG.Applications.LeanEval.FiveTransitive

open Equiv MulAction

/-- Final arithmetic of the CC route for `PSL(D, Q)`, `D = r + 2`, `X = Q^(D-1)`, using the weak
Patton bound `Q^D - Q ≤ n (Q - 1)`, i.e. `(e+1) X - (e+1) ≤ n e`. -/
theorem lieA_arith (e X n C : ℕ) (he : 1 ≤ e) (hX : (e + 1) ^ 2 ≤ X) (hn : 81 ≤ n)
    (hC : C * e ≤ ((e + 1) * X - 1) * (X - 1))
    (hb : (e + 1) * X - (e + 1) ≤ n * e)
    (hcc : (n - 2) * (n - 3) ≤ C) : False := by
  have hX1 : 1 ≤ X := by nlinarith
  by_cases hsmall : C ≤ 6005
  · have : 77 * 78 ≤ (n - 2) * (n - 3) := Nat.mul_le_mul (by omega) (by omega)
    omega
  have hsmall := not_le.mp hsmall
  have hX6 : 6 * e + 1 ≤ X := by
    by_contra hlt
    have hlt' : X ≤ 6 * e := by omega
    rcases Nat.lt_or_ge e 4 with h | h
    · have hCe : C * e ≤ ((e + 1) * X - 1) * (X - 1) := hC
      have hXe : X ≤ 18 := by omega
      have : ((e + 1) * X - 1) * (X - 1) ≤ 71 * 17 := by
        apply Nat.mul_le_mul
        · have : (e + 1) * X ≤ 4 * 18 := Nat.mul_le_mul (by omega) hXe
          omega
        · omega
      have : 6005 * e < C * e := Nat.mul_lt_mul_of_pos_right hsmall (by omega)
      nlinarith
    · nlinarith
  obtain ⟨Y, rfl⟩ : ∃ Y, X = Y + 1 := ⟨X - 1, by omega⟩
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  simp only [Nat.add_sub_cancel] at hC hcc hb
  have h1 : (m + 3 - 2) = m + 1 := by omega
  have hA : (e + 1) * (Y + 1) - 1 = (e + 1) * Y + e := by
    have : (e + 1) * (Y + 1) = (e + 1) * Y + e + 1 := by ring
    omega
  have hA' : (e + 1) * (Y + 1) - (e + 1) = (e + 1) * Y := by
    have : (e + 1) * (Y + 1) = (e + 1) * Y + (e + 1) := by ring
    omega
  rw [hA] at hC
  rw [hA'] at hb
  rw [h1] at hcc
  zify at hC hb hcc hX6 ⊢
  have hm : (0 : ℤ) ≤ m := by positivity
  nlinarith [mul_le_mul_of_nonneg_left hcc (by positivity : (0:ℤ) ≤ e * e),
    mul_nonneg hm (by positivity : (0:ℤ) ≤ e)]

open Finset in
theorem orderA_mul_out (n qc e : ℕ) (hn : 1 ≤ n) (hqc : 2 ≤ qc) :
    CFSG.Open.orderA n qc * (Nat.gcd (n + 1) (qc - 1) * e * 2) =
      2 * e * (qc ^ (n * (n + 1) / 2) * ∏ i ∈ Icc 2 (n + 1), (qc ^ i - 1)) := by
  unfold CFSG.Open.orderA
  have hg : Nat.gcd (n + 1) (qc - 1) ∣ qc ^ (n * (n + 1) / 2) * ∏ i ∈ Icc 2 (n + 1), (qc ^ i - 1) := by
    refine (Nat.gcd_dvd_right _ _).trans ?_
    refine Dvd.dvd.mul_left ?_ _
    refine Dvd.dvd.trans ?_ (Finset.dvd_prod_of_mem _ (show 2 ∈ Icc 2 (n + 1) by simp; omega))
    obtain ⟨u, rfl⟩ : ∃ u, qc = u + 1 := ⟨qc - 1, by omega⟩
    exact ⟨u + 2, by simp only [Nat.add_sub_cancel]; ring_nf; omega⟩
  rw [mul_comm (Nat.gcd _ _ * e) 2, ← mul_assoc, mul_comm (Nat.gcd _ _) e]
  calc _ = (qc ^ (n * (n + 1) / 2) * ∏ i ∈ Icc 2 (n + 1), (qc ^ i - 1)) / Nat.gcd (n + 1) (qc - 1) *
        Nat.gcd (n + 1) (qc - 1) * (2 * e) := by ring
    _ = _ := by rw [Nat.div_mul_cancel hg]; ring

/-- **Node LIE-A.** The socle cannot be `PSL(r+1,q)` with `r ≥ 2`
(CC route: needs `psl_index_ge`, open). -/
theorem SocleSetup.not_lie_A_of_dvd {X : Type} [Fintype X] [DecidableEq X]
    {P : Subgroup (Perm X)} {N : Subgroup P} (h : SocleSetup P N)
    (d : TauCeti.ValidLieTypeIndex) (hd : ∃ r q, d.1 = .A r q ∧ 2 ≤ r)
    (e : N ≃* (TauCeti.CFSGIndex.lie d).Group)
    (hdl : ∀ (s : ℕ) (q : TauCeti.PrimePower) (hv : (TauCeti.LieTypeIndex.A (s + 2) q).Valid),
      d = ⟨TauCeti.LieTypeIndex.A (s + 2) q, hv⟩ →
        (Fintype.card X).descFactorial 5 ∣
          CFSG.Open.orderA (s + 2) q.card *
            (Nat.gcd (s + 2 + 1) (q.card - 1) * q.exponent * 2)) : False := by
  classical
  have hdl0 := hdl
  obtain ⟨r0, q, hdq, hr⟩ := hd
  obtain ⟨idx, hv⟩ := d
  simp only at hdq
  subst hdq
  haveI : Fact q.p.Prime := ⟨q.prime_p⟩
  obtain ⟨s, rfl⟩ : ∃ s, r0 = s + 2 := ⟨r0 - 2, by omega⟩
  let e2 : N ≃* Matrix.ProjectiveSpecialLinearGroup (Fin (s + 1 + 2)) (GaloisField q.p q.exponent) :=
    e.trans (CFSG.ClassicalModels.linearCatalogCandidateEquivPSL (s + 2) q hv)
  letI : Fintype (GaloisField q.p q.exponent) := Fintype.ofFinite _
  have hF : Fintype.card (GaloisField q.p q.exponent) = q.p ^ q.exponent := by
    rw [← Nat.card_eq_fintype_card]; exact GaloisField.card _ _ q.exponent_pos.ne'
  have hQ2 : 2 ≤ Fintype.card (GaloisField q.p q.exponent) := by
    rw [hF]
    exact q.prime_p.two_le.trans (Nat.le_self_pow q.exponent_pos.ne' _)
  obtain ⟨g0, hg0, hcls⟩ := exists_transvection_class (F := GaloisField q.p q.exponent) (s + 1)
  set gN : N := e2.symm g0 with hgNdef
  have hgN : gN ≠ 1 := by
    intro h1
    apply hg0
    have := congrArg e2 h1
    simpa [hgNdef] using this
  have hclass : Nat.card {y : N // IsConj gN y} =
      Nat.card {y : Matrix.ProjectiveSpecialLinearGroup (Fin (s + 1 + 2))
        (GaloisField q.p q.exponent) // IsConj g0 y} := by
    apply Nat.card_congr
    refine Equiv.subtypeEquiv e2.toEquiv (fun y => ⟨fun hy => ?_, fun hy => ?_⟩)
    · have := MonoidHom.map_isConj e2.toMonoidHom hy
      simpa [hgNdef] using this
    · have := MonoidHom.map_isConj e2.symm.toMonoidHom hy
      simpa [hgNdef] using this
  have h81 := h.card_ge
  -- the moved points of `gN`
  have hne1 : ((gN : P) : Perm X) ≠ 1 := by
    intro h1
    apply hgN
    exact Subtype.ext (Subtype.ext h1)
  have hmoved := CFSG.FiveTransitive.HighDegreeManningSupport.degree_le_two_mul_support P
    (by omega) h.five h.notAlt (g := ((gN : P) : Perm X)) (gN : P).2 hne1
  have hset : (Finset.univ.filter fun x : X => gN • x ≠ x) = ((gN : P) : Perm X).support := by
    ext x
    simp [Equiv.Perm.mem_support, Subgroup.smul_def]
  have hm5 : 5 ≤ (Finset.univ.filter fun x : X => gN • x ≠ x).card := by
    rw [hset]; omega
  have hmle : (Finset.univ.filter fun x : X => gN • x ≠ x).card ≤ Fintype.card X :=
    Finset.card_le_univ _
  have hcc := descFactorial_four_le_card_conj h.four gN hm5
  generalize (Finset.univ.filter fun x : X => gN • x ≠ x).card = m at hm5 hmle hcc
  rw [hclass] at hcc
  generalize hC : Nat.card {y : Matrix.ProjectiveSpecialLinearGroup (Fin (s + 1 + 2))
        (GaloisField q.p q.exponent) // IsConj g0 y} = C at hcc hcls
  -- index of the point stabiliser
  obtain ⟨x⟩ : Nonempty X := Fintype.card_pos_iff.mp (by omega)
  haveI h4' : IsMultiplyPretransitive N X 4 := h.four
  haveI h2' : IsMultiplyPretransitive N X 2 :=
    isMultiplyPretransitive_of_le (n := 4) (by norm_num) (by rw [Nat.card_eq_fintype_card]; omega)
  haveI : IsPretransitive N X := isPretransitive_of_is_two_pretransitive
  have hidx : (stabilizer N x).index = Fintype.card X := by
    rw [index_stabilizer_of_transitive N x, Nat.card_eq_fintype_card]
  have hidx' : ((stabilizer N x).map e2.toMonoidHom).index = Fintype.card X := by
    rw [← hidx]; exact Subgroup.index_map_equiv (stabilizer N x) e2
  have hne : (stabilizer N x).map e2.toMonoidHom ≠ ⊤ := by
    intro htop
    rw [htop, Subgroup.index_top] at hidx'
    omega
  generalize hQ : Fintype.card (GaloisField q.p q.exponent) = Q at hcls hQ2
  have hQc : 2 ≤ q.p ^ q.exponent :=
    q.prime_p.two_le.trans (Nat.le_self_pow q.exponent_pos.ne' _)
  have hdl := hdl0 s q hv rfl
  have hdl' : (Fintype.card X).descFactorial 5 ∣
      2 * q.exponent * ((q.p ^ q.exponent) ^ ((s + 2) * (s + 2 + 1) / 2) *
        ∏ i ∈ Finset.Icc 2 (s + 2 + 1), ((q.p ^ q.exponent) ^ i - 1)) := by
    rw [orderA_mul_out (s + 2) q.card q.exponent (by omega)
      (by rw [TauCeti.PrimePower.card_def]; exact hQc), TauCeti.PrimePower.card_def] at hdl
    exact hdl
  have hb : Q ^ (s + 1 + 2) - Q ≤ Fintype.card X * (Q - 1) := by
    have := psl_index_ge_weak' (F := GaloisField q.p q.exponent) (s + 1) (by omega) _ hne
      (by rw [hidx']; exact h81) q.p q.exponent q.prime_p q.exponent_pos hF
      (by rw [hidx', hF]; exact hdl')
    rw [hidx', hQ] at this
    exact this
  obtain ⟨e', rfl⟩ : ∃ e', Q = e' + 1 := ⟨Q - 1, by omega⟩
  obtain ⟨k, hk⟩ : ∃ k, Fintype.card X = k + 3 := ⟨Fintype.card X - 3, by omega⟩
  have hcc' : (k + 1) * k ≤ C := by
    rw [hk, descFactorial_four_eq] at hcc
    have hmle' : m * (m - 1) ≤ (k + 3) * (k + 2) := by
      rw [hk] at hmle
      exact Nat.mul_le_mul hmle (by omega)
    have := hcc.trans (Nat.mul_le_mul_left C hmle')
    refine Nat.le_of_mul_le_mul_right ?_ (show 0 < (k + 3) * (k + 2) by positivity)
    nlinarith [this]
  have hpow : (e' + 1) ^ (s + 1 + 2) = (e' + 1) * (e' + 1) ^ (s + 2) := by
    rw [show s + 1 + 2 = (s + 2) + 1 by omega, pow_succ]; ring
  have hpow2 : (e' + 1) ^ (s + 1 + 1) = (e' + 1) ^ (s + 2) := by
    congr 1
  rw [hpow, hpow2] at hcls
  simp only [Nat.add_sub_cancel] at hcls
  refine lieA_arith e' ((e' + 1) ^ (s + 2)) (k + 3) C (by omega)
    ?_ (by omega) hcls ?_ (by simpa using hcc')
  · exact Nat.pow_le_pow_right (by omega) (by omega)
  · have := hb
    rw [hpow, hk] at this
    simpa [Nat.add_sub_cancel] using this

end CFSG.Applications.LeanEval.FiveTransitive
