module

public import LeanEval.FiveTransitive.Hyp
public import CFSG.Dihedral.Glauberman.DicksonMaxList
public import CFSG.ThirdParty.QiuzhenCFSG.GorensteinWalter.PGL2Cardinality
public import CFSG.Assembly.OrderReductions.LinearOrders
public import CFSG.Adapters.LinearCatalog
public import CFSG.Permutation.FiveTransitive.Reduction
public import LeanEval.FiveTransitive.AltNumeric

public section

namespace CFSG.Applications.LeanEval.FiveTransitive

open Equiv MulAction BenderSuzuki.MatrixGroups

section Key

variable {F : Type} [Field F] [Finite F] {p f : ℕ} [hp : Fact p.Prime]

/-- `|PSL(2,Q)| · gcd(2,Q-1) = Q(Q²-1)`. -/
theorem card_psl2_mul_gcd {K : Type*} [Field K] [Finite K] :
    Nat.card (PSL2MatrixGroup K) * Nat.gcd 2 (Nat.card K - 1) =
      Nat.card K * (Nat.card K ^ 2 - 1) := by
  have h : Nat.card (PSL2MatrixGroup K) = Nat.card K * (Nat.card K ^ 2 - 1) /
      Nat.gcd 2 (Nat.card K - 1) := by
    have h := CFSG.OrderReductions.LinearOrders.card_projectiveSpecialLinear K 2
      (by norm_num)
    simpa using h
  have hd : Nat.gcd 2 (Nat.card K - 1) ∣ Nat.card K * (Nat.card K ^ 2 - 1) := by
    refine Dvd.dvd.mul_left ?_ _
    refine (Nat.gcd_dvd_right _ _).trans ?_
    obtain ⟨a, ha⟩ : ∃ a, Nat.card K = a + 1 := ⟨Nat.card K - 1, by have := Nat.card_pos (α := K); omega⟩
    rw [ha]
    refine ⟨a + 2, ?_⟩
    simp only [Nat.add_sub_cancel]
    apply Nat.sub_eq_of_eq_add; ring
  rw [h]
  exact Nat.div_mul_cancel hd

private lemma arith_final (Q h g idx PSL : ℕ) (hQ : 20 ≤ Q) (hg : 0 < g)
    (hmain : g * h ≤ Q * (Q - 1)) (hPSL : PSL * g = Q * (Q ^ 2 - 1)) (hcard : h * idx = PSL) :
    Q < idx := by
  by_contra hle
  simp only [not_lt] at hle
  obtain ⟨a, rfl⟩ : ∃ a, Q = a + 1 := ⟨Q - 1, by omega⟩
  have e1 : (a + 1) ^ 2 - 1 = a * (a + 2) := by
    apply Nat.sub_eq_of_eq_add; ring
  rw [e1] at hPSL
  simp only [Nat.add_sub_cancel] at hmain
  have h1 : g * h * idx ≤ (a + 1) * a * (a + 1) := Nat.mul_le_mul hmain hle
  have h2 : g * h * idx = (a + 1) * (a * (a + 2)) := by
    rw [← hPSL, ← hcard]; ring
  nlinarith

private lemma arith_sub (q0 Q : ℕ) (h2 : 2 ≤ q0) (hQ : q0 ^ 2 ≤ Q) :
    2 * (q0 * (q0 ^ 2 - 1)) ≤ Q * (Q - 1) := by
  have h3 : 2 * q0 ≤ q0 ^ 2 := by nlinarith
  calc 2 * (q0 * (q0 ^ 2 - 1)) = (2 * q0) * (q0 ^ 2 - 1) := by ring
    _ ≤ q0 ^ 2 * (q0 ^ 2 - 1) := Nat.mul_le_mul_right _ h3
    _ ≤ Q * (Q - 1) := Nat.mul_le_mul hQ (Nat.sub_le_sub_right hQ 1)

private lemma two_m_le (hf : f ≠ 0) {m : ℕ} (h : 2 * m ∣ f) : 2 * m ≤ f :=
  Nat.le_of_dvd (Nat.pos_of_ne_zero hf) h

private lemma card_le_fact_of_alt (k : ℕ) {H : Type*} [Group H] [Finite H]
    (e : H ≃* alternatingGroup (Fin k)) : Nat.card H ≤ k.factorial := by
  rw [Nat.card_congr e.toEquiv]
  calc Nat.card (alternatingGroup (Fin k)) ≤ Nat.card (Perm (Fin k)) :=
        Subgroup.card_le_card_group _
    _ = k.factorial := by rw [Nat.card_perm, Nat.card_eq_fintype_card, Fintype.card_fin]

private lemma card_le_fact_of_perm (k : ℕ) {H : Type*} [Group H] [Finite H]
    (e : H ≃* Perm (Fin k)) : Nat.card H ≤ k.factorial := by
  rw [Nat.card_congr e.toEquiv, Nat.card_perm, Nat.card_eq_fintype_card, Fintype.card_fin]

/-- A proper subgroup of `PSL(2,Q)`, `Q ≥ 20`, has index at least `Q + 1`. -/
theorem psl2_index_gt (hF : Nat.card F = p ^ f) (hQ : 20 ≤ p ^ f)
    (H : Subgroup (PSL2MatrixGroup F)) (hH : H ≠ ⊤) : p ^ f < H.index := by
  classical
  have hf0 : f ≠ 0 := by
    rintro rfl
    simp at hQ
  have hfin : Finite H := inferInstance
  set Q := p ^ f with hQdef
  set g := Nat.gcd 2 (Q - 1) with hgdef
  have hg2 : g ≤ 2 := Nat.le_of_dvd (by norm_num) (Nat.gcd_dvd_left _ _)
  have hgd : g ∣ Q - 1 := Nat.gcd_dvd_right _ _
  have hgpos : 0 < g := Nat.gcd_pos_of_pos_left _ (by norm_num)
  have hPSL : Nat.card (PSL2MatrixGroup F) * g = Q * (Q ^ 2 - 1) := by
    have := card_psl2_mul_gcd (K := F)
    rwa [hF] at this
  have hQQ : Q ≤ Q * Q := Nat.le_mul_of_pos_right _ (by omega)
  -- the key bound
  have hmain : g * Nat.card H ≤ Q * (Q - 1) := by
    have hQ1 : (Q + 1) / g * g ≤ Q + 1 := Nat.div_mul_le_self _ _
    have hQ1' : (Q - 1) / g * g = Q - 1 := Nat.div_mul_cancel hgd
    have hbig : 2 * Q ≤ Q * (Q - 1) := by
      have : 2 ≤ Q - 1 := by omega
      nlinarith
    have hbig2 : Q + 1 ≤ Q * (Q - 1) := by
      have : 2 ≤ Q - 1 := by omega
      nlinarith
    have hbig3 : 2 * (Q + 1) ≤ Q * (Q - 1) := by
      have : 19 ≤ Q - 1 := by omega
      nlinarith
    have hbig4 : 2 * 120 ≤ Q * (Q - 1) := by
      have : 19 ≤ Q - 1 := by omega
      nlinarith
    have hdivle : (Q - 1) / g ≤ (Q + 1) / g := Nat.div_le_div_right (by omega)
    have hdivpos : 0 < (Q + 1) / g := Nat.div_pos (by omega) hgpos
    have hdiv : ∀ z : ℕ, (z ∣ (Q + 1) / g ∨ z ∣ (Q - 1) / g) → g * z ≤ Q + 1 := by
      intro z hz
      have hz' : z ≤ (Q + 1) / g := by
        rcases hz with hz | hz
        · exact Nat.le_of_dvd hdivpos hz
        · exact (Nat.le_of_dvd (Nat.div_pos (Nat.le_of_dvd (by omega) hgd) hgpos) hz).trans hdivle
      calc g * z ≤ g * ((Q + 1) / g) := Nat.mul_le_mul_left _ hz'
        _ = (Q + 1) / g * g := by ring
        _ ≤ Q + 1 := hQ1
    have hdvd := CFSG.Glauberman.Dickson.dickson_psl2_subgroup_list hF H
    rcases hdvd with ⟨m, hm, hcard, -⟩ | ⟨z, hz, hcard, -⟩ | ⟨z, hz2, hz, ⟨e⟩⟩ |
      ⟨-, ⟨e⟩⟩ | ⟨-, ⟨e⟩⟩ | ⟨-, ⟨e⟩⟩ | ⟨m, t, hm1, hmf, htm, htq, E, C, -, -, hE, -, hC, -, -, -, φ, -, ⟨e⟩⟩ |
      ⟨m, hmf, ⟨e⟩⟩ | ⟨m, hmf, ⟨e⟩⟩
    · rw [hcard]
      have : p ^ m ≤ Q := Nat.pow_le_pow_right hp.out.pos hm
      nlinarith
    · rw [hcard]
      have := hdiv z hz
      nlinarith
    · have hz0 : z ≠ 0 := by omega
      haveI : NeZero z := ⟨hz0⟩
      rw [Nat.card_congr e.toEquiv, DihedralGroup.nat_card]
      have := hdiv z hz
      nlinarith
    · have := card_le_fact_of_alt 4 e
      have h24 : (4 : ℕ).factorial = 24 := by decide
      nlinarith
    · have := card_le_fact_of_perm 4 e
      have h24 : (4 : ℕ).factorial = 24 := by decide
      nlinarith
    · have := card_le_fact_of_alt 5 e
      have h24 : (5 : ℕ).factorial = 120 := by decide
      nlinarith
    · have hHc : Nat.card H = p ^ m * t := by
        rw [Nat.card_congr e.toEquiv, Nat.card_congr SemidirectProduct.equivProd,
          Nat.card_prod, hE, hC]
      have hdpos : 0 < (Q - 1) / g := Nat.div_pos (Nat.le_of_dvd (by omega) hgd) hgpos
      have ht : t ≤ (Q - 1) / g := Nat.le_of_dvd hdpos htq
      have ht2 : g * t ≤ Q - 1 := by
        calc g * t ≤ g * ((Q - 1) / g) := Nat.mul_le_mul_left _ ht
          _ = Q - 1 := by rw [mul_comm]; exact hQ1'
      have hpm : p ^ m ≤ Q := Nat.pow_le_pow_right hp.out.pos hmf
      rw [hHc]
      calc g * (p ^ m * t) = p ^ m * (g * t) := by ring
        _ ≤ Q * (Q - 1) := Nat.mul_le_mul hpm ht2
    · have hm0 : m ≠ 0 := by
        rintro rfl
        simp at hmf
        exact hf0 hmf
      have hK : Nat.card (GaloisField p m) = p ^ m := GaloisField.card p m hm0
      have hcm : Nat.card H * Nat.gcd 2 (p ^ m - 1) = p ^ m * ((p ^ m) ^ 2 - 1) := by
        rw [Nat.card_congr e.toEquiv]
        have := card_psl2_mul_gcd (K := GaloisField p m)
        rwa [hK] at this
      by_cases hmeq : m = f
      · exfalso
        subst hmeq
        have h1 : Nat.card H * g = Nat.card (PSL2MatrixGroup F) * g := by
          rw [hPSL]; exact hcm
        have h2 : Nat.card H = Nat.card (PSL2MatrixGroup F) := Nat.eq_of_mul_eq_mul_right hgpos h1
        exact hH ((Subgroup.card_eq_iff_eq_top H).1 h2)
      · obtain ⟨k, hk⟩ := hmf
        have hk2 : 2 ≤ k := by
          rcases k with _ | _ | k
          · simp at hk; exact absurd hk hf0
          · simp at hk; exact absurd hk.symm hmeq
          · omega
        have h2m : 2 * m ≤ f := by rw [hk]; nlinarith
        have hq0 : 2 ≤ p ^ m := by
          calc 2 ≤ p := hp.out.two_le
            _ = p ^ 1 := (pow_one p).symm
            _ ≤ p ^ m := Nat.pow_le_pow_right hp.out.pos (by omega)
        have hsq : (p ^ m) ^ 2 ≤ Q := by
          rw [← pow_mul, mul_comm]; exact Nat.pow_le_pow_right hp.out.pos h2m
        have hg' : 1 ≤ Nat.gcd 2 (p ^ m - 1) := Nat.gcd_pos_of_pos_left _ (by norm_num)
        have hHle : Nat.card H ≤ p ^ m * ((p ^ m) ^ 2 - 1) := by
          rw [← hcm]; exact Nat.le_mul_of_pos_right _ hg'
        calc g * Nat.card H ≤ 2 * (p ^ m * ((p ^ m) ^ 2 - 1)) :=
              Nat.mul_le_mul hg2 hHle
          _ ≤ Q * (Q - 1) := arith_sub _ _ hq0 hsq
    · have hm0 : m ≠ 0 := by
        rintro rfl
        simp at hmf
        exact hf0 hmf
      have hK : Nat.card (GaloisField p m) = p ^ m := GaloisField.card p m hm0
      have hc : Nat.card H = p ^ m * ((p ^ m) ^ 2 - 1) := by
        rw [Nat.card_congr e.toEquiv]
        have := CFSG.GorensteinWalter.pgl2_card_formula (GaloisField p m)
        rwa [hK] at this
      have h2m : 2 * m ≤ f := Nat.le_of_dvd (Nat.pos_of_ne_zero hf0) hmf
      have hq0 : 2 ≤ p ^ m := by
        calc 2 ≤ p := hp.out.two_le
          _ = p ^ 1 := (pow_one p).symm
          _ ≤ p ^ m := Nat.pow_le_pow_right hp.out.pos (Nat.pos_of_ne_zero hm0)
      have hsq : (p ^ m) ^ 2 ≤ Q := by
        rw [← pow_mul, mul_comm]; exact Nat.pow_le_pow_right hp.out.pos h2m
      rw [hc]
      calc g * (p ^ m * ((p ^ m) ^ 2 - 1)) ≤ 2 * (p ^ m * ((p ^ m) ^ 2 - 1)) :=
            Nat.mul_le_mul_right _ hg2
        _ ≤ Q * (Q - 1) := arith_sub _ _ hq0 hsq
  exact arith_final Q (Nat.card H) g H.index (Nat.card (PSL2MatrixGroup F)) hQ hgpos hmain hPSL
    (Subgroup.card_mul_index H)

end Key

/-- **Node LIE-PSL2.** The socle cannot be `PSL(2,q)`. -/
theorem SocleSetup.not_lie_A1 {X : Type} [Fintype X] [DecidableEq X]
    {P : Subgroup (Perm X)} {N : Subgroup P} (h : SocleSetup P N) (q : TauCeti.PrimePower)
    (hv : (TauCeti.LieTypeIndex.A 1 q).Valid)
    (e : N ≃* (TauCeti.CFSGIndex.lie ⟨.A 1 q, hv⟩).Group) : False := by
  classical
  haveI : Fact q.p.Prime := ⟨q.prime_p⟩
  let e2 : N ≃* PSL2MatrixGroup (GaloisField q.p q.exponent) :=
    e.trans (CFSG.ClassicalModels.linearCatalogCandidateEquivPSL 1 q hv)
  have hF : Nat.card (GaloisField q.p q.exponent) = q.p ^ q.exponent :=
    GaloisField.card _ _ q.exponent_pos.ne'
  have h81 := h.card_ge
  obtain ⟨x⟩ : Nonempty X := Fintype.card_pos_iff.mp (by omega)
  haveI h4' : IsMultiplyPretransitive N X 4 := h.four
  haveI h2' : IsMultiplyPretransitive N X 2 :=
    isMultiplyPretransitive_of_le (n := 4) (by norm_num) (by rw [Nat.card_eq_fintype_card]; omega)
  haveI : IsPretransitive N X := isPretransitive_of_is_two_pretransitive
  have hdvd : (Fintype.card X).descFactorial 4 ∣ Nat.card N :=
    CFSG.FiveTransitive.descFactorial_dvd_card_of_isMultiplyPretransitive N X 4 (by omega) h4'
  have hNg : Nat.card N * Nat.gcd 2 (q.p ^ q.exponent - 1) =
      q.p ^ q.exponent * ((q.p ^ q.exponent) ^ 2 - 1) := by
    have := card_psl2_mul_gcd (K := GaloisField q.p q.exponent)
    rwa [hF, ← Nat.card_congr e2.toEquiv] at this
  generalize hQ : q.p ^ q.exponent = Q at hF hNg
  have hg : Nat.gcd 2 (Q - 1) ≤ 2 := Nat.le_of_dvd (by norm_num) (Nat.gcd_dvd_left _ _)
  have hgpos : 0 < Nat.gcd 2 (Q - 1) := Nat.gcd_pos_of_pos_left _ (by norm_num)
  have hNpos : 0 < Nat.card N := Nat.card_pos
  have hNle : Nat.card N ≤ Q * (Q ^ 2 - 1) := by
    rw [← hNg]; exact Nat.le_mul_of_pos_right _ hgpos
  obtain ⟨m, hm⟩ : ∃ m, Fintype.card X = m + 3 := ⟨Fintype.card X - 3, by omega⟩
  have hdesc : 81 * 80 * 79 * 78 ≤ (Fintype.card X).descFactorial 4 := by
    rw [hm, descFactorial_four_eq]
    have a : 81 ≤ m + 3 := by omega
    have b : 80 ≤ m + 2 := by omega
    have c : 79 ≤ m + 1 := by omega
    have d : 78 ≤ m := by omega
    exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul a b) c) d
  have hdN : (Fintype.card X).descFactorial 4 ≤ Nat.card N := Nat.le_of_dvd hNpos hdvd
  have hQ20 : 20 ≤ Q := by
    by_contra hlt
    have : Q ≤ 19 := by omega
    have h1 : Q * (Q ^ 2 - 1) ≤ 19 * (19 ^ 2 - 1) := by
      apply Nat.mul_le_mul this
      exact Nat.sub_le_sub_right (Nat.pow_le_pow_left this 2) 1
    omega
  -- the point stabiliser has index `n`
  have hidx : (stabilizer N x).index = Fintype.card X := by
    rw [index_stabilizer_of_transitive N x, Nat.card_eq_fintype_card]
  have hidx' : ((stabilizer N x).map e2.toMonoidHom).index = Fintype.card X := by
    rw [← hidx]; exact Subgroup.index_map_equiv (stabilizer N x) e2
  have hne : (stabilizer N x).map e2.toMonoidHom ≠ ⊤ := by
    intro htop
    rw [htop, Subgroup.index_top] at hidx'
    omega
  have hlt := psl2_index_gt (F := GaloisField q.p q.exponent) (p := q.p) (f := q.exponent)
    (by rw [hF, hQ]) (by rw [hQ]; exact hQ20) _ hne
  rw [hidx', hQ] at hlt
  -- order bound
  obtain ⟨a, rfl⟩ : ∃ a, Q = a + 2 := ⟨Q - 2, by omega⟩
  have e1 : (a + 2) ^ 2 - 1 = (a + 1) * (a + 3) := by
    apply Nat.sub_eq_of_eq_add; ring
  rw [e1] at hNle
  have ham : a ≤ m := by omega
  have hmono : (a + 3).descFactorial 4 ≤ (Fintype.card X).descFactorial 4 := by
    rw [hm, descFactorial_four_eq, descFactorial_four_eq]
    exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega)) (by omega)) ham
  rw [descFactorial_four_eq] at hmono
  have hcontra : (a + 3) * (a + 2) * (a + 1) * a ≤ (a + 2) * ((a + 1) * (a + 3)) :=
    hmono.trans (hdN.trans hNle)
  nlinarith

end CFSG.Applications.LeanEval.FiveTransitive
