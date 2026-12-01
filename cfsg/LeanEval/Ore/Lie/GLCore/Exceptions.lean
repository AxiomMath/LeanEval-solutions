module

public import LeanEval.Ore.Lie.GLCore.Defs
public import LeanEval.Ore.Lie.GLCore.ExcStd
public import LeanEval.Ore.Lie.GLCore.ExcPow
public import LeanEval.Ore.Lie.GLCore.Bridge

/-!
# Classes the φ-peel cannot reach: explicit factorisations

* transvections `A = 1 + u vᵀ` (`vᵀ u = 0`): `s = C_g ⊕ C_h` (`g`, `h` coprime), `u` a cyclic vector of the
  `h`-part, `v ∈ ann(h-part)`; then `s' = (1 - u vᵀ) s = [[C_g, 0], [-u vᵀ C_g, C_h]]` is cyclic with the same
  characteristic polynomial (rank-one perturbation with `vᵀ sʲ u = 0`), and `A = s s'⁻¹`.
* `−`transvections: the same with `s' = −(1 - u vᵀ) s`, provided `f(−X) = (−1)ⁿ f(X)`.
* `−I_{n−1} ⊕ 1` (q = 3, n odd): numerically `CycFact f` holds for `f = φ^{b+1}(X+1)`, `φ^b χ`, `φ^b χ₋`
  (`numerics/glcore`), construction open.
-/

public section

namespace CFSG.LeanEval.Ore.GLCore

open Matrix Polynomial

variable {K : Type*} [Field K]

theorem rank_neg_aux {n : ℕ} (M : Matrix (Fin n) (Fin n) K) : (-M).rank = M.rank := by
  unfold Matrix.rank
  rw [show (-M).mulVecLin = -M.mulVecLin from by ext v i; simp [Matrix.neg_mulVec], LinearMap.range_neg]

theorem IsCyc.neg {ι : Type*} [Fintype ι] [DecidableEq ι] {B : Matrix ι ι K} {f : K[X]}
    (h : IsCyc B f) (hneg : f.comp (-X) = (-1) ^ Fintype.card ι * f) : IsCyc (-B) f := by
  have hcomp : ∀ p : K[X], aeval (-B) p = aeval B (p.comp (-X)) := by
    intro p
    rw [aeval_comp]; simp
  have hint : IsIntegral K (-B) := Algebra.IsIntegral.isIntegral _
  have hu : IsUnit ((-1 : K[X]) ^ Fintype.card ι) := isUnit_one.neg.pow _
  have d1 : minpoly K (-B) ∣ f := by
    apply minpoly.dvd
    rw [hcomp, hneg, map_mul, h.aeval_eq_zero, mul_zero]
  have d2 : f ∣ minpoly K (-B) := by
    have h0 : aeval B ((minpoly K (-B)).comp (-X)) = 0 := by rw [← hcomp]; exact minpoly.aeval K _
    have h1 := h.dvd h0
    obtain ⟨t, ht⟩ := h1
    have h2 : (minpoly K (-B)).comp (-X) = f * t := ht
    have h3 : minpoly K (-B) = (f.comp (-X)) * (t.comp (-X)) := by
      have := congrArg (fun p => p.comp (-X)) h2
      simp only [comp_assoc, mul_comp] at this
      simpa using this
    rw [hneg] at h3
    exact ⟨(-1) ^ Fintype.card ι * t.comp (-X), by rw [h3]; ring⟩
  have hm : minpoly K (-B) = f :=
    eq_of_monic_of_associated (minpoly.monic hint) h.monic (associated_of_dvd_dvd d1 d2)
  refine ⟨?_, hm⟩
  have hd := Matrix.minpoly_dvd_charpoly (-B)
  rw [hm] at hd
  exact eq_of_monic_of_dvd_of_natDegree_le h.monic (Matrix.charpoly_monic _) hd
    (by rw [Matrix.charpoly_natDegree_eq_dim, h.natDegree_eq])

theorem CycFact.of_neg {ι : Type*} [Fintype ι] [DecidableEq ι] {f : K[X]} {A : Matrix ι ι K}
    (hneg : f.comp (-X) = (-1) ^ Fintype.card ι * f) (h : CycFact f (-A)) : CycFact f A := by
  obtain ⟨B, E, hE, hA, hB, hE'⟩ := h
  refine ⟨-B, E, hE, ?_, IsCyc.neg hB hneg, hE'⟩
  rw [neg_mul, ← hA, neg_neg]

theorem cycFact_transvection {n : ℕ} {g h : K[X]} (hg : g.Monic) (hh : h.Monic)
    (hg1 : 1 ≤ g.natDegree) (hh1 : 1 ≤ h.natDegree) (hcop : IsCoprime g h)
    (hdeg : g.natDegree + h.natDegree = n) (hg0 : g.coeff 0 ≠ 0) (hh0 : h.coeff 0 ≠ 0)
    (A : Matrix (Fin n) (Fin n) K) (hA : (A - 1).rank = 1) (hA2 : (A - 1) * (A - 1) = 0) :
    CycFact (g * h) A := by
  classical
  have hh1' : 0 < h.natDegree := hh1
  have hg1' : 0 < g.natDegree := hg1
  let e : (Fin h.natDegree ⊕ Fin g.natDegree) ≃ Fin n :=
    finSumFinEquiv.trans (finCongr (by omega))
  let i0 : Fin h.natDegree := ⟨0, hh1'⟩
  let j0 : Fin g.natDegree := ⟨0, hg1'⟩
  let a' : Fin h.natDegree ⊕ Fin g.natDegree → K := Pi.single (Sum.inl i0) 1
  let φ' : Fin h.natDegree ⊕ Fin g.natDegree → K := Pi.single (Sum.inr j0) 1
  have hA0 : fromBlocks (1 : Matrix (Fin h.natDegree) (Fin h.natDegree) K)
      (vecMulVec (Pi.single i0 1) (Pi.single j0 1)) 0 1 = 1 + vecMulVec a' φ' := by
    ext i j
    rcases i with i | i <;> rcases j with j | j <;>
      simp [a', φ', vecMulVec_apply, Matrix.one_apply, fromBlocks, Pi.single_apply]
  have hstd := cycFact_std hg hh hcop hg0 hh0 (vecMulVec (Pi.single i0 1) (Pi.single j0 1))
  rw [hA0] at hstd
  have hre := CycFact.reindex e hstd
  set a0 : Fin n → K := a' ∘ e.symm with ha0def
  set φ0 : Fin n → K := φ' ∘ e.symm with hφ0def
  have hre_eq : Matrix.reindex e e (1 + vecMulVec a' φ') = 1 + vecMulVec a0 φ0 := by
    ext i j
    simp [Matrix.reindex_apply, Matrix.one_apply, vecMulVec_apply, ha0def, hφ0def]
  rw [hre_eq] at hre
  have ha0 : a0 ≠ 0 := by
    intro h0
    have := congrFun h0 (e (Sum.inl i0))
    simp [ha0def, a'] at this
  have hφ0 : φ0 ≠ 0 := by
    intro h0
    have := congrFun h0 (e (Sum.inr j0))
    simp [hφ0def, φ'] at this
  have hdot : φ0 ⬝ᵥ a0 = 0 := by
    show ∑ i, φ' (e.symm i) * a' (e.symm i) = 0
    rw [Equiv.sum_comp e.symm (fun i' => φ' i' * a' i'), Fintype.sum_sum_type]
    simp [a', φ']
  obtain ⟨P, Pi, h1, h2, hP⟩ := transvection_conj_vec hA hA2 a0 φ0 ha0 hφ0 hdot
  have hc := CycFact.conj Pi P h2 h1 hre
  have eA : Pi * (1 + vecMulVec a0 φ0) * P = A := by
    rw [hP]
    calc Pi * (P * A * Pi) * P = (Pi * P) * A * (Pi * P) := by simp only [Matrix.mul_assoc]
      _ = A := by rw [h2]; simp
  rw [eA] at hc
  rwa [mul_comm] at hc

theorem cycFact_neg_transvection {n : ℕ} {g h : K[X]} (hg : g.Monic) (hh : h.Monic)
    (hg1 : 1 ≤ g.natDegree) (hh1 : 1 ≤ h.natDegree) (hcop : IsCoprime g h)
    (hdeg : g.natDegree + h.natDegree = n) (hg0 : g.coeff 0 ≠ 0) (hh0 : h.coeff 0 ≠ 0)
    (hneg : (g * h).comp (-X) = (-1) ^ n * (g * h))
    (A : Matrix (Fin n) (Fin n) K) (hA : (A + 1).rank = 1) (hA2 : (A + 1) * (A + 1) = 0) :
    CycFact (g * h) A := by
  have h1 : (-A - 1).rank = 1 := by
    have : -A - 1 = -(A + 1) := by abel
    rw [this, rank_neg_aux]; exact hA
  have h2 : (-A - 1) * (-A - 1) = 0 := by
    have : -A - 1 = -(A + 1) := by abel
    rw [this, Matrix.neg_mul, Matrix.mul_neg, neg_neg]; exact hA2
  refine CycFact.of_neg (by simpa using hneg) ?_
  exact cycFact_transvection hg hh hg1 hh1 hcop hdeg hg0 hh0 (-A) h1 h2


/-- Transvections for a characteristic polynomial `φ^a`, `a ≥ 2` (`φ` irreducible). -/
theorem cycFact_transvection_pow {n : ℕ} {φ : K[X]} (hφm : φ.Monic) (hφ : Irreducible φ)
    {a : ℕ} (ha : 2 ≤ a) (hcond : (∃ c : K, c ≠ 0 ∧ c ≠ 1) ∨ 2 ≤ (a - 1) * φ.natDegree)
    (hdeg : (φ ^ a).natDegree = n) (h0 : (φ ^ a).coeff 0 ≠ 0)
    (A : Matrix (Fin n) (Fin n) K) (hA : (A - 1).rank = 1) (hA2 : (A - 1) * (A - 1) = 0) :
    CycFact (φ ^ a) A := by
  obtain ⟨M, hM⟩ := exists_isCyc (K := K) (ι := Fin n) (hφm.pow a) (by simp [hdeg])
  obtain ⟨u, w, hu, hw, hwu, hcyc⟩ := exists_pert hφm hφ ha hM hcond
  have hinv1 : (1 - vecMulVec u w) * (1 + vecMulVec u w) = 1 := by
    rw [Matrix.sub_mul, Matrix.mul_add, Matrix.mul_add]
    simp [Matrix.vecMulVec_mul_vecMulVec, hwu]
  have hinv2 : (1 + vecMulVec u w) * (1 - vecMulVec u w) = 1 := by
    rw [Matrix.add_mul, Matrix.mul_sub, Matrix.mul_sub]
    simp [Matrix.vecMulVec_mul_vecMulVec, hwu]
  have hdet1 : IsUnit (1 - vecMulVec u w).det :=
    isUnit_iff_exists_inv.2 ⟨(1 + vecMulVec u w).det, by rw [← Matrix.det_mul, hinv1, Matrix.det_one]⟩
  have hdetM : IsUnit M.det := isUnit_det_of_isCyc hM h0
  set s' := (1 - vecMulVec u w) * M with hs'
  have hdet : IsUnit s'.det := by rw [hs', Matrix.det_mul]; exact hdet1.mul hdetM
  have hstd : CycFact (φ ^ a) (1 + vecMulVec u w) := by
    refine ⟨M, s'⁻¹, Matrix.isUnit_nonsing_inv_det _ hdet, ?_, hM, ?_⟩
    · have : (1 + vecMulVec u w) * s' = M := by
        rw [hs', ← Matrix.mul_assoc, hinv2, Matrix.one_mul]
      calc 1 + vecMulVec u w = (1 + vecMulVec u w) * (s' * s'⁻¹) := by
            rw [Matrix.mul_nonsing_inv _ hdet, Matrix.mul_one]
        _ = M * s'⁻¹ := by rw [← Matrix.mul_assoc, this]
    · rw [Matrix.nonsing_inv_nonsing_inv _ hdet]; exact hcyc
  obtain ⟨P, Pi, h1, h2, hP⟩ := transvection_conj_vec hA hA2 u w hu hw hwu
  have hc := CycFact.conj Pi P h2 h1 hstd
  have eA : Pi * (1 + vecMulVec u w) * P = A := by
    rw [hP]
    calc Pi * (P * A * Pi) * P = (Pi * P) * A * (Pi * P) := by simp only [Matrix.mul_assoc]
      _ = A := by rw [h2]; simp
  rwa [eA] at hc


/-- Every transvection is a `CycFact f` for every non-irreducible `f` (monic, `f(0) ≠ 0`), except the
single small case `K = 𝔽₂`, `n = 2`.  (Numerics: for `q = 2, 3` and `n ≤ 6` the failing `f` are
exactly the irreducible ones.) -/
theorem cycFact_transvection_gen {n : ℕ} {f : K[X]} (hf : f.Monic) (hdeg : f.natDegree = n)
    (h0 : f.coeff 0 ≠ 0) (hirr : ¬ Irreducible f) (hn : (∃ c : K, c ≠ 0 ∧ c ≠ 1) ∨ 3 ≤ n)
    (A : Matrix (Fin n) (Fin n) K) (hA : (A - 1).rank = 1) (hA2 : (A - 1) * (A - 1) = 0) :
    CycFact f A := by
  classical
  have hn1 : 1 ≤ n := by
    have : (A - 1).rank ≤ n := by
      have := Matrix.rank_le_card_height (A - 1)
      rw [Fintype.card_fin] at this
      exact this
    omega
  have hn2 : 2 ≤ n := by
    by_contra h
    have : n = 1 := by omega
    subst this
    exact hirr (irreducible_of_degree_eq_one (by rw [degree_eq_natDegree hf.ne_zero, hdeg]; rfl))
  have hfu : ¬ IsUnit f := by
    intro hu
    have := natDegree_eq_zero_of_isUnit hu
    omega
  obtain ⟨φ0, hφ0, hφ0f⟩ := WfDvdMonoid.exists_irreducible_factor hfu hf.ne_zero
  have hφ0ne : φ0 ≠ 0 := hφ0.ne_zero
  have hlc : φ0.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.2 hφ0ne
  set ψ := φ0 * C φ0.leadingCoeff⁻¹ with hψ
  have hψm : ψ.Monic := monic_mul_leadingCoeff_inv hφ0ne
  have hψirr : Irreducible ψ :=
    (irreducible_mul_isUnit (isUnit_C.2 (isUnit_iff_ne_zero.2 (inv_ne_zero hlc)))).2 hφ0
  have hc : C φ0.leadingCoeff⁻¹ * C φ0.leadingCoeff = 1 := by
    rw [← C_mul, inv_mul_cancel₀ hlc, C_1]
  have hψf : ψ ∣ f := by
    obtain ⟨g, hg⟩ := hφ0f
    exact ⟨C φ0.leadingCoeff * g, by rw [hg, hψ]; linear_combination (-(φ0 * g)) * hc⟩
  obtain ⟨a, r, hnd, hfr⟩ := WfDvdMonoid.max_power_factor' hf.ne_zero hψirr.not_isUnit
  have hrm : r.Monic := Monic.of_mul_monic_left (hψm.pow a) (hfr ▸ hf)
  have ha1 : 1 ≤ a := by
    by_contra h
    have : a = 0 := by omega
    subst this
    apply hnd
    simpa [hfr] using hψf
  have hdψ : 1 ≤ ψ.natDegree := hψirr.natDegree_pos
  have hdeg' : (ψ ^ a).natDegree + r.natDegree = n := by
    rw [← natDegree_mul (hψm.pow a).ne_zero hrm.ne_zero, ← hfr, hdeg]
  have hcoef : (ψ ^ a).coeff 0 * r.coeff 0 ≠ 0 := by
    rw [← mul_coeff_zero, ← hfr]; exact h0
  by_cases hr : r.natDegree = 0
  · -- `f = ψ^a`
    have hr1 : r = 1 := by
      have h1 := eq_C_of_natDegree_eq_zero hr
      have h2 : r.coeff 0 = 1 := by simpa [hr] using hrm.coeff_natDegree
      rw [h1, h2, C_1]
    rw [hr1, mul_one] at hfr
    subst hfr
    have ha2 : 2 ≤ a := by
      by_contra h
      have : a = 1 := by omega
      subst this
      exact hirr (by simpa using hψirr)
    have hdψa : (ψ ^ a).natDegree = a * ψ.natDegree := natDegree_pow _ _
    refine cycFact_transvection_pow hψm hψirr ha2 ?_ hdeg h0 A hA hA2
    rcases hn with hn | hn
    · exact Or.inl hn
    · right
      by_contra hlt
      push Not at hlt
      have h1 : (a - 1) * ψ.natDegree ≤ 1 := by omega
      have h2 : 1 ≤ a - 1 := by omega
      have h3 : (a - 1) * ψ.natDegree = 1 := by nlinarith
      have h5 : ψ.natDegree = 1 := by
        by_contra hne
        have : 2 ≤ ψ.natDegree := by omega
        nlinarith
      have h4 : a - 1 = 1 := by rw [h5] at h3; simpa using h3
      have : a = 2 := by omega
      rw [hdψa, this, h5] at hdeg
      omega
  · have hcop : IsCoprime (ψ ^ a) r := (hψirr.coprime_iff_not_dvd.2 hnd).pow_left
    have := cycFact_transvection (g := ψ ^ a) (h := r) (hψm.pow a) hrm
      (by rw [natDegree_pow]; nlinarith) (by omega) hcop hdeg'
      (left_ne_zero_of_mul hcoef) (right_ne_zero_of_mul hcoef) A hA hA2
    rwa [← hfr] at this

end CFSG.LeanEval.Ore.GLCore
