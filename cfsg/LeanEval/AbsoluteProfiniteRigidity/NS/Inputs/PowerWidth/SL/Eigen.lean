module

public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.PowerWidth.Basic
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.PowerWidth.Num
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.Width.Sourour
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.FieldTheory.Finite.Basic
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.Width.PSL
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff

/-!
# `SL_n(K)` via Sourour with prescribed eigenvalues (node `pw-sl-eig`)

* `p = char K ∤ q`: `sourour` with `β = γ = 1`: `A = P L U P⁻¹`, `L, U` unipotent so `L^{p^a} = 1`
  (`(L - 1)^n = 0`, take `p^a ≥ n`), hence `q`-th powers (`isPowProd_one_of_pow_prime_pow`).
* `Kˣ` has an element `ω` of order `e` prime to `q`, `e > 2n`: `sourour` with `β = (ω^{c_i})`, `c_i`
  distinct with `Σ c_i = 0` (`0, ±1, ±2, …`), `γ = β⁻¹`. `L` is triangular with distinct diagonal
  entries `β_i`, `β_i^e = 1`; its characteristic polynomial `∏ (X - β_i)` divides `X^e - 1`, so
  `L^e = 1` (Cayley–Hamilton), so `L` has order prime to `q`. Same for `U`.
Scalars: `A = B (B⁻¹A)`. Total `4`.
-/

public section

namespace NikolovSegal.PowerWidth

open Matrix Polynomial NikolovSegal.Quasisimple.Width

section Aux

variable {K : Type*} [Field K]

theorem charpoly_lower {n : ℕ} (L : Matrix (Fin n) (Fin n) K) (hL : L.IsLowerTriangular) :
    L.charpoly = ∏ i, (X - C (L i i)) := by
  rw [← Matrix.charpoly_transpose]
  have : Lᵀ.BlockTriangular id := fun i j hij => hL hij
  rw [Matrix.charpoly_of_upperTriangular _ this]
  simp

theorem charpoly_upper {n : ℕ} (L : Matrix (Fin n) (Fin n) K) (hL : L.IsUpperTriangular) :
    L.charpoly = ∏ i, (X - C (L i i)) := by
  have : L.BlockTriangular id := fun i j hij => hL hij
  rw [Matrix.charpoly_of_upperTriangular _ this]

theorem pow_eq_one_of_charpoly {n : ℕ} (L : Matrix (Fin n) (Fin n) K) (d : Fin n → K)
    (hcp : L.charpoly = ∏ i, (X - C (d i))) (hd : Function.Injective d) (e : ℕ) (he : 0 < e)
    (hde : ∀ i, d i ^ e = 1) : L ^ e = 1 := by
  have hne : (X ^ e - 1 : K[X]) ≠ 0 := by
    intro h
    have := congrArg (Polynomial.eval 0) h
    simp [he.ne'] at this
  have hdvd : L.charpoly ∣ X ^ e - 1 := by
    rw [hcp]
    have : (∏ i, (X - C (d i)) : K[X]) = ((Finset.univ.val.map d).map fun a => X - C a).prod := by
      simp [Finset.prod_eq_multiset_prod, Multiset.map_map, Function.comp_def]
    rw [this, Multiset.prod_X_sub_C_dvd_iff_le_roots hne]
    have hnd : (Finset.univ.val.map d).Nodup :=
      Multiset.Nodup.map hd (Finset.univ.nodup)
    rw [Multiset.le_iff_subset hnd]
    intro a ha
    obtain ⟨i, -, rfl⟩ := Multiset.mem_map.1 ha
    rw [Polynomial.mem_roots hne]
    simp [hde i]
  obtain ⟨r, hr⟩ := hdvd
  have h0 := Matrix.aeval_self_charpoly L
  have := congrArg (Polynomial.aeval L) hr
  rw [map_mul, h0, zero_mul] at this
  have h2 : L ^ e - 1 = 0 := by simpa using this
  exact sub_eq_zero.1 h2

theorem sl_core {m : ℕ} (A : SpecialLinearGroup (Fin (m + 1)) K)
    (hns : m = 0 ∨ ∀ c : K, (A : Matrix (Fin (m + 1)) (Fin (m + 1)) K) ≠ c • 1)
    (β : Fin (m + 1) → K) (hβ : ∀ i, β i ≠ 0) (hprod : ∏ i, β i = 1) :
    ∃ (P : (Matrix (Fin (m + 1)) (Fin (m + 1)) K)ˣ) (Ls Us : SpecialLinearGroup (Fin (m + 1)) K),
      (Ls : Matrix (Fin (m + 1)) (Fin (m + 1)) K).IsLowerTriangular ∧ (∀ i, Ls i i = β i) ∧
      (Us : Matrix (Fin (m + 1)) (Fin (m + 1)) K).IsUpperTriangular ∧ (∀ i, Us i i = (β i)⁻¹) ∧
      A = slConj P (Ls * Us) := by
  obtain ⟨P, L, U, hL, hU, hLd, hUd, hPLU⟩ := sourour m (A : Matrix (Fin (m+1)) (Fin (m+1)) K)
    β (fun i => (β i)⁻¹) hβ (fun i => inv_ne_zero (hβ i)) hns
    (by simp [A.2, mul_inv_cancel₀ (hβ _)])
  let Ls : SpecialLinearGroup (Fin (m+1)) K := ⟨L, by
    rw [det_of_lowerTriangular _ hL]; simp [hLd, hprod]⟩
  let Us : SpecialLinearGroup (Fin (m+1)) K := ⟨U, by
    rw [det_of_upperTriangular hU]; simp [hUd, Finset.prod_inv_distrib, hprod]⟩
  refine ⟨P, Ls, Us, hL, hLd, hU, hUd, ?_⟩
  apply Subtype.ext
  rw [slConj_coe]
  exact hPLU

theorem reduce_nonscalar (q n : ℕ) (K : Type*) [Field K]
    (h : ∀ A : SpecialLinearGroup (Fin n) K,
      (n = 1 ∨ ∀ c : K, (A : Matrix (Fin n) (Fin n) K) ≠ c • 1) → IsPowProd q 2 A) :
    PowWidthLE (SpecialLinearGroup (Fin n) K) q 4 := by
  intro A
  rcases Nat.lt_or_ge n 2 with hn | hn
  · interval_cases n
    · have : A = 1 := Subsingleton.elim _ _
      subst this
      exact (IsPowProd.one q).mono (by norm_num)
    · exact (h A (Or.inl rfl)).mono (by norm_num)
  by_cases hA : ∀ c : K, (A : Matrix (Fin n) (Fin n) K) ≠ c • 1
  · exact (h A (Or.inr hA)).mono (by norm_num)
  · push Not at hA
    obtain ⟨c, hc⟩ := hA
    let i : Fin n := ⟨0, by omega⟩
    let j : Fin n := ⟨1, by omega⟩
    have hij : i ≠ j := by simp [i, j, Fin.ext_iff]
    let X := trSL i j hij (1 : K)
    have hX : ∀ d : K, (X : Matrix (Fin n) (Fin n) K) ≠ d • 1 := by
      intro d hd
      have := congrFun (congrFun hd i) j
      simp [X, trSL_coe, hij, Matrix.one_apply_ne hij] at this
    have hY : ∀ d : K, ((X⁻¹ * A : SpecialLinearGroup (Fin n) K) : Matrix (Fin n) (Fin n) K) ≠ d • 1 := by
      intro d hd
      have hXA : (X : Matrix (Fin n) (Fin n) K) *
          ((X⁻¹ * A : SpecialLinearGroup (Fin n) K) : Matrix (Fin n) (Fin n) K) =
          (A : Matrix (Fin n) (Fin n) K) :=
        congrArg (fun g : SpecialLinearGroup (Fin n) K => (g : Matrix (Fin n) (Fin n) K))
          (mul_inv_cancel_left X A)
      rw [hd, hc] at hXA
      rw [Matrix.mul_smul, Matrix.mul_one] at hXA
      have hd0 : d ≠ 0 := by
        rintro rfl
        have hc0 : c = 0 := by
          have := congrFun (congrFun hXA i) i
          simpa using this.symm
        have hdet := A.2
        rw [hc, hc0, zero_smul] at hdet
        haveI : Nonempty (Fin n) := ⟨i⟩
        exact zero_ne_one ((Matrix.det_zero (n := Fin n) (R := K)).symm.trans hdet)
      apply hX (c * d⁻¹)
      calc (X : Matrix (Fin n) (Fin n) K) = d⁻¹ • (d • (X : Matrix (Fin n) (Fin n) K)) := by
            rw [smul_smul, inv_mul_cancel₀ hd0, one_smul]
        _ = d⁻¹ • (c • (1 : Matrix (Fin n) (Fin n) K)) := by rw [hXA]
        _ = (c * d⁻¹) • (1 : Matrix (Fin n) (Fin n) K) := by rw [smul_smul, mul_comm]
    have h1 := h X (Or.inr hX)
    have h2 := h _ (Or.inr hY)
    have : A = X * (X⁻¹ * A) := by simp
    rw [this]
    simpa using h1.mul h2

theorem unip_pow_eq_one {n : ℕ} [Fintype K] (g : SpecialLinearGroup (Fin n) K)
    (hn : IsNilpotent ((g : Matrix (Fin n) (Fin n) K) - 1)) :
    ∃ a : ℕ, g ^ (ringChar K ^ a) = 1 := by
  cases n with
  | zero => exact ⟨0, Subsingleton.elim _ _⟩
  | succ n =>
  obtain ⟨k, hk⟩ := hn
  obtain ⟨-, hp, -⟩ := FiniteField.card K (ringChar K)
  haveI := Fact.mk hp
  refine ⟨k, ?_⟩
  suffices key : ((g ^ ringChar K ^ k : SpecialLinearGroup (Fin (n + 1)) K) :
      Matrix (Fin (n + 1)) (Fin (n + 1)) K) = 1 from Subtype.ext key
  rw [Matrix.SpecialLinearGroup.coe_pow]
  have hcomm : Commute (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) K) ((g : Matrix (Fin (n + 1)) (Fin (n + 1)) K) - 1) :=
    Commute.one_left _
  have := add_pow_char_pow_of_commute (R := Matrix (Fin (n + 1)) (Fin (n + 1)) K) (p := ringChar K) (n := k) hcomm
  rw [add_sub_cancel] at this
  rw [this, one_pow]
  have hle : k ≤ ringChar K ^ k := (Nat.lt_pow_self hp.one_lt).le
  rw [pow_eq_zero_of_le hle hk, add_zero]

end Aux

theorem exists_sym_finset (n : ℕ) : ∃ T : Finset ℤ, T.card = n ∧ (∀ x, x ∈ T ↔ -x ∈ T) ∧
    ∀ x ∈ T, |x| ≤ n := by
  obtain ⟨k, hk | hk⟩ := Nat.even_or_odd' n
  · refine ⟨(Finset.Icc (-(k : ℤ)) k).erase 0, ?_, ?_, ?_⟩ <;> subst hk
    · rcases Nat.eq_zero_or_pos k with rfl | hk0
      · simp
      · rw [Finset.card_erase_of_mem (by simp)]; simp; omega
    · intro x; simp only [Finset.mem_erase, Finset.mem_Icc]; omega
    · intro x hx; simp only [Finset.mem_erase, Finset.mem_Icc] at hx; rw [abs_le]; push_cast; omega
  · refine ⟨Finset.Icc (-(k : ℤ)) k, ?_, ?_, ?_⟩ <;> subst hk
    · simp; omega
    · intro x; simp only [Finset.mem_Icc]; omega
    · intro x hx; simp only [Finset.mem_Icc] at hx; rw [abs_le]; push_cast; omega

theorem exists_sym_exps (n : ℕ) : ∃ c : Fin n → ℤ, Function.Injective c ∧ (∀ i, |c i| ≤ n) ∧
    ∑ i, c i = 0 := by
  obtain ⟨T, hTc, hTs, hTb⟩ := exists_sym_finset n
  refine ⟨fun i => T.orderEmbOfFin hTc i, (T.orderEmbOfFin hTc).injective,
    fun i => hTb _ (T.orderEmbOfFin_mem hTc i), ?_⟩
  have himg : (Finset.univ.image fun i => T.orderEmbOfFin hTc i) = T := by
    ext x
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨i, rfl⟩; exact T.orderEmbOfFin_mem hTc i
    · intro hx
      have : x ∈ Set.range (T.orderEmbOfFin hTc) := by rw [Finset.range_orderEmbOfFin]; exact hx
      exact this
  rw [← Finset.sum_image (f := fun x : ℤ => x) (g := fun i => T.orderEmbOfFin hTc i)
    (fun a _ b _ h => (T.orderEmbOfFin hTc).injective h), himg]
  have : ∑ x ∈ T, x = ∑ x ∈ T, -x :=
    Finset.sum_equiv (Equiv.neg ℤ) (fun x => by simpa using hTs x) (fun x _ => by simp)
  rw [Finset.sum_neg_distrib] at this
  omega

theorem sl_powWidth_of_not_dvd (q n : ℕ) (K : Type*) [Field K] [Fintype K]
    (hp : ¬ ringChar K ∣ q) : PowWidthLE (Matrix.SpecialLinearGroup (Fin n) K) q 4 := by
  refine reduce_nonscalar q n K fun A hA => ?_
  cases n with
  | zero =>
    have : A = 1 := Subsingleton.elim _ _
    subst this
    exact (IsPowProd.one q).mono (by norm_num)
  | succ m =>
  have hns : m = 0 ∨ ∀ c : K, (A : Matrix (Fin (m + 1)) (Fin (m + 1)) K) ≠ c • 1 :=
    hA.imp_left (fun h => by omega)
  obtain ⟨P, Ls, Us, hL, hLd, hU, hUd, hA'⟩ :=
    sl_core A hns (fun _ => 1) (fun _ => one_ne_zero) (by simp)
  obtain ⟨-, hprime, -⟩ := FiniteField.card K (ringChar K)
  have hLn : IsNilpotent ((Ls : Matrix (Fin (m+1)) (Fin (m+1)) K) - 1) := by
    refine isNilpotent_of_lowerTriangular_diag_zero ?_ (fun i => by simp [hLd i])
    intro i j hij
    have : i ≠ j := fun h => by subst h; exact lt_irrefl _ hij
    simp [hL hij, one_apply_ne this]
  have hUn : IsNilpotent ((Us : Matrix (Fin (m+1)) (Fin (m+1)) K) - 1) := by
    refine isNilpotent_of_upperTriangular_diag_zero ?_ (fun i => by simp [hUd i])
    intro i j hij
    have : i ≠ j := fun h => by subst h; exact lt_irrefl _ hij
    simp [hU hij, one_apply_ne this]
  obtain ⟨a, ha⟩ := unip_pow_eq_one Ls hLn
  obtain ⟨b, hb⟩ := unip_pow_eq_one Us hUn
  have h1 := isPowProd_one_of_pow_prime_pow (q := q) hprime hp ha
  have h2 := isPowProd_one_of_pow_prime_pow (q := q) hprime hp hb
  rw [hA']
  exact (h1.mul h2).map (slConj P)

theorem prod_zpow_sum {G ι : Type*} [CommGroup G] (a : G) (s : Finset ι) (f : ι → ℤ) :
    ∏ i ∈ s, a ^ f i = a ^ ∑ i ∈ s, f i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx ih => rw [Finset.prod_insert hx, Finset.sum_insert hx, _root_.zpow_add, ih]

theorem exists_unit_orderOf (K : Type*) [Field K] [Fintype K] (e : ℕ) (he : e ∣ Fintype.card K - 1)
    (he0 : 0 < e) : ∃ ω : Kˣ, orderOf ω = e := by
  classical
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Kˣ)
  have hcard : Nat.card Kˣ = Fintype.card K - 1 := by
    rw [Nat.card_eq_fintype_card]; exact Fintype.card_units K
  have hog : orderOf g = Fintype.card K - 1 := by
    rw [← hcard]; exact orderOf_eq_card_of_forall_mem_zpowers hg
  obtain ⟨t, ht⟩ := he
  have hpos : 0 < Fintype.card K - 1 := by
    have := Fintype.one_lt_card (α := K); omega
  have ht0 : 0 < t := by
    rcases Nat.eq_zero_or_pos t with rfl | h
    · simp at ht; omega
    · exact h
  refine ⟨g ^ t, ?_⟩
  rw [orderOf_pow_of_dvd ht0.ne' (by rw [hog, ht]; exact Dvd.intro_left _ rfl), hog, ht]
  rw [Nat.mul_div_cancel _ ht0]

theorem sl_powWidth_of_coprime_dvd (q n : ℕ) (K : Type*) [Field K] [Fintype K] (e : ℕ)
    (he : e ∣ Fintype.card K - 1) (hcop : Nat.Coprime e q) (hen : 2 * n < e) :
    PowWidthLE (Matrix.SpecialLinearGroup (Fin n) K) q 4 := by
  refine reduce_nonscalar q n K fun A hA => ?_
  cases n with
  | zero =>
    have : A = 1 := Subsingleton.elim _ _
    subst this
    exact (IsPowProd.one q).mono (by norm_num)
  | succ m =>
  have hns : m = 0 ∨ ∀ c : K, (A : Matrix (Fin (m + 1)) (Fin (m + 1)) K) ≠ c • 1 :=
    hA.imp_left (fun h => by omega)
  have he0 : 0 < e := by omega
  obtain ⟨ω, hω⟩ := exists_unit_orderOf K e he he0
  obtain ⟨c, hcinj, hcb, hcsum⟩ := exists_sym_exps (m + 1)
  set β : Fin (m + 1) → K := fun i => ((ω ^ c i : Kˣ) : K) with hβdef
  have hβ0 : ∀ i, β i ≠ 0 := fun i => Units.ne_zero _
  have hβinj : Function.Injective β := by
    intro i j hij
    have h1 : ω ^ c i = ω ^ c j := Units.val_injective hij
    rw [zpow_eq_zpow_iff_modEq, hω] at h1
    have h2 : (e : ℤ) ∣ c i - c j := (Int.modEq_iff_dvd.1 h1.symm)
    have h3 := hcb i
    have h4 := hcb j
    rw [abs_le] at h3 h4
    have : c i - c j = 0 := by
      apply Int.eq_zero_of_abs_lt_dvd h2
      rw [abs_lt]; constructor <;> omega
    exact hcinj (by omega)
  have hprod : ∏ i, β i = 1 := by
    have : (∏ i, ω ^ c i : Kˣ) = 1 := by
      rw [prod_zpow_sum, hcsum, zpow_zero]
    simpa [hβdef] using congrArg (fun u : Kˣ => (u : K)) this
  have hβe : ∀ i, β i ^ e = 1 := by
    intro i
    have : (ω ^ c i : Kˣ) ^ e = 1 := by
      rw [← zpow_natCast, ← _root_.zpow_mul, mul_comm, _root_.zpow_mul, zpow_natCast, ← hω, pow_orderOf_eq_one, _root_.one_zpow]
    simpa [hβdef] using congrArg (fun u : Kˣ => (u : K)) this
  obtain ⟨P, Ls, Us, hL, hLd, hU, hUd, hA'⟩ := sl_core A hns β hβ0 hprod
  have hLe : Ls ^ e = 1 := by
    suffices key : ((Ls ^ e : SpecialLinearGroup (Fin (m + 1)) K) : Matrix (Fin (m + 1)) (Fin (m + 1)) K) = 1 from Subtype.ext key
    rw [Matrix.SpecialLinearGroup.coe_pow]
    refine pow_eq_one_of_charpoly _ β ?_ hβinj e he0 hβe
    rw [charpoly_lower _ hL]; simp only [hLd]
  have hUe : Us ^ e = 1 := by
    suffices key : ((Us ^ e : SpecialLinearGroup (Fin (m + 1)) K) : Matrix (Fin (m + 1)) (Fin (m + 1)) K) = 1 from Subtype.ext key
    rw [Matrix.SpecialLinearGroup.coe_pow]
    refine pow_eq_one_of_charpoly _ (fun i => (β i)⁻¹) ?_ (inv_injective.comp hβinj) e he0
      (fun i => by rw [inv_pow, hβe, inv_one])
    rw [charpoly_upper _ hU]; simp only [hUd]
  have h1 : IsPowProd q 1 Ls :=
    isPowProd_one_of_coprime (Nat.Coprime.coprime_dvd_left (orderOf_dvd_of_pow_eq_one hLe) hcop)
  have h2 : IsPowProd q 1 Us :=
    isPowProd_one_of_coprime (Nat.Coprime.coprime_dvd_left (orderOf_dvd_of_pow_eq_one hUe) hcop)
  rw [hA']
  exact (h1.mul h2).map (slConj P)

end NikolovSegal.PowerWidth
