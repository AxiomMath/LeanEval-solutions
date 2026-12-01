module

public import LeanEval.DirichletWeyl.WeylBoundDraft.CharSum.Euler.Assembly
public import LeanEval.DirichletWeyl.WeylBoundDraft.CharSum.FibreForm
public import LeanEval.DirichletWeyl.WeylBoundDraft.CharSum.LiftedSum
public import LeanEval.DirichletWeyl.WeylBoundDraft.CharSum.Euler.CurveCoverRelation
public import LeanEval.DirichletWeyl.WeylBoundDraft.CharSum.FibreSheaf.CurveSum
public import LeanEval.DirichletWeyl.WeylBoundDraft.CharSum.CurveSheaf.Trace
public import LeanEval.DirichletWeyl.WeylBoundDraft.CharSum.EulerFromCounts

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 400000

/-!
# Euler characteristic of the fibre Kummer sheaves on `C° = 𝔸¹ ∖ {0, 1, 1/x}`

Curve transposition of `Euler/Assembly.lean` (the surface `X'`; notes/CS-E3.md §2).  For
`x ∈ 𝔽_{p^N} ∖ {0,1}`, `φ n : 𝔽_{p^N} → 𝔽_{p^{Nn}}` and a triple `cs : Fin 3 → MulChar (ZMod p) ℂ`
put `curveSum cs x φ n = Σ_{w ∈ 𝔽_{p^{Nn}}} ∏_i (cs i)_{Nn}(f_i(w))`, `f = (w, w-1, φ_n(x) w-1)`.
Then `fibreSumSeq χ x φ = curveSum ![χ, χ⁻¹, χ⁻¹] x φ`.

Given (a) existence of exp-poly representations for every triple, (b) Galois invariance, (c) the
cover
relation, Step D (`euler_eq_two_of_galois_cover`, here with value `-2`) plus the base case
`curveSum 1 = q^n - 3` gives `FibreEuler`.  (a), (b), (c) are sorried with their own tasks.
-/

@[expose] public noncomputable section

namespace DirichletWeylBound.CharSum

open DirichletWeylBound.CharSum.Assembly

variable {p : ℕ} [Fact p.Prime]

open scoped Classical in
/-- The fibre sum over `𝔽_{p^{N n}}` of the point `x ∈ 𝔽_{p^N}` (embedded by `φ n`), with the
character `χ_{N n} = Assembly.liftChar χ (N n)`: the point count sequence `S_n` of the fibre
over `𝔽_{q^n}`. -/
def fibreSumSeq (χ : MulChar (ZMod p) ℂ) {N : ℕ} (x : GaloisField p N)
    (φ : ∀ n : ℕ, 1 ≤ n → GaloisField p N →+* GaloisField p (N * n)) (n : ℕ) : ℂ :=
  if h : 1 ≤ n then
    haveI : Fintype (GaloisField p (N * n)) := Fintype.ofFinite _
    fibreSum (Assembly.liftChar χ (N * n)) (φ n h x)
  else 0

namespace CurveEuler

open Finset DirichletWeylBound.CharSum.Assembly

variable {p : ℕ} [Fact p.Prime]

theorem fibreSumSeq_eq_curveSum (χ : MulChar (ZMod p) ℂ) {N : ℕ} (x : GaloisField p N)
    (φ : ∀ n : ℕ, 1 ≤ n → GaloisField p N →+* GaloisField p (N * n)) :
    fibreSumSeq χ x φ = curveSum ![χ, χ⁻¹, χ⁻¹] x φ := by
  classical
  funext n
  by_cases hn : 1 ≤ n
  swap
  · simp [fibreSumSeq, curveSum, hn]
  have hc : ∀ (ρ : MulChar (ZMod p) ℂ) (y : GaloisField p (N * n)),
      (starRingEnd ℂ) (Assembly.liftChar ρ (N * n) y) = Assembly.liftChar ρ⁻¹ (N * n) y := fun ρ y
          => by
    rw [CharSum.conj_apply_inv, Assembly.liftChar_inv, MulChar.inv_apply']
  simp only [fibreSumSeq, curveSum, hn, ↓reduceDIte]
  unfold fibreSum
  refine Finset.sum_congr rfl fun w _ => ?_
  simp only [Fin.prod_univ_three, curveFactor, hc]
  simp

theorem curveSum_one {N : ℕ} (hN : 1 ≤ N) (x : GaloisField p N) (hx0 : x ≠ 0) (hx1 : x ≠ 1)
    (φ : ∀ n : ℕ, 1 ≤ n → GaloisField p N →+* GaloisField p (N * n)) (n : ℕ) (hn : 1 ≤ n) :
    curveSum (1 : Fin 3 → MulChar (ZMod p) ℂ) x φ n = ((p : ℂ) ^ N) ^ n - 3 := by
  classical
  set y := φ n hn x with hy
  have hy0 : y ≠ 0 := fun h => hx0 ((φ n hn).injective (by simpa [hy] using h))
  have hy1 : y ≠ 1 := fun h => hx1 ((φ n hn).injective (by simpa [hy] using h))
  have hf : ∀ z : GaloisField p (N * n),
      (1 : MulChar (ZMod p) ℂ) = 1 → Assembly.liftChar (1 : MulChar (ZMod p) ℂ) (N * n) z =
        if z ≠ 0 then 1 else 0 := by
    intro z _
    rw [Assembly.liftChar_one]
    by_cases h : z = 0
    · simp [h, MulChar.map_zero]
    · rw [MulChar.one_apply (isUnit_iff_ne_zero.2 h)]; simp [h]
  have hcard : Fintype.card (GaloisField p (N * n)) = p ^ (N * n) :=
    (Fintype.card_eq_nat_card).trans (GaloisField.card p (N * n) (by positivity))
  have hcard3 : (({0, 1, y⁻¹} : Finset (GaloisField p (N * n)))).card = 3 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    · simpa using fun h : (1 : GaloisField p (N * n)) = y⁻¹ => hy1 (by simpa using h.symm)
    · simp [Ne.symm hy0, zero_ne_one]
  have hpt : ∀ w : GaloisField p (N * n),
      (∏ i : Fin 3, Assembly.liftChar ((1 : Fin 3 → MulChar (ZMod p) ℂ) i) (N * n)
          (curveFactor y w i)) =
        if w ∉ ({0, 1, y⁻¹} : Finset _) then 1 else 0 := by
    intro w
    simp only [Fin.prod_univ_three, curveFactor, Pi.one_apply, hf _ rfl]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, Finset.mem_insert, Finset.mem_singleton, not_or]
    have h3 : y * w - 1 = 0 ↔ w = y⁻¹ := by
      rw [sub_eq_zero]; exact ⟨fun h => eq_inv_of_mul_eq_one_right h, fun h => by
        subst h; field_simp [hy0]⟩
    have h2 : w - 1 = 0 ↔ w = 1 := sub_eq_zero
    by_cases a : w = 0 <;> by_cases b : w = 1 <;> by_cases c : w = y⁻¹ <;>
      simp [a, b, c, h2, h3, hy0]
  simp only [curveSum, hn, ↓reduceDIte]
  simp only [hy.symm, hpt, Finset.sum_boole]
  have e1 : (Finset.univ.filter (fun w : GaloisField p (N * n) => w ∉
      ({0, 1, y⁻¹} : Finset _))).card
      = p ^ (N * n) - 3 := by
    rw [Finset.filter_not, Finset.filter_mem_eq_inter, Finset.univ_inter,
      Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, hcard, hcard3]
  rw [e1]
  have : 3 ≤ p ^ (N * n) := by rw [← hcard, ← hcard3]; exact Finset.card_le_univ _
  push_cast [Nat.cast_sub this]
  ring_nf

theorem hasTotalMult_curveSum_one {N : ℕ} (hN : 1 ≤ N) (x : GaloisField p N) (hx0 : x ≠ 0)
    (hx1 : x ≠ 1) (φ : ∀ n : ℕ, 1 ≤ n → GaloisField p N →+* GaloisField p (N * n)) :
    HasTotalMult (curveSum (1 : Fin 3 → MulChar (ZMod p) ℂ) x φ) (-2) := by
  have hq : (p : ℂ) ^ N ≠ 0 := pow_ne_zero _ (by exact_mod_cast (Fact.out : p.Prime).ne_zero)
  refine ⟨Fin 2, inferInstance, ![1, -3], ![(p : ℂ) ^ N, 1],
    fun k => by fin_cases k <;> simp [hq], fun n hn => ?_, ?_⟩
  · rw [curveSum_one hN x hx0 hx1 φ n hn, Fin.sum_univ_two]; simp; ring
  · rw [Fin.sum_univ_two]; simp; norm_num

/-! ### Sorried inputs (own tasks) -/

/-- **(a) Existence** (trace formula for the rank-one Kummer sheaf of `cs` on `C°`, Frobenius over
`𝔽_{p^{Nn}}` = `n`-th power, Frobenius invertible): `curveSum cs n = Σ_k c_k a_k^n`, `a_k ≠ 0`. -/
theorem exists_expPoly_curveSum (_hp : p ≠ 2) (cs : Fin 3 → MulChar (ZMod p) ℂ) {N : ℕ} (hN : 1 ≤ N)
    (x : GaloisField p N) (_hx0 : x ≠ 0) (_hx1 : x ≠ 1)
    (φ : ∀ n : ℕ, 1 ≤ n → GaloisField p N →+* GaloisField p (N * n)) :
    ∃ (T : Finset ℂ) (m : ℂ → ℂ), (∀ z ∈ T, z ≠ 0) ∧ (∀ z, ∃ k : ℤ, m z = k) ∧
      ∀ n : ℕ, 1 ≤ n → curveSum cs x φ n = ∑ z ∈ T, m z * z ^ n := by
  have : NeZero N := ⟨by omega⟩
  obtain ⟨ℓ, _, hℓ, ι, ρ, hρ, htr⟩ := Curve.exists_traceData (x := x) cs φ
  have : ∀ i, FiniteDimensional ℚ_[ℓ] (Curve.cohH x ℓ ρ hρ i) :=
    fun i => Curve.finiteDim_cohH ℓ ρ hρ hℓ i
  obtain ⟨T, m, -, hT0, hn, -, hmz⟩ := exists_expPoly_of_traces ι (Finset.Icc (0 : ℤ) 2)
    (fun i => (Curve.cohH x ℓ ρ hρ i : Type 1)) (fun i => Curve.frobEquiv ℓ ρ hρ i) ∅ (by simp)
  exact ⟨T, m, hT0, hmz, fun n hn1 => by rw [← htr n hn1, hn n]⟩

theorem tuple3_pow_card_sub_one (cs : Fin 3 → MulChar (ZMod p) ℂ) : cs ^ (p - 1) = 1 := by
  funext i
  ext a
  rw [Pi.pow_apply, MulChar.pow_apply_coe, Pi.one_apply, MulChar.one_apply_coe]
  exact mulChar_apply_pow_card_sub_one _ a.ne_zero

/-- Galois equivariance of `curveSum` (as `Assembly.kummerSum_pow_eq_hom`). -/
theorem curveSum_pow_eq_hom (K : Subfield ℂ) (σ : K →+* ℂ) (u : ℕ)
    (hmem : ∀ x : ℂ, x ^ (p - 1) = 1 → x ∈ K)
    (hσ : ∀ (x : ℂ) (hx : x ^ (p - 1) = 1), σ ⟨x, hmem x hx⟩ = x ^ u) (hu : u ≠ 0)
    (cs : Fin 3 → MulChar (ZMod p) ℂ) {N : ℕ} (x : GaloisField p N)
    (φ : ∀ n : ℕ, 1 ≤ n → GaloisField p N →+* GaloisField p (N * n)) (n : ℕ) :
    ∃ h : curveSum cs x φ n ∈ K, σ ⟨curveSum cs x φ n, h⟩ = curveSum (cs ^ u) x φ n := by
  classical
  by_cases hn : 1 ≤ n
  swap
  · have h0 : curveSum cs x φ n = 0 := by simp [curveSum, hn]
    have h0' : curveSum (cs ^ u) x φ n = 0 := by simp [curveSum, hn]
    refine ⟨h0 ▸ zero_mem K, ?_⟩
    have : (⟨curveSum cs x φ n, h0 ▸ zero_mem K⟩ : K) = 0 := Subtype.ext h0
    rw [this, map_zero, h0']
  have : Fintype (GaloisField p (N * n)) := Fintype.ofFinite _
  set t : GaloisField p (N * n) → ℂ :=
    fun w => ∏ i, liftChar (cs i) (N * n) (curveFactor (φ n hn x) w i) with ht
  have hZ : ∀ x : ℂ, (x = 0 ∨ x ^ (p - 1) = 1) → ∃ h : x ∈ K, σ ⟨x, h⟩ = x ^ u := by
    rintro x (rfl | hx)
    · refine ⟨zero_mem K, ?_⟩
      rw [zero_pow hu]
      exact map_zero σ
    · exact ⟨hmem x hx, hσ x hx⟩
  have hZt : ∀ w, t w = 0 ∨ t w ^ (p - 1) = 1 := by
    intro w
    by_cases h : ∃ i, liftChar (cs i) (N * n) (curveFactor (φ n hn x) w i) = 0
    · obtain ⟨i, hi⟩ := h
      left; exact Finset.prod_eq_zero (Finset.mem_univ i) hi
    · right
      push Not at h
      rw [ht]
      simp only [← Finset.prod_pow]
      apply Finset.prod_eq_one
      intro i _
      rcases liftChar_zero_or (cs i) (N * n) (curveFactor (φ n hn x) w i) with h0 | h1
      · exact absurd h0 (h i)
      · exact h1
  choose hK hσt using fun w => hZ (t w) (hZt w)
  let tK : GaloisField p (N * n) → K := fun w => ⟨t w, hK w⟩
  have hsum : curveSum cs x φ n = K.subtype (∑ w, tK w) := by
    simp only [curveSum, hn, ↓reduceDIte, tK, ht, map_sum, Subfield.coe_subtype]
    congr 1
    congr 1
    exact Subsingleton.elim _ _
  refine ⟨hsum ▸ (∑ w, tK w).2, ?_⟩
  have : (⟨curveSum cs x φ n, hsum ▸ (∑ w, tK w).2⟩ : K) = ∑ w, tK w := Subtype.ext hsum
  rw [this, map_sum]
  simp only [curveSum, hn, ↓reduceDIte, Pi.pow_apply, liftChar_pow, MulChar.pow_apply' _ hu,
      Finset.prod_pow]
  exact Finset.sum_congr (by congr 1; exact Subsingleton.elim _ _) fun w _ => hσt w

/-- **(b) Galois invariance** (as `Assembly.hasTotalMult_pow_of_coprime`,
Euler/GaloisInvariance.lean):
`curveSum (cs ^ u) n = σ_u (curveSum cs n)`. -/
theorem hasTotalMult_curveSum_pow_of_coprime (cs : Fin 3 → MulChar (ZMod p) ℂ) {N : ℕ}
    (x : GaloisField p N) (φ : ∀ n : ℕ, 1 ≤ n → GaloisField p N →+* GaloisField p (N * n)) (u : ℕ)
    (hu : Nat.Coprime u (orderOf cs)) {v : ℂ} (h : HasTotalMult (curveSum cs x φ) v) :
    HasTotalMult (curveSum (cs ^ u) x φ) v := by
  classical
  have : NeZero (p - 1) := ⟨by have := (Fact.out : p.Prime).two_le; omega⟩
  have hMN : orderOf cs ∣ p - 1 := orderOf_dvd_of_pow_eq_one (tuple3_pow_card_sub_one cs)
  obtain ⟨u', hu0, hu', hmod⟩ := exists_coprime_lift _ _ u hMN hu
  have hcs : cs ^ u = cs ^ u' := pow_eq_pow_iff_modEq.2 hmod.symm
  obtain ⟨K, hK, hmem, σ, hσ⟩ := exists_subfield_pow_hom (p - 1) u' hu'
  have hS := fun n => curveSum_pow_eq_hom K σ u' hmem hσ hu0 cs x φ n
  choose hSK hSσ using hS
  obtain ⟨κ, _, c, a, ha, hrep, rfl⟩ := h
  have h1 := IsAlgExpPolyMult.of_intRep K hK hSK c a ha hrep
  have h2 := IsAlgExpPolyMult.map_hom (T := curveSum (cs ^ u) x φ) K hK σ hSK
    (fun n => by rw [hcs]; exact (hSσ n).symm) h1
  obtain ⟨d, m, α, h0, -, hrep', hsum⟩ := h2
  refine ⟨Fin d, inferInstance, m, α, h0, hrep', ?_⟩
  exact_mod_cast hsum

/-- **(c) Cover relation** (Steps A + C: Kummer cover `t^D = w^{b₁}(w-1)^{b₂}(xw-1)^{b₃}` of `C°`
and its
`μ_{q^β}`-quotient; `χ(Y) = q^β χ(W)`). -/
theorem curve_cover_relation (hp : p ≠ 2) {N : ℕ} (hN : 1 ≤ N) (x : GaloisField p N) (hx0 : x ≠ 0)
    (hx1 : x ≠ 1) (φ : ∀ n : ℕ, 1 ≤ n → GaloisField p N →+* GaloisField p (N * n))
    (E : (Fin 3 → MulChar (ZMod p) ℂ) → ℂ)
    (hE : ∀ cs, HasTotalMult (curveSum cs x φ) (E cs)) (cs : Fin 3 → MulChar (ZMod p) ℂ)
    (hD : 1 < orderOf cs) (q : ℕ) (hq : q.Prime) (hqD : q ∣ orderOf cs) (β c : ℕ)
    (hDc : orderOf cs = q ^ β * c) (hqc : ¬ q ∣ c) :
    ∑ k ∈ range (orderOf cs), E (cs ^ k) = (q ^ β : ℂ) * ∑ k ∈ range c, E ((cs ^ (q ^ β)) ^ k) :=
  curve_cover_relation_aux hp hN x hx0 hx1 φ (fun cs => curveSum cs x φ)
    (fun _ n hn => by simp only [curveSum, hn, ↓reduceDIte]; rfl) E hE cs hD q hq hqD β c hDc hqc

/-! ### Assembly -/

/-- **Euler characteristic of every Kummer sheaf on `C°` is `-2`.** -/
theorem totalMult_curveSum_eq_neg_two (hp : p ≠ 2) (cs : Fin 3 → MulChar (ZMod p) ℂ) {N : ℕ}
    (hN : 1 ≤ N) (x : GaloisField p N) (hx0 : x ≠ 0) (hx1 : x ≠ 1)
    (φ : ∀ n : ℕ, 1 ≤ n → GaloisField p N →+* GaloisField p (N * n))
    {κ : Type} [Fintype κ] (c a : κ → ℂ) (ha : ∀ k, a k ≠ 0)
    (h : ∀ n : ℕ, 1 ≤ n → curveSum cs x φ n = ∑ k, c k * a k ^ n) :
    ∑ k, c k = -2 := by
  classical
  have hex' : ∀ cs : Fin 3 → MulChar (ZMod p) ℂ, ∃ v, HasTotalMult (curveSum cs x φ) v := fun cs
      => by
    obtain ⟨T, m, hT, hz, hm⟩ := exists_expPoly_curveSum hp cs hN x hx0 hx1 φ
    exact ⟨_, hasTotalMult_of_rep T m hT hz hm⟩
  choose E hE using hex'
  have hord : ∀ g : Additive (Fin 3 → MulChar (ZMod p) ℂ), addOrderOf g = orderOf g.toMul :=
    fun g => addOrderOf_ofMul_eq_orderOf g.toMul
  let e : Additive (Fin 3 → MulChar (ZMod p) ℂ) → ℂ := fun g => E g.toMul + 4
  have key : ∀ g, e g = 2 := by
    refine euler_eq_two_of_galois_cover e ?_ ?_ ?_
    · have := hasTotalMult_unique (hE 1) (hasTotalMult_curveSum_one hN x hx0 hx1 φ)
      simp [e, this]; norm_num
    · intro g u hu
      rw [hord] at hu
      have := hasTotalMult_unique (hE _)
        (hasTotalMult_curveSum_pow_of_coprime g.toMul x φ u hu (hE g.toMul))
      simp [e, this]
    · intro g hg q hq hqD β c hDc hqc
      simp only [hord] at hg hqD hDc ⊢
      have := curve_cover_relation hp hN x hx0 hx1 φ E hE g.toMul hg q hq hqD β c hDc hqc
      simp only [e, toMul_nsmul, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range,
          nsmul_eq_mul]
      have hD' : ((orderOf g.toMul : ℕ) : ℂ) = (q : ℂ) ^ β * c := by exact_mod_cast hDc
      rw [this, hD']
      ring
  have := (hE cs).sum_eq c a ha h
  have h2 := key (Additive.ofMul cs)
  simp only [e, toMul_ofMul] at h2
  linear_combination this + h2

end CurveEuler

end DirichletWeylBound.CharSum
