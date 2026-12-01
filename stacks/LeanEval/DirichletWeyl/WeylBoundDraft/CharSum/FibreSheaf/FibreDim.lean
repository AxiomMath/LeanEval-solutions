module

public import LeanEval.DirichletWeyl.WeylBoundDraft.CharSum.FibreSheaf
public import LeanEval.DirichletWeyl.WeylBoundDraft.CharSum.EulerFromCounts
public import LeanEval.DirichletWeyl.WeylBoundDraft.CharSum.FibreSheaf.FibreEuler

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 400000

/-!
# Fibre cohomology: `dim H¹_c = 2` and the trace identity (leaf `L1.A3b`, BLUEPRINT-CS-L1.md §2)

For a rational point `x ∈ U_g(𝔽_q)`, `q = p^N`, let `V_i = Hⁱ_c(C_k̄, 𝓛_x)` (`C = 𝔸¹ ∖ {0,1,1/x}`)
with its Frobenius `F_i`.  Leaf `A3a` shows `V_0 = V_2 = 0`, and the trace formula on the fibre over
all `𝔽_{q^n}` gives `ι (Σ_i (-1)^i Tr(F_i^n)) = S_n`, `S_n = fibreSum` over `𝔽_{q^n}`.

This file packages that cohomological input as `FibreCohData` (a purely linear-algebraic structure,
in the style of `FrobeniusData`/`FibreH1Data`) and proves from it, using the uniqueness of
exponential polynomials (`ExpPoly.lean`, `alternating_finrank_eq_sum_coeff`):

* `FibreCohData.trace_one`: `ι (Tr (F_1^n)) = - S_n` (the trace identity),
* `FibreCohData.finrank_one_eq_two`: `dim V_1 = 2`, given the **Euler characteristic** statement
  `FibreEuler S` ("every exponential-polynomial representation of `S` has total multiplicity `-2`"),
* `totalMult_fibreSum_eq_neg_two` (modulo the sorried inputs of `FibreEuler.lean`): `FibreEuler` for
the fibre sums
  `n ↦ Σ_w χ_{q^n}(w) χ̄_{q^n}(w-1) χ̄_{q^n}(xw-1)`  (`χ(C°) = 2 - 4 = -2`).
-/

@[expose] public noncomputable section

open Module Polynomial

universe u

namespace DirichletWeylBound.CharSum

section Abstract

/-- **Euler characteristic statement** for a sequence `S`: every exponential polynomial
representation `S n = Σ_k c_k a_k^n` (`n ≥ 1`, all `a_k ≠ 0`) has total multiplicity `-2`. -/
def FibreEuler (S : ℕ → ℂ) : Prop :=
  ∀ {κ : Type} [Fintype κ] (c a : κ → ℂ), (∀ k, a k ≠ 0) →
    (∀ n : ℕ, 1 ≤ n → S n = ∑ k, c k * a k ^ n) → ∑ k, c k = -2

/-- The Euler characteristic statement is stable under the twist `S n ↦ κ^n S n` by a nonzero
constant. -/
theorem FibreEuler.twist {S : ℕ → ℂ} (hS : FibreEuler S) {κ : ℂ} (hκ : κ ≠ 0) :
    FibreEuler (fun n => κ ^ n * S n) := by
  intro K _ c a ha h
  refine hS c (fun k => a k * κ⁻¹) (fun k => mul_ne_zero (ha k) (inv_ne_zero hκ)) (fun n hn => ?_)
  have := h n hn
  simp only at this
  have hk : κ ^ n ≠ 0 := pow_ne_zero _ hκ
  have : S n = (κ ^ n)⁻¹ * ∑ k, c k * a k ^ n := by
    rw [← this]; field_simp
  rw [this, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [mul_pow, inv_pow]; ring

/-- The cohomological input for one fibre: finite-dimensional `V_i = Hⁱ_c` with Frobenius
automorphisms, `H⁰_c = H²_c = 0` (leaf `A3a`), vanishing outside `[0, 2]` (curve), and the trace
formula `ι (Σ_i (-1)^i Tr (F_i^n)) = S_n` for `n ≥ 1`. -/
structure FibreCohData.{v} (E : Type*) [Field E] (ι : E →+* ℂ) (S : ℕ → ℂ) where
  V : ℤ → Type v
  [acV : ∀ i, AddCommGroup (V i)]
  [mV : ∀ i, Module E (V i)]
  [fdV : ∀ i, FiniteDimensional E (V i)]
  F : ∀ i, V i ≃ₗ[E] V i
  zero : Subsingleton (V 0)
  two : Subsingleton (V 2)
  trace_formula : ∀ n : ℕ, 1 ≤ n →
    ι (∑ i ∈ Finset.Icc (0 : ℤ) 2, (-1 : E) ^ i *
      LinearMap.trace E (V i) (((F i : V i →ₗ[E] V i)) ^ n)) = S n

attribute [instance] FibreCohData.acV FibreCohData.mV FibreCohData.fdV

variable {E : Type*} [Field E] {ι : E →+* ℂ} {S : ℕ → ℂ} (D : FibreCohData.{u} E ι S)

private theorem trace_pow_eq_zero_of_subsingleton {V : Type*} [AddCommGroup V] [Module E V]
    [FiniteDimensional E V] [Subsingleton V] (f : V ≃ₗ[E] V) (n : ℕ) :
    LinearMap.trace E V (((f : V →ₗ[E] V)) ^ n) = 0 := by
  have : (((f : V →ₗ[E] V)) ^ n) = 0 := Subsingleton.elim _ _
  simp [this]

/-- The alternating trace over `[0, 2]` is `-Tr (F_1^n)` once `H⁰_c = H²_c = 0`. -/
theorem FibreCohData.altTrace_eq (n : ℕ) :
    (∑ i ∈ Finset.Icc (0 : ℤ) 2, (-1 : E) ^ i *
      LinearMap.trace E (D.V i) (((D.F i : D.V i →ₗ[E] D.V i)) ^ n)) =
      - LinearMap.trace E (D.V 1) (((D.F 1 : D.V 1 →ₗ[E] D.V 1)) ^ n) := by
  have := D.zero
  have := D.two
  have : Finset.Icc (0 : ℤ) 2 = {0, 1, 2} := by decide
  rw [this, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton,
    trace_pow_eq_zero_of_subsingleton (D.F 0), trace_pow_eq_zero_of_subsingleton (D.F 2)]
  simp

/-- **The trace identity**: `Tr (F^n | H¹_c) = - S_n` for all `n ≥ 1`. -/
theorem FibreCohData.trace_one (n : ℕ) (hn : 1 ≤ n) :
    ι (LinearMap.trace E (D.V 1) (((D.F 1 : D.V 1 →ₗ[E] D.V 1)) ^ n)) = - S n := by
  have h := D.trace_formula n hn
  rw [D.altTrace_eq, map_neg] at h
  rw [← h, neg_neg]

/-- **`dim H¹_c = 2`**, given the Euler characteristic statement for `S`. -/
theorem FibreCohData.finrank_one_eq_two (hS : FibreEuler S) : finrank E (D.V 1) = 2 := by
  classical
  obtain ⟨T, m, -, hT0, hn, -⟩ :=
    exists_expPoly_of_traces ι (Finset.Icc (0 : ℤ) 2) D.V D.F ∅ (by simp)
  have halt := alternating_finrank_eq_sum_coeff ι (Finset.Icc (0 : ℤ) 2) D.V D.F
    (fun x : T => m x) (fun x : T => (x : ℂ)) (fun x => hT0 x x.2) (fun n hn1 => by
      rw [Finset.sum_coe_sort T (fun x => m x * x ^ n), ← hn n])
  have htwo := hS (κ := T) (fun x => m x) (fun x => (x : ℂ)) (fun x => hT0 x x.2)
    (fun n hn1 => by
      rw [← D.trace_formula n hn1, Finset.sum_coe_sort T (fun x => m x * x ^ n), ← hn n])
  rw [htwo] at halt
  have := D.zero
  have := D.two
  have h0 : finrank E (D.V 0) = 0 := finrank_zero_of_subsingleton
  have h2 : finrank E (D.V 2) = 0 := finrank_zero_of_subsingleton
  have : Finset.Icc (0 : ℤ) 2 = {0, 1, 2} := by decide
  rw [this, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton,
    h0, h2] at halt
  simp only [zpow_ofNat, pow_zero, CharP.cast_eq_zero, mul_zero, pow_one, neg_mul, one_mul,
    even_two, Even.neg_pow, one_pow, add_zero, zero_add, neg_inj] at halt
  exact_mod_cast halt

end Abstract

section FibreSum

variable {p : ℕ} [Fact p.Prime]

/-- **Euler characteristic of the fibre** (sorried; task posted).  For `x ∈ 𝔽_{p^N} ∖ {0, 1}` the
sequence `n ↦ Σ_w χ_{q^n}(w) χ̄_{q^n}(w-1) χ̄_{q^n}(xw-1)` has total multiplicity `-2` in every
exponential-polynomial representation: it is the Euler characteristic `χ_c` of the Kummer sheaf
`𝓛` on `C° = 𝔸¹ ∖ {0,1,1/x}` (tame, rank one, `= χ_c(C°) = 1 - 3 = -2`,
Grothendieck–Ogg–Shafarevich;
for `χ = 1` this is the count `q^n - 3`). -/
theorem totalMult_fibreSum_eq_neg_two (χ : MulChar (ZMod p) ℂ) {N : ℕ} (hN : 1 ≤ N)
    (x : GaloisField p N) (hx0 : x ≠ 0) (hx1 : x ≠ 1)
    (φ : ∀ n : ℕ, 1 ≤ n → GaloisField p N →+* GaloisField p (N * n)) :
    FibreEuler (fibreSumSeq χ x φ) := by
  intro κ _ c a ha h
  rw [CurveEuler.fibreSumSeq_eq_curveSum] at h
  by_cases hp : p = 2
  · subst hp
    have h1 : (![χ, χ⁻¹, χ⁻¹] : Fin 3 → MulChar (ZMod 2) ℂ) = 1 := by
      have hχ : χ = 1 := by
        ext u
        have : u = 1 := Subsingleton.elim _ _
        subst this; simp
      subst hχ; ext i; fin_cases i <;> simp
    rw [h1] at h
    exact (CurveEuler.hasTotalMult_curveSum_one hN x hx0 hx1 φ).sum_eq c a ha h
  · exact CurveEuler.totalMult_curveSum_eq_neg_two hp _ hN x hx0 hx1 φ c a ha h

/-- **Leaf `L1.A3b`.**  Given the fibre cohomology data for `S_n = fibreSum` over `𝔽_{q^n}`
(`H⁰_c = H²_c = 0`, trace formula): `dim H¹_c = 2` and `Tr (F^n | H¹_c) = - S_n`. -/
theorem FibreCohData.finrank_and_trace (χ : MulChar (ZMod p) ℂ) {N : ℕ} (hN : 1 ≤ N)
    (x : GaloisField p N) (hx0 : x ≠ 0) (hx1 : x ≠ 1)
    (φ : ∀ n : ℕ, 1 ≤ n → GaloisField p N →+* GaloisField p (N * n))
    {E : Type*} [Field E] {ι : E →+* ℂ} (D : FibreCohData.{u} E ι (fibreSumSeq χ x φ)) :
    finrank E (D.V 1) = 2 ∧ ∀ n : ℕ, 1 ≤ n →
      ι (LinearMap.trace E (D.V 1) (((D.F 1 : D.V 1 →ₗ[E] D.V 1)) ^ n)) =
        - fibreSumSeq χ x φ n :=
  ⟨D.finrank_one_eq_two (totalMult_fibreSum_eq_neg_two χ hN x hx0 hx1 φ), D.trace_one⟩

/-- **`dim = 2` from the trace identity on `H¹_c` alone.**  If `F` is an automorphism of the finite
dimensional space `W` with `ι Tr (F^n) = - S n` for all `n ≥ 1`, and `S` satisfies the Euler
characteristic statement `FibreEuler S`, then `dim W = 2`.  (Variant
of `FibreCohData.finrank_one_eq_two`
which does not need the vanishing of `H⁰_c`, `H²_c` as separate data: their contribution is already
accounted for in the trace identity.) -/
theorem finrank_eq_two_of_trace {E : Type*} [Field E] (ι : E →+* ℂ) {S : ℕ → ℂ} (hS : FibreEuler S)
    {W : Type*} [AddCommGroup W] [Module E W] [FiniteDimensional E W] (F : W ≃ₗ[E] W)
    (h : ∀ n : ℕ, 1 ≤ n → ι (LinearMap.trace E W (((F : W →ₗ[E] W)) ^ n)) = - S n) :
    finrank E W = 2 := by
  classical
  obtain ⟨T, m, -, hT0, hn, -⟩ :=
    exists_expPoly_of_traces ι ({1} : Finset ℤ) (fun _ => W) (fun _ => F) ∅ (by simp)
  have hsing : ∀ n : ℕ, 1 ≤ n → ι (∑ i ∈ ({1} : Finset ℤ), (-1 : E) ^ i *
      LinearMap.trace E W (((F : W →ₗ[E] W)) ^ n)) = S n := fun n hn1 => by
    rw [Finset.sum_singleton, zpow_one, neg_one_mul, map_neg, h n hn1, neg_neg]
  have halt := alternating_finrank_eq_sum_coeff ι ({1} : Finset ℤ) (fun _ => W) (fun _ => F)
    (fun x : T => m x) (fun x : T => (x : ℂ)) (fun x => hT0 x x.2) (fun n hn1 => by
      rw [Finset.sum_coe_sort T (fun x => m x * x ^ n), ← hn n])
  have htwo := hS (κ := T) (fun x => m x) (fun x => (x : ℂ)) (fun x => hT0 x x.2)
    (fun n hn1 => by
      rw [← hsing n hn1, Finset.sum_coe_sort T (fun x => m x * x ^ n), ← hn n])
  rw [htwo, Finset.sum_singleton, zpow_one] at halt
  have : (finrank E W : ℂ) = 2 := by linear_combination -halt
  exact_mod_cast this

/-- **Euler characteristic of the fibre, partial embeddings** (`φ n` only for `n ≥ 1`): the
unfolded form of `totalMult_fibreSum_eq_neg_two` (`fibreSumSeq`), `χ_c = -2`. -/
theorem fibreEuler_partial (χ : MulChar (ZMod p) ℂ) {N : ℕ} (hN : 1 ≤ N)
    (x : GaloisField p N) (hx0 : x ≠ 0) (hx1 : x ≠ 1)
    (φ : ∀ n : ℕ, 1 ≤ n → GaloisField p N →+* GaloisField p (N * n)) :
    FibreEuler (fun n => if h : 1 ≤ n then
      (haveI : Fintype (GaloisField p (N * n)) := Fintype.ofFinite _
       fibreSum (Assembly.liftChar χ (N * n)) (φ n h x)) else 0) :=
  totalMult_fibreSum_eq_neg_two χ hN x hx0 hx1 φ

end FibreSum

end DirichletWeylBound.CharSum
