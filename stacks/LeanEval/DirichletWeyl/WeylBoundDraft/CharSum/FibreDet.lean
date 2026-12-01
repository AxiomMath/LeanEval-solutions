module

public import LeanEval.DirichletWeyl.WeylBoundDraft.CharSum.FibreDetJacobi
public import Mathlib.RingTheory.Norm.Transitivity
public import Mathlib.FieldTheory.Finite.GaloisField

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 400000

/-!
# The determinant of the fibre Frobenius is a Jacobi sum (elementary purity input, leaf `L1.B`)

Let `K` be a finite field with `q` elements, `L / K` its quadratic extension, `χ ≠ 1` a
multiplicative character of `K`, `χ_L = χ ∘ N_{L/K}`, and `r ∈ K ∖ {0, 1}`.  With the fibre sum
`I(r) = Σ_w χ(w) χ̄(w-1) χ̄(rw-1)` (`fibreSum`):

* **(J1, symmetric square)** `I_K(r)² + I_L(r) = 2 Σ_{s,t ∈ K} χ(t) χ̄(1+s+t) χ̄(1+rs+r²t)`:
  the right side is twice the sum of the completely multiplicative function
  `λ(P) = χ(P(0)) χ̄(P(1)) χ̄(r² P(1/r))` over the monic quadratics `P = X² + sX + t`
  (`h₂ = (p₁² + p₂)/2` for the power sums `p₁ = I_K(r)`, `p₂ = I_L(r)`): a split `P = (X-w)(X-w')`
  gives
  `λ(w)λ(w')`, an irreducible `P` the value `χ_L(x)χ̄_L(x-1)χ̄_L(rx-1)` at either root `x ∈ L ∖ K`,
  and
  `P = (X-w)²` the value `χ_L` at `w ∈ K`.
* **(J2, Jacobi sum)** `‖Σ_{s,t} χ(t) χ̄(1+s+t) χ̄(1+rs+r²t)‖ = q`: substitute `A = t`, `B = 1+s+t`;
then
  `1 + rs + r²t = (1-r) + rB + r(r-1)A`, and scaling `A, B` reduces the sum to `unit × J(χ, χ̄,
  χ̄)`, where
  `J(χ, χ̄, χ̄) = Σ_{a+b+c=1} χ(a) χ̄(b) χ̄(c) = χ(-1) q` (since `χ χ̄ = 1`: the inner sum over `a +
  b = 1 - c` is
  `-χ(-1)` for `c ≠ 1` and `(q-1)χ(-1)` for `c = 1`).

Consequence (`norm_fibreSum_sq_add`): `‖I_K(r)² + I_L(r)‖ = 2q`.  If `α, β` are the Frobenius
eigenvalues on
`H¹_c` of the fibre (`α^n + β^n = -I_{q^n}(r)`), then `αβ = (I_K(r)² + I_L(r))/2` has `|αβ| = q`,
which with the Weil II upper bound `|α|, |β| ≤ q^{1/2}` gives purity (no ordinary `H¹`, Poincaré
duality or local monodromy). Checked numerically for `p ∈ {7, 11, 13}` and characters of orders `2,
3, 4, 5, 6`.
-/

@[expose] public section

namespace DirichletWeylBound.CharSum

open Complex

local notation "conj" => starRingEnd ℂ

variable {K : Type*} [Field K] [Fintype K] [DecidableEq K]

/-- The lift `χ ∘ N_{L/K}` of a multiplicative character to a finite extension `L`. -/
noncomputable def normChar (χ : MulChar K ℂ) (L : Type*) [Field L] [Algebra K L] : MulChar L ℂ :=
  MulChar.ofUnitHom (χ.toUnitHom.comp (Units.map (Algebra.norm K (S := L) : L →* K)))

theorem normChar_apply (χ : MulChar K ℂ) (L : Type*) [Field L] [Algebra K L] [FiniteDimensional K L]
    (x : L) : normChar χ L x = χ (Algebra.norm K x) := by
  by_cases hx : x = 0
  · subst hx
    have h : Algebra.norm K (0 : L) = 0 := by
      exact (Algebra.norm_eq_zero_iff).2 rfl
    rw [h, MulChar.map_zero, MulChar.map_zero]
  · lift x to Lˣ using IsUnit.mk0 x hx
    unfold normChar
    rw [MulChar.ofUnitHom_coe]
    simp [MulChar.coe_toUnitHom]

variable {L : Type*} [Field L] [Fintype L] [DecidableEq L] [Algebra K L]

/-- Reduction of sums over fibres: `Σ_a F (e a) = Σ_b #(fibre b) • F b`. -/
theorem sum_comp_fibre {α β M : Type*} [Fintype α] [Fintype β] [DecidableEq β] [AddCommMonoid M]
    (e : α → β) (F : β → M) :
    ∑ a, F (e a) = ∑ b, (Finset.univ.filter fun a => e a = b).card • F b := by
  rw [← Finset.sum_fiberwise Finset.univ e (fun a => F (e a))]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.sum_congr rfl (g := fun _ => F b) (fun a ha => by rw [(Finset.mem_filter.1 ha).2]),
    Finset.sum_const]

section TwoDim

variable (hL : Module.finrank K L = 2)
include hL

/-- Cayley–Hamilton and the norm of a translate, for a 2-dimensional extension. -/
theorem two_dim_facts (x : L) :
    (∀ a : K, Algebra.norm K (x - algebraMap K L a) =
      a ^ 2 - a * Algebra.trace K L x + Algebra.norm K x) ∧
    x * x - algebraMap K L (Algebra.trace K L x) * x + algebraMap K L (Algebra.norm K x) = 0 := by
  haveI : Module.Finite K L := Module.finite_of_finrank_pos (by omega)
  let b := Module.finBasisOfFinrankEq K L hL
  set M := Algebra.leftMulMatrix b x with hM
  have htr : Algebra.trace K L x = M 0 0 + M 1 1 := by
    rw [Algebra.trace_eq_matrix_trace b, Matrix.trace_fin_two]
  have hdet : Algebra.norm K x = M 0 0 * M 1 1 - M 0 1 * M 1 0 := by
    rw [Algebra.norm_eq_matrix_det b, Matrix.det_fin_two]
  constructor
  · intro a
    rw [Algebra.norm_eq_matrix_det b, map_sub, AlgHom.commutes, Matrix.det_fin_two, htr, hdet]
    simp [hM, Matrix.algebraMap_eq_diagonal]
    ring
  · apply Algebra.leftMulMatrix_injective b
    rw [map_zero]
    simp only [map_add, map_sub, map_mul, AlgHom.commutes]
    ext i j
    rw [htr, hdet]
    fin_cases i <;> fin_cases j <;>
      simp [hM, Matrix.mul_apply, Fin.sum_univ_two, Matrix.algebraMap_eq_diagonal] <;> ring

/-- The fibre-counting bound: `#{(w,w') : (-(w+w'), ww') = z} + #{x ∈ L : (-Tr x, N x) = z} ≤ 2`. -/
theorem fibre_card_le (z : K × K) :
    (Finset.univ.filter fun p : K × K => (-(p.1 + p.2), p.1 * p.2) = z).card +
    (Finset.univ.filter fun x : L => (-Algebra.trace K L x, Algebra.norm K x) = z).card ≤ 2 := by
  classical
  obtain ⟨s, t⟩ := z
  -- every element of the `L`-fibre is a root
  have hroot : ∀ x : L, (-Algebra.trace K L x, Algebra.norm K x) = (s, t) →
      x * x + algebraMap K L s * x + algebraMap K L t = 0 := by
    intro x hx
    have h1 := (two_dim_facts hL x).2
    simp only [Prod.mk.injEq] at hx
    obtain ⟨rfl, rfl⟩ := hx
    rw [map_neg]; linear_combination h1
  by_cases hA : ∃ w : K, w * w + s * w + t = 0
  · obtain ⟨w, hw⟩ := hA
    set w' : K := -s - w with hw'
    have ht : t = w * w' := by rw [hw']; linear_combination hw
    -- pairs
    have hP : (Finset.univ.filter fun p : K × K => (-(p.1 + p.2), p.1 * p.2) = (s, t)) ⊆
        ({w, w'} : Finset K).image (fun a => (a, -s - a)) := by
      intro p hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Prod.mk.injEq] at hp
      obtain ⟨h1, h2⟩ := hp
      have hb : p.2 = -s - p.1 := by linear_combination -h1
      have hq : p.1 * p.1 + s * p.1 + t = 0 := by rw [← h2, hb]; ring
      have : (p.1 - w) * (p.1 - w') = 0 := by
        rw [hw']; linear_combination hq - hw
      rcases mul_eq_zero.1 this with h | h
      · refine Finset.mem_image.2 ⟨w, by simp, ?_⟩
        ext <;> simp [sub_eq_zero.1 h, hb]
      · refine Finset.mem_image.2 ⟨w', by simp, ?_⟩
        ext <;> simp [sub_eq_zero.1 h, hb]
    have hLfac : ∀ x : L, x * x + algebraMap K L s * x + algebraMap K L t =
        (x - algebraMap K L w) * (x - algebraMap K L w') := by
      intro x
      rw [ht, hw']
      simp only [map_sub, map_neg, map_mul]
      ring
    have hX : ∀ x : L, (-Algebra.trace K L x, Algebra.norm K x) = (s, t) →
        x = algebraMap K L w ∨ x = algebraMap K L w' := by
      intro x hx
      have := hroot x hx
      rw [hLfac] at this
      rcases mul_eq_zero.1 this with h | h
      · exact Or.inl (sub_eq_zero.1 h)
      · exact Or.inr (sub_eq_zero.1 h)
    have hc : ∀ c : K, (-Algebra.trace K L (algebraMap K L c), Algebra.norm K (algebraMap K L c))
        = (s, t) → -(c + c) = s ∧ c ^ 2 = t := by
      intro c hc
      simp only [Prod.mk.injEq] at hc
      rw [Algebra.trace_algebraMap, Algebra.norm_algebraMap, hL, two_smul] at hc
      exact hc
    by_cases hww : w = w'
    · have h1 : (Finset.univ.filter fun p : K × K => (-(p.1 + p.2), p.1 * p.2) = (s, t)).card ≤ 1 :=
        by
        refine (Finset.card_le_card hP).trans (Finset.card_image_le.trans ?_)
        rw [← hww]; simp
      have h2 : (Finset.univ.filter fun x : L =>
          (-Algebra.trace K L x, Algebra.norm K x) = (s, t)).card ≤ 1 := by
        refine (Finset.card_le_card (t := {algebraMap K L w}) ?_).trans (by simp)
        intro x hx
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
        rcases hX x hx with h | h
        · simp [h]
        · simp [h, hww]
      omega
    · have h1 : (Finset.univ.filter fun p : K × K => (-(p.1 + p.2), p.1 * p.2) = (s, t)).card ≤ 2 :=
        (Finset.card_le_card hP).trans (Finset.card_image_le.trans Finset.card_le_two)
      have h2 : (Finset.univ.filter fun x : L =>
          (-Algebra.trace K L x, Algebra.norm K x) = (s, t)) = ∅ := by
        refine Finset.eq_empty_of_forall_notMem fun x hx => ?_
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
        rcases hX x hx with h | h
        · subst h
          have := hc w hx
          apply hww
          rw [hw']; linear_combination -this.1
        · subst h
          have := hc w' hx
          apply hww
          rw [hw']; linear_combination this.1
      rw [h2]; simpa using h1
  · have h1 : (Finset.univ.filter fun p : K × K => (-(p.1 + p.2), p.1 * p.2) = (s, t)) = ∅ := by
      refine Finset.eq_empty_of_forall_notMem fun p hp => hA ⟨p.1, ?_⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Prod.mk.injEq] at hp
      obtain ⟨h1, h2⟩ := hp
      have hb : p.2 = -s - p.1 := by linear_combination -h1
      rw [← h2, hb]; ring
    rw [h1, Finset.card_empty, zero_add]
    by_cases hne : (Finset.univ.filter fun x : L =>
        (-Algebra.trace K L x, Algebra.norm K x) = (s, t)).Nonempty
    · obtain ⟨x0, hx0⟩ := hne
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx0
      refine (Finset.card_le_card (t := {x0, -algebraMap K L s - x0}) ?_).trans Finset.card_le_two
      intro y hy
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
      have h1 := hroot y hy
      have h0 := hroot x0 hx0
      have : (y - x0) * (y + x0 + algebraMap K L s) = 0 := by linear_combination h1 - h0
      rcases mul_eq_zero.1 this with h | h
      · simp [sub_eq_zero.1 h]
      · simp only [Finset.mem_insert, Finset.mem_singleton]
        right; linear_combination h
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      rw [hne]; simp

/-- The fibre counts are exactly `2`. -/
theorem fibre_card_eq (z : K × K) :
    (Finset.univ.filter fun p : K × K => (-(p.1 + p.2), p.1 * p.2) = z).card +
    (Finset.univ.filter fun x : L => (-Algebra.trace K L x, Algebra.norm K x) = z).card = 2 := by
  classical
  haveI : Module.Finite K L := Module.finite_of_finrank_pos (by omega)
  have hsum : ∑ z : K × K, ((Finset.univ.filter fun p : K × K => (-(p.1 + p.2), p.1 * p.2) = z).card
      +
      (Finset.univ.filter fun x : L => (-Algebra.trace K L x, Algebra.norm K x) = z).card) =
      ∑ _z : K × K, 2 := by
    rw [Finset.sum_add_distrib]
    have h1 := Finset.card_eq_sum_card_fiberwise (s := (Finset.univ : Finset (K × K)))
      (t := Finset.univ) (f := fun p : K × K => (-(p.1 + p.2), p.1 * p.2))
          (fun _ _ => Finset.mem_univ _)
    have h2 := Finset.card_eq_sum_card_fiberwise (s := (Finset.univ : Finset L))
      (t := Finset.univ) (f := fun x : L => (-Algebra.trace K L x, Algebra.norm K x))
      (fun _ _ => Finset.mem_univ _)
    rw [← h1, ← h2, Finset.card_univ, Finset.card_univ, Fintype.card_prod,
      Module.card_eq_pow_finrank (K := K) (V := L), hL]
    simp; ring
  exact (Finset.sum_eq_sum_iff_of_le (fun z _ => fibre_card_le hL z)).1 hsum z (Finset.mem_univ _)

end TwoDim

/-- **(J1)** The symmetric-square identity `I_K(r)² + I_L(r) = 2 · quadSum χ r` for a quadratic
extension `L / K`. -/
theorem fibreSum_sq_add_fibreSum_normChar (hL : Module.finrank K L = 2) (χ : MulChar K ℂ) (r : K) :
    fibreSum χ r ^ 2 + fibreSum (normChar χ L) (algebraMap K L r) = 2 * quadSum χ r := by
  classical
  haveI : Module.Finite K L := Module.finite_of_finrank_pos (by omega)
  set F : K × K → ℂ := fun z => χ z.2 * conj (χ (1 + z.1 + z.2)) * conj
      (χ (1 + r * z.1 + r ^ 2 * z.2))
    with hF
  have hq : quadSum χ r = ∑ z, F z := by
    rw [Fintype.sum_prod_type]; rfl
  have h1 : fibreSum χ r ^ 2 = ∑ p : K × K, F (-(p.1 + p.2), p.1 * p.2) := by
    rw [sq, fibreSum, Finset.sum_mul_sum, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun w' _ => ?_
    simp only [hF]
    have e1 : 1 + -(w + w') + w * w' = (w - 1) * (w' - 1) := by ring
    have e2 : 1 + r * -(w + w') + r ^ 2 * (w * w') = (r * w - 1) * (r * w' - 1) := by ring
    rw [e1, e2]
    simp only [map_mul]
    ring
  have h2 : fibreSum (normChar χ L) (algebraMap K L r) =
      ∑ x : L, F (-Algebra.trace K L x, Algebra.norm K x) := by
    rw [fibreSum]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [hF]
    have hn1 := (two_dim_facts hL x).1 1
    rw [map_one] at hn1
    have hn2 := (two_dim_facts hL (algebraMap K L r * x)).1 1
    have ht : Algebra.trace K L (algebraMap K L r * x) = r * Algebra.trace K L x := by
      rw [← Algebra.smul_def, map_smul, smul_eq_mul]
    have hN : Algebra.norm K (algebraMap K L r * x) = r ^ 2 * Algebra.norm K x := by
      rw [map_mul, Algebra.norm_algebraMap, hL]
    rw [map_one, ht, hN] at hn2
    rw [normChar_apply, normChar_apply, normChar_apply, hn1, hn2]
    simp only [one_pow, mul_one]
    congr 3 <;> ring_nf
  rw [h1, h2, sum_comp_fibre, sum_comp_fibre, ← Finset.sum_add_distrib, hq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [← add_smul, fibre_card_eq hL z]
  simp [two_smul, two_mul]

/-- **Determinant of the fibre Frobenius**: `‖I_K(r)² + I_L(r)‖ = 2q`. -/
theorem norm_fibreSum_sq_add (hL : Module.finrank K L = 2) {χ : MulChar K ℂ} (hχ : χ ≠ 1) {r : K}
    (h0 : r ≠ 0) (h1 : r ≠ 1) :
    ‖fibreSum χ r ^ 2 + fibreSum (normChar χ L) (algebraMap K L r)‖ = 2 * Fintype.card K := by
  rw [fibreSum_sq_add_fibreSum_normChar hL χ r, norm_mul, norm_quadSum hχ h0 h1]
  simp

end DirichletWeylBound.CharSum
