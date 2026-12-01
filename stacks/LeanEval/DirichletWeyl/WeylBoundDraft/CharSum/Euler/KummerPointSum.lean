module

public import LeanEval.DirichletWeyl.WeylBoundDraft.CharSum.LiftedSum
public import LeanEval.DirichletWeyl.WeylBoundDraft.CharSum.Euler.KummerCount
public import Mathlib.FieldTheory.Finite.GaloisField

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 400000

/-!
# CS-E Step A: Kummer point counts as sums of `kummerSum`s

(notes/CS-E3.md §2.2.)  For `D ∣ p - 1`, a generator `ε` of the character group of `𝔽_p^×` and
exponents `b : Fin 5 → ℕ`, the number of points `(x, t)`, `x ∈ X'(𝔽_{p^n})`, `t ^ D = ∏ uᵢ(x)^{bᵢ}`
is `∑_{k<D} kummerSum ((ε^{(p-1)/D · bᵢ})^k) n` (`kummerCount_eq_sum`).

* `liftChar_injective`, `liftChar_pow`: the norm lift is an injective homomorphism;
* `sum_filter_liftChar`: the characters of `𝔽_{p^n}^×` of order dividing `D` are the lifts of those
  of `𝔽_p^×`.
-/

@[expose] public section

noncomputable section

namespace DirichletWeylBound.CharSum.Assembly

open Finset

variable {p : ℕ} [Fact p.Prime]

theorem liftChar_one (n : ℕ) : liftChar (1 : MulChar (ZMod p) ℂ) n = 1 := by
  ext u
  rw [liftChar_apply_unit]
  have : IsUnit (Algebra.norm (ZMod p) (u : GaloisField p n)) := by
    rw [isUnit_iff_ne_zero, Ne, Algebra.norm_eq_zero_iff]
    exact u.ne_zero
  rw [MulChar.one_apply this, MulChar.one_apply_coe]

theorem liftChar_mul (χ ψ : MulChar (ZMod p) ℂ) (n : ℕ) :
    liftChar (χ * ψ) n = liftChar χ n * liftChar ψ n := by
  ext u
  rw [liftChar_apply_unit, MulChar.mul_apply, MulChar.mul_apply, liftChar_apply_unit,
    liftChar_apply_unit]

theorem liftChar_pow (χ : MulChar (ZMod p) ℂ) (m n : ℕ) :
    liftChar (χ ^ m) n = liftChar χ n ^ m := by
  induction m with
  | zero => simp [liftChar_one]
  | succ m ih => rw [pow_succ, liftChar_mul, ih, pow_succ]

theorem liftChar_injective {n : ℕ} (_hn : n ≠ 0) :
    Function.Injective (fun χ : MulChar (ZMod p) ℂ => liftChar χ n) := by
  intro χ ψ h
  ext u
  obtain ⟨z, hz⟩ := FiniteField.unitsMap_norm_surjective (ZMod p) (GaloisField p n) u
  have h1 := congrArg (fun f : MulChar (GaloisField p n) ℂ => f z) h
  simp only [liftChar_apply_unit] at h1
  have : Algebra.norm (ZMod p) (z : GaloisField p n) = u := congrArg Units.val hz
  rwa [this] at h1

theorem sum_zmod_val {D : ℕ} [NeZero D] (f : ℕ → ℂ) :
    ∑ k : ZMod D, f k.val = ∑ k ∈ range D, f k := by
  refine Finset.sum_nbij' (fun k => k.val) (fun i => (i : ZMod D))
    (fun k _ => by simp [ZMod.val_lt]) (fun i _ => Finset.mem_univ _)
    (fun k _ => ZMod.natCast_zmod_val k)
    (fun i hi => ZMod.val_natCast_of_lt (Finset.mem_range.1 hi)) (fun _ _ => rfl)

/-- A finite field has a character `ε` of order `|K| - 1`. -/
theorem exists_mulChar_orderOf (K : Type*) [Field K] [Fintype K] :
    ∃ ε : MulChar K ℂ, orderOf ε = Fintype.card K - 1 := by
  obtain ⟨e⟩ := MulChar.mulEquiv_units K ℂ
  have : IsCyclic (MulChar K ℂ) := isCyclic_of_surjective e.symm.toMonoidHom e.symm.surjective
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := MulChar K ℂ)
  refine ⟨g, ?_⟩
  rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_congr e.toEquiv, Nat.card_units,
    Nat.card_eq_fintype_card]

open Classical in
/-- The number of characters of a finite field `K` with `λ ^ D = 1` is `D` when `D ∣ |K| - 1`. -/
theorem card_filter_pow_eq (K : Type*) [Field K] [Fintype K] [Fintype (MulChar K ℂ)] {D : ℕ}
    [NeZero D] (hD : D ∣ Fintype.card K - 1) :
    ((Finset.univ : Finset (MulChar K ℂ)).filter (fun l => l ^ D = 1)).card = D := by
  obtain ⟨ε, hε⟩ := exists_mulChar_orderOf K
  have := CharSum.sum_filter_pow_eq_sum_zmod K hD ε hε (fun _ => (1 : ℂ))
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_univ, ZMod.card] at this
  exact_mod_cast this

open Classical in
/-- The characters of `𝔽_{p^n}^×` of order dividing `D` are the norm lifts of the characters of
`𝔽_p^×` of order dividing `D` (`D ∣ p - 1`). -/
theorem sum_filter_liftChar [Fintype (MulChar (ZMod p) ℂ)] {n : ℕ}
    [Fintype (MulChar (GaloisField p n) ℂ)] (hn : n ≠ 0) {D : ℕ} [NeZero D]
    (hD : D ∣ p - 1) (g : MulChar (GaloisField p n) ℂ → ℂ) :
    ∑ l ∈ (Finset.univ : Finset (MulChar (GaloisField p n) ℂ)).filter (fun l => l ^ D = 1), g l =
      ∑ χ ∈ (Finset.univ : Finset (MulChar (ZMod p) ℂ)).filter (fun χ => χ ^ D = 1),
        g (liftChar χ n) := by
  have hDn : D ∣ Fintype.card (GaloisField p n) - 1 := by
    have : Fintype.card (GaloisField p n) = p ^ n := by
      rw [← Nat.card_eq_fintype_card]; exact GaloisField.card p n hn
    rw [this]
    exact hD.trans (by simpa using Nat.sub_dvd_pow_sub_pow p 1 n)
  have hDp : D ∣ Fintype.card (ZMod p) - 1 := by simpa using hD
  rw [← Finset.sum_image (f := g) (s := Finset.univ.filter
    (fun χ : MulChar (ZMod p) ℂ => χ ^ D = 1))
    (g := fun χ => liftChar χ n) (fun a _ b _ h => liftChar_injective hn h)]
  congr 1
  symm
  apply Finset.eq_of_subset_of_card_le
  · intro l hl
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hl ⊢
    obtain ⟨χ, hχ, rfl⟩ := hl
    rw [← liftChar_pow, hχ, liftChar_one]
  · rw [card_filter_pow_eq _ hDn, Finset.card_image_of_injective _
      (fun a b h => liftChar_injective hn h),
      card_filter_pow_eq _ hDp]

/-- The arrangement polynomial `r (r-1) w (w-1) (rw-1)` at a point. -/
def arrDelta {K : Type*} [Field K] (x : K × K) : K :=
  x.1 * (x.1 - 1) * x.2 * (x.2 - 1) * (x.1 * x.2 - 1)

theorem unitFactor_ne_zero {K : Type*} [Field K] {x : K × K} (h : arrDelta x ≠ 0) (i : Fin 5) :
    unitFactor x i ≠ 0 := by
  unfold arrDelta at h
  simp only [ne_eq, mul_eq_zero, sub_eq_zero, not_or] at h
  obtain ⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩ := h
  fin_cases i
  · exact h0
  · exact sub_ne_zero.2 (Ne.symm h1)
  · exact h2
  · exact sub_ne_zero.2 h3
  · exact sub_ne_zero.2 h4

theorem prod_liftChar_eq_zero_of_arrDelta {N : ℕ} (cs : Fin 5 → MulChar (ZMod p) ℂ)
    (x : GaloisField p N × GaloisField p N) (hx : arrDelta x = 0) :
    ∏ i, liftChar (cs i) N (unitFactor x i) = 0 := by
  have h0 : ∀ i, unitFactor x i = 0 → ∏ i, liftChar (cs i) N (unitFactor x i) = 0 := by
    intro i hi
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by rw [hi]; exact MulChar.map_zero _)
  unfold arrDelta at hx
  simp only [mul_eq_zero, sub_eq_zero] at hx
  rcases hx with ((((h | h) | h) | h) | h)
  · exact h0 0 (by simp [unitFactor, h])
  · exact h0 1 (by simp [unitFactor, h])
  · exact h0 2 (by simp [unitFactor, h])
  · exact h0 3 (by simp [unitFactor, h])
  · exact h0 4 (by simp [unitFactor, h])

open Classical in
/-- The number of points `(x, t)` with `x ∈ X'(𝔽_{p^n})`, `t ^ D = ∏ uᵢ(x)^{bᵢ}`. -/
def kummerCount (p : ℕ) [Fact p.Prime] (n D : ℕ) (b : Fin 5 → ℕ) : ℕ :=
  ∑ x ∈ Finset.univ.filter (fun x : GaloisField p n × GaloisField p n => arrDelta x ≠ 0),
    Nat.card {t : GaloisField p n // t ^ D = ∏ i, unitFactor x i ^ b i}

/-- **Step A**: `N_n = ∑_{k<D} kummerSum ((ε^{(p-1)/D · bᵢ})^k) n`. -/
theorem kummerCount_eq_sum {n : ℕ} (hn : n ≠ 0) {D : ℕ} [NeZero D] (hD : D ∣ p - 1)
    (ε : MulChar (ZMod p) ℂ) (hε : orderOf ε = p - 1) (b : Fin 5 → ℕ) :
    (kummerCount p n D b : ℂ) =
      ∑ k ∈ range D, kummerSum ((fun i => ε ^ ((p - 1) / D * b i)) ^ k) n := by
  classical
  let : Fintype (MulChar (ZMod p) ℂ) := Fintype.ofFinite _
  let : Fintype (MulChar (GaloisField p n) ℂ) := Fintype.ofFinite _
  have hε' : orderOf ε = Fintype.card (ZMod p) - 1 := by simpa using hε
  have hDp : D ∣ Fintype.card (ZMod p) - 1 := by simpa using hD
  -- the right-hand side as a sum over `X'`
  have hR : ∑ k ∈ range D, kummerSum ((fun i => ε ^ ((p - 1) / D * b i)) ^ k) n =
      ∑ x ∈ Finset.univ.filter (fun x : GaloisField p n × GaloisField p n => arrDelta x ≠ 0),
        ∑ k ∈ range D, ∏ i, liftChar (((fun i => ε ^ ((p - 1) / D * b i)) ^ k) i) n
          (unitFactor x i) := by
    unfold kummerSum
    rw [Finset.sum_comm]
    symm
    apply Finset.sum_filter_of_ne
    intro x _ hx
    by_contra h
    exact hx (Finset.sum_eq_zero fun k _ => prod_liftChar_eq_zero_of_arrDelta _ x h)
  rw [hR, kummerCount, Nat.cast_sum]
  refine Finset.sum_congr rfl fun x hx => ?_
  have hx' : arrDelta x ≠ 0 := (Finset.mem_filter.1 hx).2
  have hne : ∀ i, unitFactor x i ≠ 0 := unitFactor_ne_zero hx'
  have hprod : ∏ i, unitFactor x i ^ b i ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ =>
    pow_ne_zero _ (hne i)
  have h1 := CharSum.card_pow_eq_eq_sum_char (GaloisField p n) (NeZero.ne D) (Units.mk0 _ hprod)
  rw [Units.val_mk0] at h1
  rw [h1, sum_filter_liftChar hn hD, CharSum.sum_filter_pow_eq_sum_zmod (ZMod p) hDp ε hε',
    sum_zmod_val (fun j => liftChar (ε ^ ((Fintype.card (ZMod p) - 1) / D * j)) n
      (∏ i, unitFactor x i ^ b i))]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [ZMod.card, map_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [map_pow]
  have key : ∀ z : (GaloisField p n)ˣ, (liftChar (ε ^ ((p - 1) / D * k)) n z) ^ b i =
      liftChar (((fun i => ε ^ ((p - 1) / D * b i)) ^ k) i) n z := by
    intro z
    rw [Pi.pow_apply, ← pow_mul, liftChar_pow, liftChar_pow, MulChar.pow_apply_coe,
      MulChar.pow_apply_coe, ← pow_mul]
    congr 1
    ring
  exact key (Units.mk0 _ (hne i))

end DirichletWeylBound.CharSum.Assembly
