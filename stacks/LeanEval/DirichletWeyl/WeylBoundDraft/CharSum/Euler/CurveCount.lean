module

public import LeanEval.DirichletWeyl.WeylBoundDraft.CharSum.Euler.CurveUnit
public import LeanEval.DirichletWeyl.WeylBoundDraft.CharSum.Euler.KummerCoverPoints
public import LeanEval.DirichletWeyl.WeylBoundDraft.CharSum.Euler.KummerPointSum
public import Mathlib.FieldTheory.Finite.Extension

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 400000

/-!
# Step A for the fibre curve: point counts of the Kummer covers `t^D = w^{b₀}(w-1)^{b₁}(xw-1)^{b₂}`

Curve transposition of `Euler/KummerCoverPoints.lean` + `Euler/KummerPointSum.lean`:

* `exists_algEquiv_of_natCard_eq`: finite `k`-algebra fields of the same cardinality are
  `k`-isomorphic;
* `natCard_algHom_curveUnit`: `#(k[w][1/f][t]/(t^D - U) →ₐ[k] L) = curveCount …`;
* `curveCount_eq_sum`: `curveCount = ∑_{k<D} ∑_w ∏ᵢ (ε^{(p-1)/D·bᵢ})^k_{(N n)}(fᵢ(w))`.
-/

@[expose] public noncomputable section

open Polynomial DirichletWeylBound.CharSum.Kummer.Cover DirichletWeylBound.CharSum.Assembly

namespace DirichletWeylBound.CharSum

section Iso

/-- Two finite `k`-algebra fields of the same cardinality are `k`-isomorphic. -/
noncomputable def algEquivOfNatCardEq (k : Type*) [Field k] [Finite k] (L L' : Type*) [Field L]
    [Field L'] [Algebra k L] [Algebra k L'] [Finite L] [Finite L'] (h : Nat.card L = Nat.card L')
    (n : ℕ) (hn : n ≠ 0) (hL : Nat.card L = Nat.card k ^ n) : L ≃ₐ[k] L' := by
  haveI : Fact (ringChar k).Prime := ⟨CharP.char_is_prime k _⟩
  haveI : NeZero n := ⟨hn⟩
  have hk : 1 < Nat.card k := Finite.one_lt_card
  have h1 : Module.finrank k L = n := by
    have := Module.natCard_eq_pow_finrank (K := k) (V := L)
    rw [hL] at this
    exact (Nat.pow_right_injective hk this).symm
  have h2 : Module.finrank k L' = n := by
    have := Module.natCard_eq_pow_finrank (K := k) (V := L')
    rw [← h, hL] at this
    exact (Nat.pow_right_injective hk this).symm
  exact (FiniteField.algEquivExtension k (ringChar k) n L h1).trans
    (FiniteField.algEquivExtension k (ringChar k) n L' h2).symm

end Iso

section Points

variable {p : ℕ} [Fact p.Prime]

/-- The number of points `(w, t)`, `w ∈ 𝔽_{p^m}` with `w(w-1)(yw-1) ≠ 0`,
`t^D = w^{b₀}(w-1)^{b₁}(yw-1)^{b₂}`. -/
def curveCount (m : ℕ) (y : GaloisField p m) (D : ℕ) (b : Fin 3 → ℕ) : ℕ :=
  haveI : Fintype (GaloisField p m) := Fintype.ofFinite _
  open Classical in
  ∑ w ∈ Finset.univ.filter (fun w : GaloisField p m => w * (w - 1) * (y * w - 1) ≠ 0),
    Nat.card {t : GaloisField p m // t ^ D = ∏ i, (![w, w - 1, y * w - 1] i) ^ b i}

/-- **Point count of the Kummer cover of the fibre curve** over a finite `k`-algebra field `L`
with `|L| = |k|^n`, `k = 𝔽_{p^N}`, with `x ∈ k` mapped by `φ : k → 𝔽_{p^{N n}}`. -/
theorem natCard_algHom_curveUnit {N n : ℕ} (hN : N ≠ 0) (hn : n ≠ 0) (x : GaloisField p N)
    (φ : GaloisField p N →+* GaloisField p (N * n)) (D : ℕ) [NeZero D] (b : Fin 3 → ℕ)
    {L : Type} [Field L] [Algebra (GaloisField p N) L] (hL : Nat.card L = p ^ (N * n)) :
    Nat.card (KRing D (curveUnit x b) →ₐ[GaloisField p N] L) = curveCount (N * n) (φ x) D b := by
  classical
  let : Algebra (GaloisField p N) (GaloisField p (N * n)) := φ.toAlgebra
  have hcardk : Nat.card (GaloisField p N) = p ^ N := GaloisField.card p N hN
  have hcardK : Nat.card (GaloisField p (N * n)) = p ^ (N * n) :=
    GaloisField.card p (N * n) (mul_ne_zero hN hn)
  have hfin : Finite L := Nat.finite_of_card_ne_zero (by
    rw [hL]; exact pow_ne_zero _ (Fact.out : p.Prime).ne_zero)
  have hLK : Nat.card L = Nat.card (GaloisField p (N * n)) := by rw [hL, hcardK]
  let σ : L ≃ₐ[GaloisField p N] GaloisField p (N * n) :=
    algEquivOfNatCardEq (GaloisField p N) L _ hLK n hn (by rw [hL, hcardk, ← pow_mul])
  have : Finite (famRing x →ₐ[GaloisField p N] GaloisField p (N * n)) :=
    Finite.of_equiv _ (famPointsEquiv x).symm
  let := Fintype.ofFinite (famRing x →ₐ[GaloisField p N] GaloisField p (N * n))
  have e1 : Nat.card (KRing D (curveUnit x b) →ₐ[GaloisField p N] L) =
      Nat.card (KRing D (curveUnit x b) →ₐ[GaloisField p N] GaloisField p (N * n)) :=
    Nat.card_congr ((AlgEquiv.refl (R := GaloisField p N)
      (A₁ := KRing D (curveUnit x b))).arrowCongr σ)
  rw [e1, natCard_algHom_eq_sum']
  unfold curveCount
  let : Fintype (GaloisField p (N * n)) := Fintype.ofFinite _
  rw [Finset.sum_subtype (Finset.univ.filter fun w : GaloisField p (N * n) =>
    w * (w - 1) * (φ x * w - 1) ≠ 0) (p := fun w : GaloisField p (N * n) =>
    w * (w - 1) * (φ x * w - 1) ≠ 0) (by simp)]
  refine Fintype.sum_equiv (famPointsEquiv x) _ _ fun y => ?_
  rw [eval_curveUnit]
  rfl

end Points

section Sum

variable {p : ℕ} [Fact p.Prime]

theorem factor_ne_zero {K : Type*} [Field K] {w y : K} (h : w * (w - 1) * (y * w - 1) ≠ 0)
    (i : Fin 3) : (![w, w - 1, y * w - 1] i) ≠ 0 := by
  simp only [ne_eq, mul_eq_zero, not_or] at h
  obtain ⟨⟨h0, h1⟩, h2⟩ := h
  fin_cases i
  · exact h0
  · exact h1
  · exact h2

theorem prod_liftChar_eq_zero_of_curve {m : ℕ} (cs : Fin 3 → MulChar (ZMod p) ℂ)
    (w y : GaloisField p m) (h : w * (w - 1) * (y * w - 1) = 0) :
    ∏ i, Assembly.liftChar (cs i) m (![w, w - 1, y * w - 1] i) = 0 := by
  have h0 : ∀ i, (![w, w - 1, y * w - 1] i) = 0 →
      ∏ i, Assembly.liftChar (cs i) m (![w, w - 1, y * w - 1] i) = 0 := by
    intro i hi
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by rw [hi]; exact MulChar.map_zero _)
  simp only [mul_eq_zero] at h
  rcases h with ((h | h) | h)
  · exact h0 0 (by simpa using h)
  · exact h0 1 (by simpa using h)
  · exact h0 2 (by simpa using h)

open Classical in
/-- **Step A (curve)**: `curveCount = ∑_{k<D} ∑_w ∏ᵢ ((ε^{(p-1)/D·bᵢ})^k)_{m}(fᵢ(w))`. -/
theorem curveCount_eq_sum {m : ℕ} (hm : m ≠ 0) (y : GaloisField p m) {D : ℕ} [NeZero D]
    (hD : D ∣ p - 1) (ε : MulChar (ZMod p) ℂ) (hε : orderOf ε = p - 1) (b : Fin 3 → ℕ) :
    (curveCount m y D b : ℂ) =
      ∑ k ∈ Finset.range D, ∑ w : GaloisField p m,
        ∏ i, Assembly.liftChar (((fun i => ε ^ ((p - 1) / D * b i)) ^ k) i) m
          (![w, w - 1, y * w - 1] i) := by
  let : Fintype (MulChar (ZMod p) ℂ) := Fintype.ofFinite _
  let : Fintype (MulChar (GaloisField p m) ℂ) := Fintype.ofFinite _
  have hε' : orderOf ε = Fintype.card (ZMod p) - 1 := by simpa using hε
  have hDp : D ∣ Fintype.card (ZMod p) - 1 := by simpa using hD
  have hR : ∑ k ∈ Finset.range D, ∑ w : GaloisField p m,
        ∏ i, Assembly.liftChar (((fun i => ε ^ ((p - 1) / D * b i)) ^ k) i) m
          (![w, w - 1, y * w - 1] i) =
      ∑ w ∈ Finset.univ.filter (fun w : GaloisField p m => w * (w - 1) * (y * w - 1) ≠ 0),
        ∑ k ∈ Finset.range D,
          ∏ i, Assembly.liftChar (((fun i => ε ^ ((p - 1) / D * b i)) ^ k) i) m
            (![w, w - 1, y * w - 1] i) := by
    rw [Finset.sum_comm]
    symm
    apply Finset.sum_filter_of_ne
    intro w _ hw
    by_contra h
    exact hw (Finset.sum_eq_zero fun k _ => prod_liftChar_eq_zero_of_curve _ w y h)
  rw [hR]
  unfold curveCount
  rw [Nat.cast_sum]
  refine Finset.sum_congr rfl fun w hw => ?_
  have hw' : w * (w - 1) * (y * w - 1) ≠ 0 := (Finset.mem_filter.1 hw).2
  have hne : ∀ i, (![w, w - 1, y * w - 1] i) ≠ 0 := factor_ne_zero hw'
  have hprod : ∏ i, (![w, w - 1, y * w - 1] i) ^ b i ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun i _ => pow_ne_zero _ (hne i)
  have h1 := CharSum.card_pow_eq_eq_sum_char (GaloisField p m) (NeZero.ne D) (Units.mk0 _ hprod)
  rw [Units.val_mk0] at h1
  rw [h1, sum_filter_liftChar hm hD, CharSum.sum_filter_pow_eq_sum_zmod (ZMod p) hDp ε hε',
    sum_zmod_val (fun j => Assembly.liftChar (ε ^ ((Fintype.card (ZMod p) - 1) / D * j)) m
      (∏ i, (![w, w - 1, y * w - 1] i) ^ b i))]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [ZMod.card, map_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [map_pow]
  have key : ∀ z : (GaloisField p m)ˣ, (Assembly.liftChar (ε ^ ((p - 1) / D * k)) m z) ^ b i =
      Assembly.liftChar (((fun i => ε ^ ((p - 1) / D * b i)) ^ k) i) m z := by
    intro z
    rw [Pi.pow_apply, ← pow_mul, liftChar_pow, liftChar_pow, MulChar.pow_apply_coe,
      MulChar.pow_apply_coe, ← pow_mul]
    congr 1
    ring
  exact key (Units.mk0 _ (hne i))

end Sum

end DirichletWeylBound.CharSum
