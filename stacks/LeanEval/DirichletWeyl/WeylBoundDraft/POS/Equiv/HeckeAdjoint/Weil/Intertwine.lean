module

public import LeanEval.DirichletWeyl.WeylBoundDraft.POS.Equiv.HeckeAdjoint.Cosets
public import LeanEval.DirichletWeyl.WeylBoundDraft.POS.Equiv.WeilInvariance

set_option maxSynthPendingDepth 3

/-!
# Helper lemmas for `coset_intertwine`

Additive-character form of `sPhase`, periodicity of `tPhase`, diagonal form of the residue
permutations `π_c`,
and the character-sum identity behind the delta function in the intertwining.
-/

@[expose] public section

noncomputable section
namespace DirichletWeylBound.POS.Equiv
open UpperHalfPlane RapidPeterssonPairing
open scoped MatrixGroups
open TernaryThetaRectangularDiscriminant TernaryThetaAffineCoordinates TernaryThetaAffineSourceSpace
  TernaryThetaRectangularVectorPhase TernaryThetaRectangularCosetArithmetic
      TernaryThetaCosetTranslation

namespace Weil

variable {N : ℕ} [NeZero N]

instance : NeZero (2 * (width N) ^ 2) := ⟨by have := NeZero.ne N; simp [width, this]⟩
instance : NeZero (period N) := ⟨by have := NeZero.ne N; simp [period, this]⟩

lemma sPhase_eq (r s : Residues (width N) (period N)) :
    sPhase (width N) (period N) r s =
      ZMod.stdAddChar (r.1 * s.1) * ZMod.stdAddChar (r.2.1 * s.2.2 + r.2.2 * s.2.1) := by
  rw [sPhase_formula]
  have h0 : r.1 * s.1 = ((representative (width N) (period N) r 0 *
      representative (width N) (period N) s 0 : ℤ) : ZMod (2 * (width N) ^ 2)) := by
    simp [representative]
  have h1 : r.2.1 * s.2.2 + r.2.2 * s.2.1 = ((representative (width N) (period N) r 1 *
      representative (width N) (period N) s 2 + representative (width N) (period N) r 2 *
      representative (width N) (period N) s 1 : ℤ) : ZMod (period N)) := by
    simp [representative]
  rw [h0, h1, ZMod.stdAddChar_coe, ZMod.stdAddChar_coe, ← Complex.exp_add]
  unfold e
  congr 1
  have hw : ((width N : ℕ) : ℝ) ≠ 0 := by have := NeZero.ne N; simp [width, this]
  have hp : ((period N : ℕ) : ℝ) ≠ 0 := by have := NeZero.ne N; simp [period, this]
  push_cast
  field_simp

/-- Orthogonality of the additive-character kernel against a diagonal twist of the first variable.
-/
lemma sum_sPhase_diag (α0 : ZMod (2 * (width N) ^ 2)) (α1 α2 : ZMod (period N)) (k : ℤ)
    (s t : Residues (width N) (period N)) :
    ∑ r : Residues (width N) (period N),
      sPhase (width N) (period N) (α0 * r.1, α1 * r.2.1, α2 * r.2.2) s ^ k *
        star (sPhase (width N) (period N) r t) =
      if (k • (α0 * s.1) = t.1 ∧ k • (α2 * s.2.1) = t.2.1 ∧ k • (α1 * s.2.2) = t.2.2) then
        (Fintype.card (Residues (width N) (period N)) : ℂ) else 0 := by
  classical
  have key : ∀ r : Residues (width N) (period N),
      sPhase (width N) (period N) (α0 * r.1, α1 * r.2.1, α2 * r.2.2) s ^ k *
        star (sPhase (width N) (period N) r t) =
      ZMod.stdAddChar (r.1 * (k • (α0 * s.1) - t.1)) *
        (ZMod.stdAddChar (r.2.1 * (k • (α1 * s.2.2) - t.2.2)) *
          ZMod.stdAddChar (r.2.2 * (k • (α2 * s.2.1) - t.2.1))) := by
    intro r
    have hst : ∀ {M : ℕ} [NeZero M] (x : ZMod M),
        star (ZMod.stdAddChar x : ℂ) = ZMod.stdAddChar (-x) := fun x =>
      (AddChar.map_neg_eq_conj _ _).symm
    have hcomb : ∀ (x1 x2 : ZMod (2 * (width N) ^ 2)) (y1 y2 : ZMod (period N)),
        (ZMod.stdAddChar x1 : ℂ) * ZMod.stdAddChar y1 * (ZMod.stdAddChar x2 * ZMod.stdAddChar y2) =
          ZMod.stdAddChar (x1 + x2) * ZMod.stdAddChar (y1 + y2) := by
      intro x1 x2 y1 y2
      rw [AddChar.map_add_eq_mul, AddChar.map_add_eq_mul]; ring
    have hc2 : ∀ (y1 y2 : ZMod (period N)) (x : ZMod (2 * (width N) ^ 2)),
        (ZMod.stdAddChar x : ℂ) * (ZMod.stdAddChar y1 * ZMod.stdAddChar y2) =
          ZMod.stdAddChar x * ZMod.stdAddChar (y1 + y2) := by
      intro y1 y2 x
      rw [AddChar.map_add_eq_mul]
    rw [sPhase_eq, sPhase_eq, mul_zpow, ← AddChar.map_zsmul_eq_zpow, ← AddChar.map_zsmul_eq_zpow,
      star_mul', hst, hst, hcomb, hc2]
    congr 2
    · simp only [zsmul_eq_mul, sub_eq_add_neg]; ring
    · simp only [zsmul_eq_mul, sub_eq_add_neg]; ring
  simp_rw [key]
  rw [Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type, ← Finset.mul_sum, ← Finset.sum_mul]
  rw [AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar _),
    AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar _),
    AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar _)]
  have hc : (Fintype.card (Residues (width N) (period N)) : ℂ) =
      (Fintype.card (ZMod (2 * (width N) ^ 2)) : ℂ) * ((Fintype.card (ZMod (period N)) : ℂ) *
        (Fintype.card (ZMod (period N)) : ℂ)) := by
    simp [Fintype.card_prod]
  by_cases h0 : k • (α0 * s.1) = t.1 <;> by_cases h1 : k • (α1 * s.2.2) = t.2.2 <;>
    by_cases h2 : k • (α2 * s.2.1) = t.2.1 <;>
    simp only [sub_eq_zero, h0, h1, h2, hc, ite_true, ite_false, and_true, and_false,
      mul_zero, zero_mul, and_self, Nat.cast_zero]

open TernaryThetaRectangularVectorTranslation in
/-- `tPhase` is a root of unity of order dividing `16 N²`. -/
lemma tPhase_zpow_sixteen (r : Residues (width N) (period N)) (m : ℤ) :
    tPhase (width N) (period N) r ^ ((16 * (N : ℤ) ^ 2) * m) = 1 := by
  rw [TernaryThetaRectangularVectorTranslation.tPhase_formula, e, ← Complex.exp_int_mul,
      Complex.exp_eq_one_iff]
  refine ⟨m * ((representative (width N) (period N) r 0) ^ 2 +
    4 * N * (representative (width N) (period N) r 1) * (representative (width N) (period N) r 2)),
        ?_⟩
  have hN : (N : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne N
  simp only [width, period]
  push_cast
  have h1 : (N : ℂ) * (N : ℂ)⁻¹ = 1 := mul_inv_cancel₀ hN
  linear_combination (2 * Real.pi * Complex.I) * (((m : ℂ) * (representative (2 * N) (4 *
      N) r 0 : ℂ) ^ 2) * ((N : ℂ) * (N : ℂ)⁻¹ + 1) +
    4 * N * m * (representative (2 * N) (4 * N) r 1 : ℂ) * (representative (2 * N) (4 *
        N) r 2 : ℂ)) * h1

variable (p : ℕ) [Fact p.Prime] (h : p.Coprime (2 * N))

lemma perm_shift (b : ZMod (p ^ 2)) (r : Residues (width N) (period N)) :
    Coset.perm p N h (.shift b) r = ((p : ZMod (2 * (width N) ^ 2)) * r.1, r.2.1,
      (p : ZMod (period N)) ^ 2 * r.2.2) := by
  have hu := ZMod.coe_mul_inv_eq_one p (FullThetaPrimeScalar.good_second p N h)
  simp [Coset.perm, Coset.permEquiv, FullThetaPrimeResidue.delta, FullThetaPrimeScalar.scalar,
    FullThetaPrimeScalar.unitMul, ZMod.unitOfCoprime]
  refine Prod.ext rfl (Prod.ext ?_ ?_)
  · change (p : ZMod (period N)) * ((p : ZMod (period N))⁻¹ * r.2.1) = r.2.1
    rw [← mul_assoc, hu, one_mul]
  · change (p : ZMod (period N)) * ((p : ZMod (period N)) * r.2.2) = _
    ring

lemma perm_twist (k : ZMod p) : ∃ v : ZMod (period N), v * (p : ZMod (period N)) = 1 ∧
    ∀ r : Residues (width N) (period N),
      Coset.perm p N h (.twist k) r = (r.1, v * r.2.1, (p : ZMod (period N)) * r.2.2) := by
  have hu := ZMod.coe_mul_inv_eq_one p (FullThetaPrimeScalar.good_second p N h)
  refine ⟨(p : ZMod (period N))⁻¹, by rw [mul_comm, hu], fun r => ?_⟩
  simp [Coset.perm, Coset.permEquiv, FullThetaPrimeResidue.delta, FullThetaPrimeScalar.unitMul,
    ZMod.unitOfCoprime]
  rfl

/-- The character-sum core of `coset_intertwine`: for diagonal `π`, `π'` with `k σ`-compatibility,
the `r`-sum of
`(Σ_s K(π r, s) U s) · conj (S V r)` is `|Res| Σ_u U(π' u) conj V(σ u)`. -/
lemma core_sum (α0 α0' : ZMod (2 * (width N) ^ 2)) (α1 α2 α1' α2' : ZMod (period N))
    (π : Residues (width N) (period N) → Residues (width N) (period N))
    (hπ : ∀ r, π r = (α0 * r.1, α1 * r.2.1, α2 * r.2.2))
    (π' : Equiv.Perm (Residues (width N) (period N)))
    (hπ' : ∀ r, π' r = (α0' * r.1, α1' * r.2.1, α2' * r.2.2))
    (k σ : ℤ) (hA : (k : ZMod (2 * (width N) ^ 2)) * (α0 * α0') = (σ : ZMod (2 * (width N) ^ 2)))
    (hB : (k : ZMod (period N)) * (α2 * α1') = (σ : ZMod (period N)))
    (hC : (k : ZMod (period N)) * (α1 * α2') = (σ : ZMod (period N)))
    (U V : Residues (width N) (period N) → ℂ) :
    ∑ r, (∑ s, sPhase (width N) (period N) (π r) s ^ k * U s) *
        star (∑ t, sPhase (width N) (period N) r t * V t) =
      (Fintype.card (Residues (width N) (period N)) : ℂ) * ∑ u, U (π' u) * star (V (σ • u)) := by
  classical
  have h1 : ∀ r, (∑ s, sPhase (width N) (period N) (π r) s ^ k * U s) *
        star (∑ t, sPhase (width N) (period N) r t * V t) =
      ∑ s, ∑ t, (sPhase (width N) (period N) (π r) s ^ k * star (sPhase (width N) (period N) r t)) *
        (U s * star (V t)) := by
    intro r
    simp only [star_sum, star_mul', Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun t _ => by ring
  simp_rw [h1]
  have h2 : ∀ s t : Residues (width N) (period N),
      ∑ r, (sPhase (width N) (period N) (π r) s ^ k * star (sPhase (width N) (period N) r t)) *
        (U s * star (V t)) =
      (if (k • (α0 * s.1) = t.1 ∧ k • (α2 * s.2.1) = t.2.1 ∧ k • (α1 * s.2.2) = t.2.2) then
        (Fintype.card (Residues (width N) (period N)) : ℂ) else 0) * (U s * star (V t)) := by
    intro s t
    rw [← Finset.sum_mul, ← sum_sPhase_diag]
    simp_rw [hπ]
  calc _ = ∑ s, ∑ t, ∑ r, (sPhase (width N) (period N) (π r) s ^ k *
          star (sPhase (width N) (period N) r t)) * (U s * star (V t)) := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun s _ => Finset.sum_comm
    _ = ∑ s, (Fintype.card (Residues (width N) (period N)) : ℂ) *
          (U s * star (V (k • (α0 * s.1), k • (α2 * s.2.1), k • (α1 * s.2.2)))) := by
        refine Finset.sum_congr rfl fun s _ => ?_
        simp_rw [h2]
        rw [Finset.sum_eq_single (k • (α0 * s.1), k • (α2 * s.2.1), k • (α1 * s.2.2))]
        · simp
        · intro t _ ht
          rw [ite_eq_right]
          · simp
          · rintro ⟨e1, e2, e3⟩
            exact ht (Prod.ext e1.symm (Prod.ext e2.symm e3.symm))
        · simp
    _ = _ := by
        rw [← Finset.mul_sum, ← Equiv.sum_comp π']
        congr 1
        refine Finset.sum_congr rfl fun u _ => ?_
        have e : (k • (α0 * (π' u).1), k • (α2 * (π' u).2.1), k • (α1 * (π' u).2.2)) = σ • u := by
          rw [hπ']
          refine Prod.ext ?_ (Prod.ext ?_ ?_) <;>
            simp only [Prod.smul_fst, Prod.smul_snd] <;> simp only [zsmul_eq_mul]
          · linear_combination u.1 * hA
          · linear_combination u.2.1 * hB
          · linear_combination u.2.2 * hC
        rw [e]

include h in
lemma isCoprime_fourN_sq_pow (j : ℕ) : IsCoprime ((4 * (N : ℤ)) ^ 2) ((p : ℤ) ^ j) := by
  have h4 : p.Coprime (4 * N) := by
    have : 4 * N = 2 * (2 * N) := by ring
    rw [this]
    exact Nat.Coprime.mul_right (Nat.Coprime.coprime_dvd_right (dvd_mul_right 2 N) h) h
  have := Nat.Coprime.pow j 2 h4
  have h5 := Nat.isCoprime_iff_coprime.mpr this.symm
  simpa using h5

include h in
lemma dvd_of_dvd_mul_pow {y : ℤ} (j : ℕ) (hd : (4 * (N : ℤ)) ^ 2 ∣ y * (p : ℤ) ^ j) :
    (4 * (N : ℤ)) ^ 2 ∣ y :=
  (isCoprime_fourN_sq_pow p h j).dvd_of_dvd_mul_right hd

include h in
/-- Shape of `g''` with `g'' M_{c'} = M_c S` for non-trivial `c`: only shift→shift, shift→twist,
twist→shift occur,
with lower-left entry `p²`, `p`, `p`, and the diagonal entries of `g''` are multiples of `(4N)²`. -/
lemma coset_shape (c c' : Coset p) (hc1 : c ≠ .dil) (hc2 : c ≠ .shift 0) (hc3 : c ≠ .twist 0)
    (g'' : SL(2, ℤ))
    (e : g''.1 * Coset.mat p N c' = Coset.mat p N c * (ModularGroup.S : SL(2, ℤ)).1) :
    ((∃ b b', c = .shift b ∧ c' = .shift b' ∧ g'' 1 0 = (p : ℤ) ^ 2) ∨
      (∃ b k', c = .shift b ∧ c' = .twist k' ∧ g'' 1 0 = p) ∨
      (∃ k b', c = .twist k ∧ c' = .shift b' ∧ g'' 1 0 = p)) ∧
    (4 * (N : ℤ)) ^ 2 ∣ g'' 0 0 ∧ (4 * (N : ℤ)) ^ 2 ∣ g'' 1 1 := by
  have e00 := congrFun (congrFun e 0) 0
  have e10 := congrFun (congrFun e 1) 0
  have e11 := congrFun (congrFun e 1) 1
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Coset.mat_one_zero, mul_zero,
      add_zero] at e00 e10 e11
  have hp2 : (2 : ℤ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).two_le
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  have hc1' : (p ^ 2).Coprime (2 * N) := Nat.Coprime.pow_left 2 h
  set x := g'' 1 0
  set z := g'' 0 0
  set w := g'' 1 1
  have hS : (ModularGroup.S : SL(2, ℤ)).1 = !![0, -1; 1, 0] := by
    ext i j; fin_cases i <;> fin_cases j <;> rfl
  rw [hS] at e00 e10 e11
  rcases c with _ | b | k
  · exact absurd rfl hc1
  · have hb : b ≠ 0 := fun hb => hc2 (by rw [hb])
    rcases c' with _ | b' | k'
    · exfalso
      simp [Coset.mat] at e00 e10 e11
      apply hb
      refine eq_of_dvd_fourN_sq (p ^ 2) hc1' b 0 ⟨z, ?_⟩
      push_cast
      simp
      linarith
    · simp only [Coset.mat, ZMod.natCast_val, Fin.isValue, Matrix.of_apply, Matrix.cons_val',
          Matrix.cons_val_zero, Matrix.cons_val_fin_one, mul_one, Int.reduceNeg, mul_zero,
          Matrix.cons_val_one, zero_add, mul_neg, neg_zero, add_zero] at e00 e10 e11
      refine ⟨Or.inl ⟨b, b', rfl, rfl, by linarith⟩, ⟨b.cast, by linarith⟩, ?_⟩
      have : (4 * (N : ℤ)) ^ 2 ∣ w * (p : ℤ) ^ 2 := ⟨-(b'.cast * x), by linear_combination e11⟩
      exact dvd_of_dvd_mul_pow p h 2 this
    · simp only [Coset.mat, ZMod.natCast_val, Fin.isValue, Matrix.of_apply, Matrix.cons_val',
          Matrix.cons_val_zero, Matrix.cons_val_fin_one, Int.reduceNeg, mul_zero,
          Matrix.cons_val_one, mul_one, zero_add, mul_neg, neg_zero, add_zero] at e00 e10 e11
      have hp0 : (p : ℤ) ≠ 0 := by omega
      have hx : x = (p : ℤ) := by
        apply mul_left_cancel₀ hp0
        nlinarith
      refine ⟨Or.inr (Or.inl ⟨b, k', rfl, rfl, hx⟩), ?_, ?_⟩
      · have : (4 * (N : ℤ)) ^ 2 ∣ z * (p : ℤ) ^ 1 := by rw [pow_one]; exact ⟨b.cast, by linarith⟩
        exact dvd_of_dvd_mul_pow p h 1 this
      · have : (4 * (N : ℤ)) ^ 2 ∣ w * (p : ℤ) ^ 1 := by
          rw [pow_one]; exact ⟨-(k'.cast * x), by linear_combination e11⟩
        exact dvd_of_dvd_mul_pow p h 1 this
  · have hk : k ≠ 0 := fun hk => hc3 (by rw [hk])
    rcases c' with _ | b' | k'
    · exfalso
      simp only [Coset.mat, Fin.isValue, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
          Matrix.cons_val_fin_one, ZMod.natCast_val, Int.reduceNeg, mul_zero, Matrix.cons_val_one,
          mul_one, zero_add, mul_neg, neg_zero, add_zero] at e00 e10 e11
      have hp0 : (p : ℤ) ≠ 0 := by omega
      have h1 : x * p = 1 := by
        apply mul_left_cancel₀ hp0
        nlinarith
      rcases Int.eq_one_or_neg_one_of_mul_eq_one' h1 with ⟨_, h2⟩ | ⟨_, h2⟩ <;> omega
    · simp only [Coset.mat, ZMod.natCast_val, Fin.isValue, Matrix.of_apply, Matrix.cons_val',
          Matrix.cons_val_zero, Matrix.cons_val_fin_one, mul_one, Int.reduceNeg, mul_zero,
          Matrix.cons_val_one, zero_add, mul_neg, neg_zero, add_zero] at e00 e10 e11
      refine ⟨Or.inr (Or.inr ⟨k, b', rfl, rfl, by linarith⟩), ⟨k.cast, by linarith⟩, ?_⟩
      have : (4 * (N : ℤ)) ^ 2 ∣ w * (p : ℤ) ^ 2 := ⟨-(b'.cast * x), by linear_combination e11⟩
      exact dvd_of_dvd_mul_pow p h 2 this
    · exfalso
      simp [Coset.mat] at e00 e10 e11
      apply hk
      refine eq_of_dvd_fourN_sq p h k 0 ⟨z, ?_⟩
      simp
      linarith

include h in
lemma exists_cInv (j : ℕ) : ∃ k0 : ℤ, ((2 * (4 * N) ^ 2 : ℕ) : ℤ) ∣ (p : ℤ) ^ j * k0 - 1 := by
  have h2 : p.Coprime 2 := h.coprime_dvd_right (dvd_mul_right 2 N)
  have h4 : p.Coprime (4 * N) := by
    have : 4 * N = 2 * (2 * N) := by ring
    rw [this]
    exact Nat.Coprime.mul_right h2 h
  have hc : Nat.Coprime (p ^ j) (2 * (4 * N) ^ 2) :=
    Nat.Coprime.mul_right (h2.pow_left j) ((h4.pow_right 2).pow_left j)
  have := Nat.isCoprime_iff_coprime.mpr hc
  obtain ⟨a, b, hab⟩ := this
  refine ⟨a, -b, ?_⟩
  push_cast at hab ⊢
  linear_combination hab

lemma cast_mul_eq_one {M : ℕ} (hM : M ∣ 2 * (4 * N) ^ 2) (z k0 : ℤ)
    (hd : ((2 * (4 * N) ^ 2 : ℕ) : ℤ) ∣ z * k0 - 1) : (z : ZMod M) * (k0 : ZMod M) = 1 := by
  have : (M : ℤ) ∣ z * k0 - 1 := (Int.natCast_dvd_natCast.mpr hM).trans hd
  have h2 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ M).mpr this
  push_cast at h2
  exact sub_eq_zero.mp h2

end Weil
end DirichletWeylBound.POS.Equiv
