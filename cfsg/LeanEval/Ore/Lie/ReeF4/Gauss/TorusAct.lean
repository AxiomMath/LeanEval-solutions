module

public import LeanEval.Ore.Lie.ReeF4.Coord.Basic
public import CFSG.LieType.Ree.LargeReeTorusRootForms
public import CFSG.LieType.Ree.LargeReeInvolutionTCentralizerBruhat
public import CFSG.LocalAnalysis.SectionRank.LargeRee.Torus

/-!
# Torus action on the 12 coordinates of `U ∩ ²F₄(K)` (piece (a))

`torusPair m (u, v)` conjugates `sylowX r c` to `sylowX r (w_r c)` with `w_r = torusWeight m β_r (u, v)`.
The twisted coordinates are compatible because the integer weight exponents satisfy the
`σ`-congruences modulo `2θ² - 1 = |K| - 1` (`θ = 2^m`), checked on the table of Cartan pairings.
-/

public noncomputable section

namespace CFSG.LeanEval.Ore.Ree4A

open CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley CFSG.LieType.Chevalley.RootOps
  CFSG.LieType.Ree CFSG.LieType.Ree.LargeReeCover CFSG.LieType.Ree.LargeReeInvolution ReeTag

/-- `(c₀, c₃, c₁, c₂)`: Cartan pairings of `β_r` with simple roots `0, 3, 1, 2`. -/
@[expose] def tab (r : ℕ) : ℤ × ℤ × ℤ × ℤ :=
  ((F4.cartanPair (f4i 0) (orbitCertRoot F4.tag r)), (F4.cartanPair (f4i 3) (orbitCertRoot F4.tag r)),
    (F4.cartanPair (f4i 1) (orbitCertRoot F4.tag r)), (F4.cartanPair (f4i 2) (orbitCertRoot F4.tag r)))

/-- σ-relation of table rows `r → r'`. -/
@[expose] def sigRel (r r' : ℕ) : Prop :=
  (tab r').1 = (tab r).2.1 ∧ (tab r').2.1 = 2 * (tab r).1 ∧
  (tab r').2.2.1 = (tab r).2.2.2 ∧ (tab r').2.2.2 = 2 * (tab r).2.2.1

/-- relation `w_{r'} = w_s^2 σ(w_s)` (twisted fourth coordinate). -/
@[expose] def sqRel (s r' : ℕ) : Prop :=
  (tab r').1 = 2 * (tab s).1 + (tab s).2.1 ∧ (tab r').2.1 = 2 * (tab s).2.1 + 2 * (tab s).1 ∧
  (tab r').2.2.1 = 2 * (tab s).2.2.1 + (tab s).2.2.2 ∧
  (tab r').2.2.2 = 2 * (tab s).2.2.2 + 2 * (tab s).2.2.1

instance (r r' : ℕ) : Decidable (sigRel r r') := by unfold sigRel; infer_instance
instance (r r' : ℕ) : Decidable (sqRel r r') := by unfold sqRel; infer_instance

theorem rels :
    sigRel 24 33 ∧ sigRel 25 27 ∧ sigRel 28 30 ∧ sigRel 26 34 ∧ sigRel 36 39 ∧ sigRel 29 37 ∧
    sigRel 43 46 ∧ sigRel 35 32 ∧ sigRel 44 47 ∧ sigRel 31 40 ∧ sigRel 38 42 ∧ sigRel 41 45 ∧
    sqRel 25 30 ∧ sqRel 26 39 ∧ sqRel 29 46 ∧ sqRel 35 47 := by
  unfold sigRel sqRel tab; decide +kernel


variable {K : Type} [Field K] [Finite K] [CharP K F4.prime] {m : ℕ}

/-- the K-value of the character `u^a v^b`. -/
@[expose] def Wk (u v : Kˣ) (a b : ℤ) : K := ((u ^ a * v ^ b : Kˣ) : K)

/-- the weight of root `r` at `(u, v)`. -/
@[expose] def wt (m : ℕ) (u v : Kˣ) (r : ℕ) : K :=
  ((torusWeight (K := K) m (orbitCertRoot F4.tag r) (u, v) : Kˣ) : K)

theorem wt_eq (u v : Kˣ) (r : ℕ) :
    wt m u v r = Wk u v (torusExp0 (2 ^ m) (orbitCertRoot F4.tag r))
      (torusExp1 (2 ^ m) (orbitCertRoot F4.tag r)) := rfl

theorem exp0_eq (r : ℕ) (θ : ℤ) : torusExp0 θ (orbitCertRoot F4.tag r) = (tab r).1 + (tab r).2.1 * θ :=
  rfl

theorem exp1_eq (r : ℕ) (θ : ℤ) :
    torusExp1 θ (orbitCertRoot F4.tag r) = (tab r).2.2.1 + (tab r).2.2.2 * θ := rfl

theorem unit_pow_N (hK : Nat.card K = 2 ^ (2 * m + 1)) (g : Kˣ) :
    g ^ (2 * (2 ^ m : ℤ) ^ 2 - 1) = 1 := by
  have h1 : g ^ Nat.card Kˣ = 1 := pow_card_eq_one'
  rw [Nat.card_units, hK] at h1
  have e : (2 * (2 ^ m : ℤ) ^ 2 - 1) = ((2 ^ (2 * m + 1) - 1 : ℕ) : ℤ) := by
    rw [Nat.cast_sub Nat.one_le_two_pow, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one,
      two_pow_two_mul_add_one, add_sub_cancel_right]
  rw [e, zpow_natCast]
  exact h1

theorem unit_zpow_congr (hK : Nat.card K = 2 ^ (2 * m + 1)) (g : Kˣ) {a a' : ℤ}
    (h : (2 * (2 ^ m : ℤ) ^ 2 - 1) ∣ a - a') : g ^ a = g ^ a' := by
  obtain ⟨k, hk⟩ := h
  have : a = a' + (2 * (2 ^ m : ℤ) ^ 2 - 1) * k := by linarith
  rw [this, zpow_add, zpow_mul, unit_pow_N hK, one_zpow, mul_one]

theorem Wk_congr (hK : Nat.card K = 2 ^ (2 * m + 1)) (u v : Kˣ) {a a' b b' : ℤ}
    (ha : (2 * (2 ^ m : ℤ) ^ 2 - 1) ∣ a - a') (hb : (2 * (2 ^ m : ℤ) ^ 2 - 1) ∣ b - b') :
    Wk (K := K) u v a b = Wk u v a' b' := by
  unfold Wk
  rw [unit_zpow_congr hK u ha, unit_zpow_congr hK v hb]

theorem Wk_mul (u v : Kˣ) (a b a' b' : ℤ) :
    Wk (K := K) u v a b * Wk u v a' b' = Wk u v (a + a') (b + b') := by
  unfold Wk
  rw [← Units.val_mul, zpow_add, zpow_add]
  congr 1
  rw [mul_mul_mul_comm]

theorem sigma_Wk (u v : Kˣ) (a b : ℤ) :
    largeReeSigma m (Wk (K := K) u v a b) = Wk u v (2 * 2 ^ m * a) (2 * 2 ^ m * b) := by
  unfold Wk largeReeSigma
  rw [← Units.val_pow_eq_pow_val]
  congr 1
  rw [mul_pow, ← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_mul]
  push_cast
  rw [mul_comm a, mul_comm b]

theorem sg_mul (a b : K) : largeReeSigma m (a * b) = largeReeSigma m a * largeReeSigma m b := by
  unfold largeReeSigma; exact mul_pow _ _ _

theorem sig_wt (hK : Nat.card K = 2 ^ (2 * m + 1)) (u v : Kˣ) {r r' : ℕ} (h : sigRel r r') :
    wt m u v r' = largeReeSigma m (wt m u v r) := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  rw [wt_eq, wt_eq, sigma_Wk, exp0_eq, exp0_eq, exp1_eq, exp1_eq]
  refine Wk_congr hK u v ⟨-(tab r).2.1, ?_⟩ ⟨-(tab r).2.2.2, ?_⟩
  · rw [h1, h2]; ring
  · rw [h3, h4]; ring

theorem sq_wt (hK : Nat.card K = 2 ^ (2 * m + 1)) (u v : Kˣ) {s r' : ℕ} (h : sqRel s r') :
    wt m u v r' = wt m u v s ^ 2 * largeReeSigma m (wt m u v s) := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  rw [pow_two, mul_assoc, wt_eq, wt_eq, sigma_Wk, Wk_mul, Wk_mul, exp0_eq, exp0_eq, exp1_eq, exp1_eq]
  refine Wk_congr hK u v ⟨-(tab s).2.1, ?_⟩ ⟨-(tab s).2.2.2, ?_⟩
  · rw [h1, h2]; ring
  · rw [h3, h4]; ring


/-- primary root index of coordinate `k`. -/
@[expose] def rk (k : Fin 12) : ℕ := ![24, 25, 28, 26, 36, 29, 43, 35, 44, 31, 38, 41] k

theorem conj_sylowX (u v : Kˣ) {r : ℕ} (h1 : 24 ≤ r) (h2 : r ≤ 47) (c : K) :
    torusPair m (u, v) * sylowX K r c * (torusPair m (u, v))⁻¹ = sylowX K r (wt m u v r * c) :=
  torusPair_conj_pinnedX m (u, v) (sylowRoot_pos h1 h2).1 c

theorem key (hK : Nat.card K = 2 ^ (2 * m + 1)) (u v : Kˣ) {c r' b : ℕ} (h : sigRel c r')
    (h2 : wt m u v r' = wt m u v b ^ 2 * largeReeSigma m (wt m u v b)) (x y : K) :
    wt m u v r' * (largeReeSigma m x + y ^ 2 * largeReeSigma m y) = 
      largeReeSigma m (wt m u v c * x) + (wt m u v b * y) ^ 2 * largeReeSigma m (wt m u v b * y) := by
  have h1 := sig_wt hK u v h
  rw [sg_mul, sg_mul, mul_pow]
  linear_combination (largeReeSigma m x) * h1 + (y ^ 2 * largeReeSigma m y) * h2

theorem conj_sylowVec (hK : Nat.card K = 2 ^ (2 * m + 1)) (u v : Kˣ) (x : Fin 12 → K) :
    torusPair m (u, v) * sylowVec m K x * (torusPair m (u, v))⁻¹ =
      sylowVec m K (fun k => wt m u v (rk k) * x k) := by
  obtain ⟨r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, q1, q2, q3, q4⟩ := rels
  have hc : ∀ g y z : ModGL F4.tag K, g * (y * z) * g⁻¹ = (g * y * g⁻¹) * (g * z * g⁻¹) :=
    fun g y z => by group
  simp (disch := norm_num) only [sylowVec, sylowV, sylowA, sylowB, sylowD, sylowF, sylowH, sylowJ,
    sylowK, sylowL, hc, conj_sylowX, rk]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val,
    Matrix.vecHead, Matrix.vecTail, Function.comp]
  rw [key hK u v r3 (sq_wt hK u v q1), key hK u v r5 (sq_wt hK u v q2),
    key hK u v r7 (sq_wt hK u v q3), key hK u v r9 (sq_wt hK u v q4),
    sig_wt hK u v r1, sig_wt hK u v r2, sig_wt hK u v r4, sig_wt hK u v r6, sig_wt hK u v r8,
    sig_wt hK u v r10, sig_wt hK u v r11, sig_wt hK u v r12]
  simp only [sg_mul]
  rfl


open CFSG.LeanEval.Ore.Ree4 CFSG.LieType.Simplicity

theorem conj_ucElt (hK : Nat.card K = 2 ^ (2 * m + 1)) (u v : Kˣ)
    (t : reeFixed ReeTag.F4 K m)
    (ht : ((t : adjointGroup ReeTag.F4.tag K) : ModGL ReeTag.F4.tag K) = torusPair m (u, v))
    (x : Fin 12 → K) :
    t * ucElt hK x * t⁻¹ = ucElt hK (fun k => wt m u v (rk k) * x k) := by
  refine Subtype.ext (Subtype.ext ?_)
  show ((t : adjointGroup ReeTag.F4.tag K) : ModGL ReeTag.F4.tag K) *
    ((ucElt hK x : reeFixed ReeTag.F4 K m) : adjointGroup ReeTag.F4.tag K) *
    ((t : adjointGroup ReeTag.F4.tag K) : ModGL ReeTag.F4.tag K)⁻¹ = _
  rw [ht, ucElt_val, ucElt_val, conj_sylowVec hK]

theorem exists_torus_elt (hK : Nat.card K = 2 ^ (2 * m + 1)) (u v : Kˣ) :
    ∃ t ∈ reeTorusPart ReeTag.F4 K m,
      ((t : adjointGroup ReeTag.F4.tag K) : ModGL ReeTag.F4.tag K) = torusPair m (u, v) := by
  have hK' : Nat.card K = ReeTag.F4.prime ^ (2 * m + 1) := hK
  have h1 : ReeTag.F4.reeTorus m (f4i 0) u * ReeTag.F4.reeTorus m (f4i 1) v ∈ reeFixed ReeTag.F4 K m :=
    mul_mem (ReeTag.F4.reeTorus_mem_reeFixed m hK' f4i_zero_mem_longSet u)
      (ReeTag.F4.reeTorus_mem_reeFixed m hK' f4i_one_mem_longSet v)
  have h2 : ReeTag.F4.reeTorus m (f4i 0) u * ReeTag.F4.reeTorus m (f4i 1) v ∈
      (nativeData ReeTag.F4.tag K).H :=
    mul_mem (ReeTag.F4.reeTorus_mem_H m _ u) (ReeTag.F4.reeTorus_mem_H m _ v)
  refine ⟨⟨_, h1⟩, h2, ?_⟩
  exact (torusPair_eq_reeTorus (K := K) m u v).symm

theorem torus_is_pair (hK : Nat.card K = 2 ^ (2 * m + 1)) {t : reeFixed ReeTag.F4 K m}
    (ht : t ∈ reeTorusPart ReeTag.F4 K m) :
    ∃ u v : Kˣ, ((t : adjointGroup ReeTag.F4.tag K) : ModGL ReeTag.F4.tag K) = torusPair m (u, v) := by
  have hK' : Nat.card K = ReeTag.F4.prime ^ (2 * m + 1) := hK
  obtain ⟨u, v, h⟩ := CFSG.SectionRank.LargeRee.exists_eq_reeTorus_mul hK' ht t.2
  refine ⟨u, v, ?_⟩
  rw [torusPair_eq_reeTorus (K := K) m u v]
  exact congrArg Subtype.val h

/-- exponent table -/
@[expose] def etab (m : ℕ) (k : Fin 12) : ℕ × ℕ :=
  ((torusExp0 (2 ^ m) (orbitCertRoot F4.tag (rk k)) % (2 * (2 ^ m : ℤ) ^ 2 - 1)).toNat,
   (torusExp1 (2 ^ m) (orbitCertRoot F4.tag (rk k)) % (2 * (2 ^ m : ℤ) ^ 2 - 1)).toNat)

theorem wt_etab (hK : Nat.card K = 2 ^ (2 * m + 1)) (u v : Kˣ) (k : Fin 12) :
    wt m u v (rk k) = (u : K) ^ (etab m k).1 * (v : K) ^ (etab m k).2 := by
  have hN : (0 : ℤ) < 2 * (2 ^ m : ℤ) ^ 2 - 1 := by
    have : (1 : ℤ) ≤ 2 ^ m := one_le_pow₀ (by norm_num)
    nlinarith
  have key : ∀ (g : Kˣ) (z : ℤ), g ^ z = g ^ ((z % (2 * (2 ^ m : ℤ) ^ 2 - 1)).toNat) := by
    intro g z
    rw [← zpow_natCast, Int.toNat_of_nonneg (Int.emod_nonneg _ hN.ne')]
    exact unit_zpow_congr hK g ⟨z / (2 * (2 ^ m : ℤ) ^ 2 - 1), by
      rw [Int.emod_def]; ring⟩
  rw [wt_eq]
  unfold Wk
  rw [key u, key v]
  simp [etab]

end CFSG.LeanEval.Ore.Ree4A

namespace CFSG.LeanEval.Ore

open CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley CFSG.LieType.Ree CFSG.LieType.Simplicity
  CFSG.LeanEval.Ore.Ree4 CFSG.LeanEval.Ore.Ree4A

variable {m : ℕ} {K : Type} [Field K] [Finite K] [CharP K ReeTag.F4.prime]

/-- **(a)** Torus action on the 12 coordinates.  There is a fixed exponent table `e`
(weights of the 12 primary roots in the two generators of the torus of `²F₄`) such that every torus
element of `²F₄(K)` acts coordinatewise by `u^(e k).1 * v^(e k).2`, and every `(u, v)` occurs. -/
theorem uc_conj_torus (hK : Nat.card K = 2 ^ (2 * m + 1)) :
    ∃ e : Fin 12 → ℕ × ℕ,
      (∀ t ∈ reeTorusPart ReeTag.F4 K m, ∃ u v : Kˣ, ∀ x : Fin 12 → K,
        t * ucElt hK x * t⁻¹ = ucElt hK (fun k => (u : K) ^ (e k).1 * (v : K) ^ (e k).2 * x k)) ∧
      (∀ u v : Kˣ, ∃ t ∈ reeTorusPart ReeTag.F4 K m, ∀ x : Fin 12 → K,
        t * ucElt hK x * t⁻¹ = ucElt hK (fun k => (u : K) ^ (e k).1 * (v : K) ^ (e k).2 * x k)) := by
  refine ⟨etab m, ?_, ?_⟩
  · intro t ht
    obtain ⟨u, v, h⟩ := torus_is_pair hK ht
    refine ⟨u, v, fun x => ?_⟩
    rw [conj_ucElt hK u v t h x]
    simp only [wt_etab hK]
  · intro u v
    obtain ⟨t, ht, h⟩ := exists_torus_elt hK u v
    refine ⟨t, ht, fun x => ?_⟩
    rw [conj_ucElt hK u v t h x]
    simp only [wt_etab hK]

end CFSG.LeanEval.Ore
