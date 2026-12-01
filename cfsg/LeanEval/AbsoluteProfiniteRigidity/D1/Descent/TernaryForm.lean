module
public import LeanEval.AbsoluteProfiniteRigidity.D1.Hasse
public import Mathlib.LinearAlgebra.QuadraticForm.Basic
public import Mathlib.LinearAlgebra.QuadraticForm.Real
public import Mathlib.LinearAlgebra.Matrix.BilinearForm
public import LeanEval.AbsoluteProfiniteRigidity.D1.Descent.StructureConstants

/-!
# F56, quadratic forms: a ternary form isotropic everywhere locally is isotropic over `ℚ(√-3)`

Reduction (parametrize the hyperplane `θ·t = 0`, diagonalize the ternary form over `KK`) to
`hasse_conic`.

Blueprint node D1.c (Example 4.12), quadratic-form helper for the splitting argument. Paper: Bridson–McReynolds–Reid–Spitler, *Absolute profinite rigidity and
hyperbolic geometry*, Ann. of Math. 192 (2020).

Main result: `ternary_hasse`.
-/

@[expose] public section

set_option autoImplicit false

namespace AbsoluteProfiniteRigidity.Submission.D1

open Module Matrix IsDedekindDomain

/-- Diagonalisation of a symmetric `3×3` form over a field of characteristic `≠ 2`: an orthogonal
  basis `w` with inverse `r`. -/
theorem diag3 {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) (S : Fin 3 → Fin 3 → K)
    (hS : ∀ p q, S p q = S q p) :
    ∃ (w r : Fin 3 → Fin 3 → K),
      (∀ a b, a ≠ b → ∑ p, ∑ q, S p q * w a p * w b q = 0) ∧
      (∀ j p, (if j = p then (1 : K) else 0) = ∑ a, r j a * w a p) ∧
      (∀ c : Fin 3 → K, (∀ p, ∑ a, c a * w a p = 0) → c = 0) := by
  haveI : Invertible (2 : K) := invertibleOfNonzero h2
  let B : LinearMap.BilinForm K (Fin 3 → K) := Matrix.toBilin' (Matrix.of S)
  have hBapp : ∀ x y, B x y = ∑ p, ∑ q, S p q * x p * y q := by
    intro x y
    simp only [B, Matrix.toBilin'_apply', Matrix.mulVec, dotProduct, Matrix.of_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
    ring
  have hB : LinearMap.IsSymm B := by
    refine ⟨fun x y => ?_⟩
    simp only [RingHom.id_apply, hBapp]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
    rw [hS p q]; ring
  obtain ⟨v, hv⟩ := LinearMap.BilinForm.exists_orthogonal_basis hB
  have hfr : finrank K (Fin 3 → K) = 3 := by simp
  let v' : Basis (Fin 3) K (Fin 3 → K) := v.reindex (finCongr hfr)
  refine ⟨fun a => v' a, fun j a => v'.repr (Pi.single j 1) a, ?_, ?_, ?_⟩
  · intro a b hab
    have := hv (i := (finCongr hfr).symm a) (j := (finCongr hfr).symm b)
      (by simpa using hab)
    simp only [v', Basis.reindex_apply] at *
    simpa [hBapp] using this
  · intro j p
    have h := congrFun (v'.sum_repr (Pi.single j 1)) p
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at h
    show _ = ∑ a, (v'.repr (Pi.single j 1)) a * v' a p
    rw [h, Pi.single_apply]
    by_cases hjp : p = j
    · subst hjp; simp
    · split_ifs <;> simp_all
  · intro c hc
    have := v'.linearIndependent
    rw [Fintype.linearIndependent_iff] at this
    refine funext fun a => this c ?_ a
    ext p
    simpa using hc p

/-- Parametrisation of the hyperplane `θ·t = 0` in `K⁴` by a `K`-rational `4×3` matrix `ℓ`,
  compatibly with all field extensions. -/
theorem param_hyperplane {K : Type} [Field K] (θ : Fin 4 → K) (hθ : θ ≠ 0) :
    ∃ ℓ : Fin 4 → Fin 3 → K,
      (∀ a, ∑ i, θ i * ℓ i a = 0) ∧
      (∀ (E : Type) [Field E] (φ : K →+* E) (t : Fin 4 → E), ∑ i, φ (θ i) * t i = 0 →
        ∃ t' : Fin 3 → E, ∀ i, t i = ∑ a, φ (ℓ i a) * t' a) ∧
      (∀ (E : Type) [Field E] (φ : K →+* E) (t' : Fin 3 → E),
        (∀ i, ∑ a, φ (ℓ i a) * t' a = 0) → t' = 0) := by
  obtain ⟨m, hm⟩ : ∃ m, θ m ≠ 0 := by
    by_contra h
    push Not at h
    exact hθ (funext h)
  let ℓ : Fin 4 → Fin 3 → K := fun i a =>
    Fin.insertNth (α := fun _ => K) m (-(θ (m.succAbove a)) / θ m)
      (fun j => if j = a then (1 : K) else 0) i
  have hℓm : ∀ a, ℓ m a = -(θ (m.succAbove a)) / θ m := fun a => by simp [ℓ]
  have hℓs : ∀ j a, ℓ (m.succAbove j) a = if j = a then 1 else 0 := fun j a => by simp [ℓ]
  refine ⟨ℓ, ?_, ?_, ?_⟩
  · intro a
    rw [Fin.sum_univ_succAbove _ m, hℓm]
    simp only [hℓs]
    field_simp
    simp
  · intro E _ φ t ht
    refine ⟨fun a => t (m.succAbove a), fun i => ?_⟩
    rcases Fin.eq_self_or_eq_succAbove m i with rfl | ⟨j, rfl⟩
    · have hφ : φ (θ i) ≠ 0 := (map_ne_zero φ).2 hm
      rw [Fin.sum_univ_succAbove _ i] at ht
      simp only [hℓm, map_div₀, map_neg]
      simp_rw [neg_div, neg_mul, div_mul_eq_mul_div]
      rw [Finset.sum_neg_distrib, ← Finset.sum_div]
      field_simp
      linear_combination ht
    · simp [hℓs]
  · intro E _ φ t' ht'
    funext j
    have := ht' (m.succAbove j)
    simpa [hℓs] using this

/-- Evaluation of the quadratic form `∑ S p q t'_p t'_q` in an orthogonal basis. -/
theorem diag_eval {K E : Type} [Field K] [Field E] (φ : K →+* E) (S : Fin 3 → Fin 3 → K)
    (w : Fin 3 → Fin 3 → K)
    (horth : ∀ a b, a ≠ b → ∑ p, ∑ q, S p q * w a p * w b q = 0) (c : Fin 3 → E) :
    ∑ p, ∑ q, φ (S p q) * (∑ a, φ (w a p) * c a) * (∑ b, φ (w b q) * c b) =
      ∑ a, φ (∑ p, ∑ q, S p q * w a p * w a q) * c a ^ 2 := by
  have o01 := congrArg φ (horth 0 1 (by decide))
  have o02 := congrArg φ (horth 0 2 (by decide))
  have o10 := congrArg φ (horth 1 0 (by decide))
  have o12 := congrArg φ (horth 1 2 (by decide))
  have o20 := congrArg φ (horth 2 0 (by decide))
  have o21 := congrArg φ (horth 2 1 (by decide))
  simp only [Fin.sum_univ_three, map_add, map_mul, map_zero] at o01 o02 o10 o12 o20 o21 ⊢
  linear_combination (c 0 * c 1) * o01 + (c 0 * c 2) * o02 + (c 1 * c 0) * o10 +
    (c 1 * c 2) * o12 + (c 2 * c 0) * o20 + (c 2 * c 1) * o21

/-- The (doubled) ternary form obtained by restricting `c` along `ℓ`. -/
def Mform {K : Type} [Field K] (c : Fin 4 → Fin 4 → K) (ℓ : Fin 4 → Fin 3 → K) (a b : Fin 3) : K :=
  ∑ i, ∑ j, c i j * ℓ i a * ℓ j b

/-- Evaluation of the quadratic form `Σ cᵢⱼ tᵢ tⱼ` on the hyperplane in the coordinates `t'`
  (doubled form `Mform`). -/
theorem quad_eval {K E : Type} [Field K] [Field E] (φ : K →+* E) (c : Fin 4 → Fin 4 → K)
    (ℓ : Fin 4 → Fin 3 → K) (t' : Fin 3 → E) :
    2 * ∑ i, ∑ j, (∑ a, φ (ℓ i a) * t' a) * (∑ b, φ (ℓ j b) * t' b) * φ (c i j) =
      ∑ p, ∑ q, φ (Mform c ℓ p q + Mform c ℓ q p) * t' p * t' q := by
  simp only [Mform, Fin.sum_univ_succ, Fin.sum_univ_zero, map_add, map_mul, map_sum,
    Fin.succ_zero_eq_one, Fin.succ_one_eq_two, add_zero]
  ring

/-- Hasse principle for the pair (hyperplane, conic): locally nontrivial common solutions at every
  finite place give a nontrivial `KK`-rational solution (via `hasse_conic`). -/
theorem ternary_hasse (θ : Fin 4 → KK) (hθ : θ ≠ 0) (c : Fin 4 → Fin 4 → KK)
    (hloc : ∀ v : HeightOneSpectrum 𝓞, ∃ t : Fin 4 → HeightOneSpectrum.adicCompletion KK v,
      t ≠ 0 ∧ ∑ i, algebraMap KK (HeightOneSpectrum.adicCompletion KK v) (θ i) * t i = 0 ∧
        ∑ i, ∑ j, t i * t j * algebraMap KK (HeightOneSpectrum.adicCompletion KK v) (c i j) = 0) :
    ∃ t : Fin 4 → KK, t ≠ 0 ∧ ∑ i, θ i * t i = 0 ∧ ∑ i, ∑ j, t i * t j * c i j = 0 := by
  obtain ⟨ℓ, hA, hB, hC⟩ := param_hyperplane θ hθ
  let S : Fin 3 → Fin 3 → KK := fun a b => Mform c ℓ a b + Mform c ℓ b a
  have hS : ∀ p q, S p q = S q p := fun p q => add_comm _ _
  obtain ⟨w, r, horth, hspan, hind⟩ := diag3 (two_ne_zero) S hS
  let d : Fin 3 → KK := fun a => ∑ p, ∑ q, S p q * w a p * w a q
  -- finishing step: a nonzero global isotropic vector for the ternary form
  have finish : ∀ t' : Fin 3 → KK, t' ≠ 0 → ∑ p, ∑ q, S p q * t' p * t' q = 0 →
      ∃ t : Fin 4 → KK, t ≠ 0 ∧ ∑ i, θ i * t i = 0 ∧ ∑ i, ∑ j, t i * t j * c i j = 0 := by
    intro t' ht' hq
    refine ⟨fun i => ∑ a, ℓ i a * t' a, ?_, ?_, ?_⟩
    · intro h
      exact ht' (hC KK (RingHom.id KK) t' (fun i => congrFun h i))
    · simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun a _ => ?_
      have := hA a
      calc ∑ i, θ i * (ℓ i a * t' a) = (∑ i, θ i * ℓ i a) * t' a := by
            rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ => by ring
        _ = 0 := by rw [this, zero_mul]
    · have h := quad_eval (RingHom.id KK) c ℓ t'
      simp only [RingHom.id_apply] at h
      have h2 : (2 : KK) ≠ 0 := two_ne_zero
      refine (mul_eq_zero.1 ?_).resolve_left h2
      rw [h]
      simpa [S] using hq
  have hwne : ∀ a, w a ≠ 0 := by
    intro a h
    have := hind (Pi.single a 1) (fun p => by
      rw [Finset.sum_eq_single a (fun b _ hb => by simp [hb]) (by simp)]
      simp [h])
    simpa using congrFun this a
  by_cases hd : ∃ a, d a = 0
  · obtain ⟨a, ha⟩ := hd
    exact finish (w a) (hwne a) (by simpa [d] using ha)
  push Not at hd
  have hd0 := hd 0
  have hd1 := hd 1
  have hd2 := hd 2
  have hconic := hasse_conic (-(d 0) / d 2) (-(d 1) / d 2)
    (div_ne_zero (neg_ne_zero.2 hd0) hd2) (div_ne_zero (neg_ne_zero.2 hd1) hd2) (by
    intro v
    obtain ⟨t, ht0, htθ, htq⟩ := hloc v
    set φ := algebraMap KK (HeightOneSpectrum.adicCompletion KK v) with hφ
    obtain ⟨t', ht'⟩ := hB _ φ t htθ
    set c' : Fin 3 → HeightOneSpectrum.adicCompletion KK v := fun a => ∑ j, t' j * φ (r j a)
      with hc'
    have hc : ∀ p, t' p = ∑ a, φ (w a p) * c' a := by
      intro p
      simp only [hc', Finset.mul_sum]
      rw [Finset.sum_comm]
      calc t' p = ∑ j, t' j * φ (if j = p then 1 else 0) := by
            rw [Finset.sum_eq_single p (fun j _ hj => by simp [hj]) (by simp)]
            simp
        _ = _ := by
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [hspan j p, map_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun a _ => ?_
            simp only [map_mul]; ring
    have hq := quad_eval φ c ℓ t'
    have hq2 : ∑ i, ∑ j, t i * t j * φ (c i j) = 0 := htq
    have ht_eq : ∀ i, t i = ∑ a, φ (ℓ i a) * t' a := ht'
    have hz : ∑ p, ∑ q, φ (S p q) * t' p * t' q = 0 := by
      rw [← hq]
      simp only [← ht_eq]
      rw [hq2, mul_zero]
    have hdiag : ∑ a, φ (d a) * c' a ^ 2 = 0 := by
      rw [← diag_eval φ S w horth c']
      simp only [← hc]
      exact hz
    have hcne : c' ≠ 0 := by
      intro h
      apply ht0
      funext i
      rw [ht_eq i]
      have : t' = 0 := funext fun p => by rw [hc p]; simp [h]
      simp [this]
    have hφd2 : φ (d 2) ≠ 0 := (map_ne_zero φ).2 hd2
    refine ⟨c' 0, c' 1, c' 2, ?_, ?_⟩
    · by_contra hcon
      push Not at hcon
      apply hcne
      funext a
      fin_cases a <;> simp [hcon.1, hcon.2.1, hcon.2.2]
    · simp only [Fin.sum_univ_three] at hdiag
      show φ (-(d 0) / d 2) * c' 0 ^ 2 + φ (-(d 1) / d 2) * c' 1 ^ 2 = c' 2 ^ 2
      simp only [map_div₀, map_neg]
      field_simp
      linear_combination (-1 : HeightOneSpectrum.adicCompletion KK v) * hdiag)
  obtain ⟨x, y, z, hne, hxyz⟩ := hconic
  let c0 : Fin 3 → KK := ![x, y, z]
  have hc0 : c0 ≠ 0 := by
    intro h
    have hx := congrFun h 0
    have hy := congrFun h 1
    have hz := congrFun h 2
    simp [c0] at hx hy hz
    tauto
  have hsum : ∑ a, d a * c0 a ^ 2 = 0 := by
    simp only [Fin.sum_univ_three, c0]
    simp
    field_simp at hxyz
    linear_combination (-1 : KK) * hxyz
  refine finish (fun p => ∑ a, w a p * c0 a) ?_ ?_
  · intro h
    exact hc0 (hind c0 (fun p => by simpa [mul_comm] using congrFun h p))
  · have := diag_eval (RingHom.id KK) S w horth c0
    simp only [RingHom.id_apply] at this
    rw [this]
    exact hsum

end AbsoluteProfiniteRigidity.Submission.D1
