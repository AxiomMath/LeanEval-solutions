module

public import LeanEval.AbsoluteProfiniteRigidity.D1.Defs
public import LeanEval.AbsoluteProfiniteRigidity.D1.Hasse
public import LeanEval.AbsoluteProfiniteRigidity.D1.Descent.StructureConstants
public import LeanEval.AbsoluteProfiniteRigidity.D1.Descent.TernaryForm
public import LeanEval.AbsoluteProfiniteRigidity.D1.Descent.RationalNilpotent

/-!
# D1 node FNL, F4–F6: a quaternion algebra over `ℚ(√-3)` split everywhere locally is split

Setting: `B` is the `KK`-algebra with basis `e₀..e₃` and structure constants `s` (`eᵢeⱼ = Σ sᵢⱼₖ eₖ`).
Globally `B ⊗_K F ≅ M₂(F)` (the matrices `X` form an `F`-basis of `M₂(F)` with these constants), and
for every finite place `v`, `B ⊗_K K_v ≅ M₂(K_v)` (the matrices `Y v` form a `K_v`-basis of
`M₂(K_v)` with the same constants). Then `B ≅ M₂(KK)`: there are matrices `q` over `KK`, linearly
independent, with the same structure constants.

Proof idea: `B` is central simple of dimension 4 (it becomes `M₂` over `F`), so `B ≅ (a,b)_K` for some
`a b ∈ Kˣ` (pick `X` of trace 0 with `X² = a ∉ K²` — or `B` already has a zero divisor — then `Y`
anticommuting with `X` and `Y² = b`, reduced-norm form diagonalisation). `B ⊗ K_v ≅ M₂(K_v)`
means the conic `a x² + b y² = z²` has a point over `K_v` (zero divisors), so `hasse_conic` gives a
point over `K`, hence a zero divisor in `B`, hence a minimal left ideal `I` of `K`-dimension 2 and
`B → End_K(I) ≅ M₂(K)` is an isomorphism (injective as `B` is simple, dimensions agree).

Blueprint node D1.c (Example 4.12: `B` split at all finite places is `M₂(ℚ(√-3))`). Paper: Bridson–McReynolds–Reid–Spitler, *Absolute profinite rigidity and
hyperbolic geometry*, Ann. of Math. 192 (2020).
-/

@[expose] public section

set_option autoImplicit false

namespace AbsoluteProfiniteRigidity.Submission.D1

open IsDedekindDomain

/-- Local step: in `M₂(E)` with a basis `Z` with the structure constants `s`, the nilpotent `E₁₂`
gives a nonzero solution of the trace conditions. -/
theorem local_nilpotent {E : Type} [Field E] (φ : KK →+* E) (s : Fin 4 → Fin 4 → Fin 4 → KK)
    (Z : Fin 4 → Matrix (Fin 2) (Fin 2) E) (hZ : LinearIndependent E Z)
    (hrel : ∀ i j, Z i * Z j = ∑ k, φ (s i j k) • Z k) (h2 : (2 : E) ≠ 0) :
    ∃ t : Fin 4 → E, t ≠ 0 ∧ ∑ i, φ (thetaK s i) * t i = 0 ∧
      ∑ i, ∑ j, t i * t j * φ (cK s i j) = 0 := by
  have htr := trace_eq_phi_theta φ s Z hZ hrel h2
  have hcard : Fintype.card (Fin 4) = Module.finrank E (Matrix (Fin 2) (Fin 2) E) := by
    simp [Module.finrank_matrix]
  let b := basisOfLinearIndependentOfCardEqFinrank hZ hcard
  have hb : ∀ i, b i = Z i := fun i => by simp [b]
  let m0 : Matrix (Fin 2) (Fin 2) E := !![0, 1; 0, 0]
  have hm0 : m0 = ∑ i, b.repr m0 i • Z i := by
    conv_lhs => rw [← b.sum_repr m0]
    simp [hb]
  have hm0ne : m0 ≠ 0 := by
    intro h
    have := congrFun (congrFun h 0) 1
    simp [m0] at this
  refine ⟨fun i => b.repr m0 i, ?_, ?_, ?_⟩
  · intro h
    apply hm0ne
    rw [hm0]
    simp [show (fun i => b.repr m0 i) = 0 from h]
  · have := trace_comb φ s Z htr (fun i => b.repr m0 i)
    rw [← hm0] at this
    have h0 : m0.trace = 0 := by simp [m0, Matrix.trace_fin_two]
    rw [h0] at this
    simpa [mul_comm] using this.symm
  · have := trace_comb_sq φ s Z hrel htr (fun i => b.repr m0 i)
    rw [← hm0] at this
    have h0 : (m0 * m0).trace = 0 := by
      have : m0 * m0 = 0 := by ext i j; fin_cases i <;> fin_cases j <;> simp [m0, Matrix.mul_apply, Fin.sum_univ_two]
      simp [this]
    rw [h0] at this
    exact this.symm

/-- Splitting criterion: a quaternion algebra over `ℚ(√-3)` with structure constants `s` that
  becomes `M₂` at the global field `F` and at every finite place is isomorphic to `M₂(KK)`. -/
theorem split_of_local_splitting {F : Type} [Field F] (τ : KK →+* F)
    (s : Fin 4 → Fin 4 → Fin 4 → KK)
    (X : Fin 4 → Matrix (Fin 2) (Fin 2) F) (hX : LinearIndependent F X)
    (hXrel : ∀ i j, X i * X j = ∑ k, τ (s i j k) • X k)
    (hXone : ∃ u : Fin 4 → KK, (1 : Matrix (Fin 2) (Fin 2) F) = ∑ i, τ (u i) • X i)
    (Y : ∀ v : HeightOneSpectrum 𝓞, Fin 4 → Matrix (Fin 2) (Fin 2) (HeightOneSpectrum.adicCompletion KK v))
    (hY : ∀ v, LinearIndependent (HeightOneSpectrum.adicCompletion KK v) (Y v))
    (hYrel : ∀ v i j, Y v i * Y v j =
      ∑ k, algebraMap KK (HeightOneSpectrum.adicCompletion KK v) (s i j k) • Y v k) :
    ∃ q : Fin 4 → Matrix (Fin 2) (Fin 2) KK, LinearIndependent KK q ∧
      ∀ i j, q i * q j = ∑ k, s i j k • q k := by
  have h2F : (2 : F) ≠ 0 := fun h =>
    (map_ne_zero τ).2 (two_ne_zero : (2 : KK) ≠ 0) (by rw [map_ofNat]; exact h)
  obtain ⟨u, hu⟩ := hXone
  have hu' : (1 : Matrix (Fin 2) (Fin 2) F) = comb τ X u := hu
  have htrX := trace_eq_phi_theta τ s X hX hXrel h2F
  have hθ : thetaK s ≠ 0 := by
    intro h
    have h1 : (1 : Matrix (Fin 2) (Fin 2) F).trace = 0 := by
      rw [hu', comb, Matrix.trace_sum]
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [Matrix.trace_smul, htrX, h]; simp
    simp [Matrix.trace_fin_two] at h1
    exact h2F (by simpa [one_add_one_eq_two] using h1)
  obtain ⟨t0, ht0, hθ0, hq0⟩ := ternary_hasse (thetaK s) hθ (cK s) (fun v => by
    have h2E : (2 : HeightOneSpectrum.adicCompletion KK v) ≠ 0 := fun h =>
      (map_ne_zero (algebraMap KK (HeightOneSpectrum.adicCompletion KK v))).2
        (two_ne_zero : (2 : KK) ≠ 0) (by rw [map_ofNat]; exact h)
    exact local_nilpotent (algebraMap KK (HeightOneSpectrum.adicCompletion KK v)) s (Y v) (hY v)
      (hYrel v) h2E)
  have hn0 : (comb τ X t0).trace = 0 := by
    have := trace_comb τ s X htrX (fun i => τ (t0 i))
    have h : ∑ i, τ (t0 i) * τ (thetaK s i) = τ (∑ i, thetaK s i * t0 i) := by
      simp [map_sum, map_mul, mul_comm]
    show (∑ i, τ (t0 i) • X i).trace = 0
    rw [this, h, hθ0, map_zero]
  have hn2 : comb τ X t0 * comb τ X t0 = 0 := by
    refine sq_eq_zero_of_trace h2F _ hn0 ?_
    have := trace_comb_sq τ s X hXrel htrX (fun i => τ (t0 i))
    have h : ∑ i, ∑ j, τ (t0 i) * τ (t0 j) * τ (cK s i j) =
        τ (∑ i, ∑ j, t0 i * t0 j * cK s i j) := by simp [map_sum, map_mul]
    show ((∑ i, τ (t0 i) • X i) * (∑ i, τ (t0 i) • X i)).trace = 0
    rw [this, h, hq0, map_zero]
  exact global_split τ s X hX hXrel hu' htrX ht0 hn0 hn2

end AbsoluteProfiniteRigidity.Submission.D1
