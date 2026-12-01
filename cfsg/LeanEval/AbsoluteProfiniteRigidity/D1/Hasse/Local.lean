module

public import LeanEval.AbsoluteProfiniteRigidity.D1.Hasse.Solvability
public import LeanEval.AbsoluteProfiniteRigidity.D1.Hasse.PID
public import LeanEval.AbsoluteProfiniteRigidity.D1.Hasse.Completion

/-!
# HAS H4/H5: local conditions give congruences

Blueprint node HAS (steps H4/H5). Turns local solvability of `a x² + b y² = z²` into congruence conditions on `a` modulo squarefree `b`. Reference: Bridson–McReynolds–Reid–Spitler, *Absolute profinite rigidity and hyperbolic geometry*, Ann. Math. 192 (2020), Example 4.12.
-/

@[expose] public section

set_option autoImplicit false

namespace AbsoluteProfiniteRigidity.Submission.D1

open IsDedekindDomain

/-- H4: `b` squarefree, `𝔭 ∣ b`, `(a,b)` solvable over `K_𝔭` ⇒ `a` is a square mod `𝔭`.
Proof: scale to a `v`-integral primitive solution; mod `𝔭`: `a x² ≡ z²`; if `x ≡ 0` then `z ≡ 0`,
so `b y² ≡ 0 mod 𝔭²`, and `v(b) = 1` forces `y ≡ 0`: contradiction. If `𝔭 ∣ a` trivial. -/
theorem local_square_mod (a b : 𝓞) (ha : a ≠ 0) (hb0 : b ≠ 0) (hb : Squarefree b)
    (p : HeightOneSpectrum 𝓞) (hp : b ∈ p.asIdeal)
    (h : Solv (algebraMap KK (HeightOneSpectrum.adicCompletion KK p) (a : KK))
      (algebraMap KK (HeightOneSpectrum.adicCompletion KK p) (b : KK))) :
    ∃ x : 𝓞, a - x ^ 2 ∈ p.asIdeal := by
  obtain ⟨x, y, z, hnz, heq⟩ := h
  exact core p a b hb0 hb hp x y z hnz heq

/-- H5 (CRT): `a` a square mod every prime dividing squarefree `b` ⇒ `b ∣ x₀² - a`. -/
theorem exists_sq_cong (a b : 𝓞) (hb0 : b ≠ 0) (hb : Squarefree b)
    (h : ∀ p : HeightOneSpectrum 𝓞, b ∈ p.asIdeal → ∃ x : 𝓞, a - x ^ 2 ∈ p.asIdeal) :
    ∃ x₀ : 𝓞, b ∣ x₀ ^ 2 - a := by
  induction b using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ => exact absurd rfl hb0
  | h₂ u hu => exact ⟨0, hu.dvd⟩
  | h₃ c p hc hp ih =>
    have hc0 : c ≠ 0 := fun h => hb0 (by simp [h])
    have hsq := hb
    rw [squarefree_mul_iff] at hsq
    obtain ⟨hrel, hpsq, hcsq⟩ := hsq
    obtain ⟨x2, hx2⟩ := ih hc0 hcsq (fun q hq => h q (Ideal.mem_of_dvd _ (dvd_mul_left ..) hq))
    -- the prime ideal `(p)`
    let P : HeightOneSpectrum 𝓞 :=
      ⟨Ideal.span {p}, (Ideal.span_singleton_prime hp.ne_zero).2 hp,
        by simpa using hp.ne_zero⟩
    obtain ⟨x1, hx1⟩ := h P (by
      show p * c ∈ Ideal.span {p}
      exact Ideal.mem_span_singleton.2 (dvd_mul_right _ _))
    have hx1' : p ∣ x1 ^ 2 - a := by
      have : a - x1 ^ 2 ∈ Ideal.span {p} := hx1
      rw [Ideal.mem_span_singleton] at this
      simpa [dvd_sub_comm] using this
    obtain ⟨u, v, huv⟩ := hrel.isCoprime
    refine ⟨x1 * (v * c) + x2 * (u * p), ?_⟩
    have hx2' : c ∣ x2 ^ 2 - a := by
      simpa using hx2
    have h1 : p ∣ (x1 * (v * c) + x2 * (u * p)) - x1 := ⟨(x2 - x1) * u, by linear_combination x1 * huv⟩
    have h2 : c ∣ (x1 * (v * c) + x2 * (u * p)) - x2 := ⟨(x1 - x2) * v, by linear_combination x2 * huv⟩
    have e1 : p ∣ x1 ^ 2 - a := hx1'
    refine IsCoprime.mul_dvd (hrel.isCoprime) ?_ ?_
    · have := dvd_add (dvd_mul_of_dvd_left h1 (x1 + (x1 * (v * c) + x2 * (u * p)))) e1
      convert this using 1; ring
    · have := dvd_add (dvd_mul_of_dvd_left h2 (x2 + (x1 * (v * c) + x2 * (u * p)))) hx2'
      convert this using 1; ring

end AbsoluteProfiniteRigidity.Submission.D1
