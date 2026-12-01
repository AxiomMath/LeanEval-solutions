module

public import LeanEval.AbsoluteProfiniteRigidity.D1.GaloisRigidity.Generation

/-!
# D1 node GR: the embeddings `σ : ℤ[ω] → k`

Blueprint node D1.a (Theorem 6.1), embeddings. Paper: Bridson–McReynolds–Reid–Spitler, *Absolute profinite rigidity and
hyperbolic geometry*, Ann. of Math. 192 (2020).

Main result: `sigmaOf` and `sigmaOf_omega`.
-/

@[expose] public section

set_option autoImplicit false

namespace AbsoluteProfiniteRigidity.Submission.D1

/-- The coordinates of `x ∈ 𝓞` in the basis `1, ω`. -/
noncomputable def co (x : 𝓞) : ℤ × ℤ := ((Classical.choose_spec exists_omega).2 x).choose

/-- Every element of `𝓞` equals its `ℤ`-coordinates against `1, ω`. -/
theorem co_spec (x : 𝓞) : x = (co x).1 + (co x).2 * omega :=
  ((Classical.choose_spec exists_omega).2 x).choose_spec.1

/-- Uniqueness of `ℤ`-coordinates with respect to `1, ω`. -/
theorem co_unique (x : 𝓞) (p : ℤ × ℤ) (h : x = p.1 + p.2 * omega) : co x = p :=
  (((Classical.choose_spec exists_omega).2 x).choose_spec.2 p h).symm

/-- The ring homomorphism `𝓞 → k` sending `ω` to a root `a` of `t² + t + 1`. -/
noncomputable def sigmaOf {k : Type} [CommRing k] (a : k) (ha : a ^ 2 + a + 1 = 0) : 𝓞 →+* k where
  toFun x := ((co x).1 : k) + ((co x).2 : k) * a
  map_one' := by
    have : co 1 = (1, 0) := co_unique 1 (1, 0) (by simp)
    simp [this]
  map_zero' := by
    have : co 0 = (0, 0) := co_unique 0 (0, 0) (by simp)
    simp [this]
  map_add' x y := by
    have h : co (x + y) = ((co x).1 + (co y).1, (co x).2 + (co y).2) :=
      co_unique _ _ (by push_cast; linear_combination co_spec x + co_spec y)
    simp only [h]; push_cast; ring
  map_mul' x y := by
    have h : co (x * y) = ((co x).1 * (co y).1 - (co x).2 * (co y).2,
        (co x).1 * (co y).2 + (co x).2 * (co y).1 - (co x).2 * (co y).2) :=
      co_unique _ _ (by
        push_cast
        linear_combination y * co_spec x + (((co x).1 : 𝓞) + (co x).2 * omega) * co_spec y +
          ((co x).2 * (co y).2 : 𝓞) * omega_spec)
    simp only [h]; push_cast
    linear_combination (-((co x).2 : k) * (co y).2) * ha

/-- The embedding `sigmaOf a ha` sends `ω` to the chosen root `a`. -/
theorem sigmaOf_omega {k : Type} [CommRing k] (a : k) (ha : a ^ 2 + a + 1 = 0) :
    sigmaOf a ha omega = a := by
  have : co omega = (0, 1) := co_unique omega (0, 1) (by simp)
  simp [sigmaOf, this]

end AbsoluteProfiniteRigidity.Submission.D1
