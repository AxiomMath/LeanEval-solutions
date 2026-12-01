module

public import LeanEval.Ore.Lie.TwistedE6.G.Sl3Cov9K

/-!
# `SL₃(k)`, `|k| = 9`: the cover for both sources, from the chunk facts
-/

public section

namespace CFSG.LeanEval.Ore.TwistedE6Core

open M3 Matrix
open scoped MatrixGroups

theorem GF9.alpha_sq : GF9.ofN 3 ^ 2 = GF9.ofN 3 + 1 := by decide +kernel

theorem sl3_cov_k {k : Type} [Field k] [Finite k] (θ : k →+* k) (hk : Nat.card k = 9)
    (hFr : ∀ c, θ c = c ^ 3) (KeA KeB : M3 GF9) (cA3 cA2 cB3 cB2 : ℕ → List ℕ)
    (hA3 : ∀ a < 8, chunk3 cA (eOf cA) KeA a (cA3 a) = true)
    (hA2 : ∀ a < 8, chunk2 cA (eOf cA) KeA a (cA2 a) = true)
    (hB3 : ∀ a < 8, chunk3 cB (eOf cB) KeB a (cB3 a) = true)
    (hB2 : ∀ a < 8, chunk2 cB (eOf cB) KeB a (cB2 a) = true) :
    ∃ α : k, α ^ 2 = α + 1 ∧
      (∀ A : SL(3, k), A ≠ 1 → ∃ P Q : SL(3, k),
        A = P * srcC3A α * P⁻¹ * (Q * alphaSL θ (srcC3A α)⁻¹ * Q⁻¹)) ∧
      (∀ A : SL(3, k), A ≠ 1 → ∃ P Q : SL(3, k),
        A = P * srcC3B α * P⁻¹ * (Q * alphaSL θ (srcC3B α)⁻¹ * Q⁻¹)) := by
  obtain ⟨f⟩ := GF9.ringcard k hk
  refine ⟨f (GF9.ofN 3), ?_, ?_, ?_⟩
  · have := congrArg f GF9.alpha_sq
    simpa using this
  · intro A hA
    obtain ⟨P, Q, h⟩ := sl3_cover_of_covAt f det3_cA det3_eA
      (fun z s t hz => covAt_shape3 hA3 z s t hz) (fun x y u s t hx => covAt_shape2 hA2 x y u s t hx) A hA
    exact ⟨P, Q, by rw [h, slF_cA, slF_eA f θ hFr]⟩
  · intro A hA
    obtain ⟨P, Q, h⟩ := sl3_cover_of_covAt f det3_cB det3_eB
      (fun z s t hz => covAt_shape3 hB3 z s t hz) (fun x y u s t hx => covAt_shape2 hB2 x y u s t hx) A hA
    exact ⟨P, Q, by rw [h, slF_cB, slF_eB f θ hFr]⟩

end CFSG.LeanEval.Ore.TwistedE6Core
