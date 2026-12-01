module

public import LeanEval.Ore.Lie.PSU.RankGauss.Transfer
public import LeanEval.Ore.Lie.PSU.RankGauss.Orthonormal

/-!
# From a commutator statement in the antidiagonal model to `StatedSU` (mod scalars)

Valid for `q ≥ 3` (existence of an orthonormal basis, `exists_orthonormal`).
-/

public section

namespace CFSG.LeanEval.Ore.SUn

open Matrix CFSG.LeanEval.Ore.SU3 CFSG.Open

variable {K : Type} [Field K] [Finite K] {σ : K →+* K} {n : ℕ}

theorem stated_comm_of_SUn {q : ℕ} (hσ : ∀ x, σ x = x ^ q) (hσσ : ∀ x, σ (σ x) = x)
    (hK : Nat.card K = q ^ 2) (hq : 3 ≤ q)
    (H : ∀ g ∈ SUn σ n, IsCommIn (SUn σ n) g) (g : GL (Fin n) K) (hg : g ∈ StatedSU n q K) :
    ∃ a ∈ StatedSU n q K, ∃ b ∈ StatedSU n q K, a * b * a⁻¹ * b⁻¹ = g := by
  obtain ⟨P, hP⟩ := exists_orthonormal σ hσ hσσ hK hq n
  have hgS := (mem_stated_iff hσ g).1 hg
  obtain ⟨a', ha', b', hb', hab⟩ := H _ (conj_to' P hP hgS)
  refine ⟨P⁻¹ * a' * P, (mem_stated_iff hσ _).2 (conj_from' P hP ha'), P⁻¹ * b' * P,
    (mem_stated_iff hσ _).2 (conj_from' P hP hb'), ?_⟩
  calc P⁻¹ * a' * P * (P⁻¹ * b' * P) * (P⁻¹ * a' * P)⁻¹ * (P⁻¹ * b' * P)⁻¹
      = P⁻¹ * (a' * b' * a'⁻¹ * b'⁻¹) * P := by group
    _ = g := by rw [hab]; group

end CFSG.LeanEval.Ore.SUn
