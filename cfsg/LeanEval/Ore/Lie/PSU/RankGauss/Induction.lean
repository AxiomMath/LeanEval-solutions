module

public import LeanEval.Ore.Lie.PSU.RankGauss.Step
public import LeanEval.Ore.Lie.PSU.RankGauss.Statements

/-!
# SU_n rank induction: main induction

The induction statements `TU`, `TS_step`, `TU_all`, concluding `SU_comm_of_nonscalar`: every non-scalar element of `SU_n` is a commutator in `SU_n`.
-/

public section

namespace CFSG.LeanEval.Ore.SUn

open Matrix CFSG.LeanEval.Ore.SU3

variable {K : Type} [Field K] [Finite K] {q : ℕ} (σ : K →+* K)
  (hσ : ∀ x, σ x = x ^ q) (hσσ : ∀ x, σ (σ x) = x) (hK : Nat.card K = q ^ 2)

/-- `T(n)`: every non-scalar element of `SU_n` is a commutator of unitary matrices -/
def TU (σ : K →+* K) (n : ℕ) : Prop :=
  ∀ g ∈ SUn σ n, ¬ IsScalar g → ∃ a ∈ Un σ n, ∃ b ∈ Un σ n, a * b * a⁻¹ * b⁻¹ = g

theorem isScalar_fin_one (g : GL (Fin 1) K) : IsScalar g := by
  refine ⟨(g : Matrix (Fin 1) (Fin 1) K) 0 0, ?_⟩
  ext i j
  have hi : i = 0 := Subsingleton.elim _ _
  have hj : j = 0 := Subsingleton.elim _ _
  subst hi hj
  simp

include hσ hσσ hK in
theorem TS_step {k : ℕ} (hk : 1 ≤ k) (hq : 2 * k + 4 ≤ q) (hq3 : 3 ≤ q) (hTU : TU σ k)
    {g : GL (Fin (k + 2)) K} (hg : g ∈ SUn σ (k + 2)) (hns : ¬ IsScalar g) :
    IsCommIn (SUn σ (k + 2)) g := by
  have hscal : ∀ μ : K, μ * σ μ = 1 → μ ^ k = 1 → ∃ a ∈ Un σ k, ∃ b ∈ Un σ k,
      ((a * b * a⁻¹ * b⁻¹ : GL (Fin k) K) : Matrix (Fin k) (Fin k) K) =
        μ • (1 : Matrix (Fin k) (Fin k) K) := by
    intro μ h1 hμ
    by_cases hk1 : k = 1
    · subst hk1
      have : μ = 1 := by simpa using hμ
      subst this
      exact ⟨1, (Un σ 1).one_mem, 1, (Un σ 1).one_mem, by simp⟩
    · exact scalar_comm σ hσ hσσ hK (by omega) (by omega) μ h1 hμ
  obtain ⟨c, hc, hcg⟩ := step_one σ hσ hσσ hK hq3 (n := k + 2) (by omega) hg hns
  have hg' : c * g * c⁻¹ ∈ SUn σ (k + 2) := Un_normalizes_SUn σ (k + 2) hc hg
  have h1 := levi_step σ hσ hσσ hK hk hq hTU hscal hg' hcg
  have h2 := h1.conj_normalizes (c := c⁻¹)
    (fun x hx => by simpa using Un_normalizes_SUn σ (k + 2) ((Un σ (k + 2)).inv_mem hc) hx)
    (fun x hx => by simpa using Un_normalizes_SUn σ (k + 2) hc hx)
  rwa [show c⁻¹ * (c * g * c⁻¹) * c⁻¹⁻¹ = g by group] at h2

include hσ hσσ hK in
theorem TU_all (hq5 : 5 ≤ q) : ∀ n : ℕ, 2 ≤ n → 2 * n ≤ q → TU σ n := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn hq
    by_cases hn2 : n = 2
    · subst hn2
      intro g hg hns
      obtain ⟨a, ha, b, hb, h⟩ := su2_comm σ hσ hσσ hK hq5 hg hns
      exact ⟨a, ha, b, hb, Units.ext h⟩
    · obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
      have hk : 1 ≤ k := by omega
      have hTU : TU σ k := by
        by_cases hk1 : k = 1
        · subst hk1
          intro g _ hns
          exact absurd (isScalar_fin_one g) hns
        · exact ih k (by omega) (by omega) (by omega)
      intro g hg hns
      obtain ⟨a, ha, b, hb, hab⟩ := TS_step σ hσ hσσ hK hk (by omega) (by omega) hTU hg hns
      exact ⟨a, ha.1, b, hb.1, hab⟩

include hσ hσσ hK in
/-- **Main theorem (finite model).** For `n ≥ 3` and `q ≥ max(2n, 5)` every non-scalar element of
`SU_n(J_n)` is a commutator of two elements of `SU_n(J_n)`. -/
theorem SU_comm_of_nonscalar (hq5 : 5 ≤ q) {n : ℕ} (hn : 3 ≤ n) (hq : 2 * n ≤ q)
    {g : GL (Fin n) K} (hg : g ∈ SUn σ n) (hns : ¬ IsScalar g) : IsCommIn (SUn σ n) g := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
  have hk : 1 ≤ k := by omega
  have hTU : TU σ k := by
    by_cases hk1 : k = 1
    · subst hk1
      intro g _ hns
      exact absurd (isScalar_fin_one g) hns
    · exact TU_all σ hσ hσσ hK hq5 k (by omega) (by omega)
  exact TS_step σ hσ hσσ hK hk (by omega) (by omega) hTU hg hns

end CFSG.LeanEval.Ore.SUn
