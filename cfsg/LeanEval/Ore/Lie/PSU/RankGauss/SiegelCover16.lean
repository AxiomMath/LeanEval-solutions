module

public import LeanEval.Ore.Lie.PSU.RankGauss.SiegelCover
public import LeanEval.Ore.Lie.PSU.RankGauss.SiegelFinal
public import LeanEval.Ore.Lie.TwistedE6.G.SU6Transport
public import LeanEval.Ore.Lie.ExcResidue.MatCover.HermFpf16L

/-!
# The `C · C⁻¹` cover of `SU₆(4)` from the Siegel relative Gauss step

With `f = levG σ B` (`B` the companion matrix of `x³ + ωx² + 1`, transported along `e : GF16 ≃+* K`),
every `A ∈ SU₆(K)` is `P f P⁻¹ · Q f⁻¹ Q⁻¹` with `P, Q ∈ SU₆(K)`.
-/

public section

namespace CFSG.LeanEval.Ore.SUn

open Matrix CFSG.LeanEval.Ore.ExcResidue

variable {K : Type} [Field K] [CharP K 2] [Finite K]

/-- `B16` transported to `GL₃(K)`. -/
@[expose] def B16G (e : GF16 ≃+* K) : GL (Fin 3) K where
  val := B16K e
  inv := B16iK e
  val_inv := by
    have := congrArg (Matrix.map · e) B16_mul.1
    simpa [B16K, B16iK, ← Matrix.map_mul, Matrix.map_one] using this
  inv_val := by
    have := congrArg (Matrix.map · e) B16_mul.2
    simpa [B16K, B16iK, ← Matrix.map_mul, Matrix.map_one] using this

theorem B16G_coe (e : GF16 ≃+* K) : ((B16G e : GL (Fin 3) K) : Matrix (Fin 3) (Fin 3) K) = B16K e := rfl
theorem B16G_inv_coe (e : GF16 ≃+* K) :
    (((B16G e)⁻¹ : GL (Fin 3) K) : Matrix (Fin 3) (Fin 3) K) = B16iK e := rfl

theorem omega6_ne_one (e : GF16 ≃+* K) : e (GF16.ofN 6) ≠ 1 := by
  intro h
  have := e.injective (h.trans e.map_one.symm)
  revert this; decide +kernel

theorem omega7_ne_one (e : GF16 ≃+* K) : e (GF16.ofN 7) ≠ 1 := by
  intro h
  have := e.injective (h.trans e.map_one.symm)
  revert this; decide +kernel

theorem omega6_cube (e : GF16 ≃+* K) : e (GF16.ofN 6) ^ 3 = 1 := by
  rw [← map_pow, ← e.map_one]; congr 1

theorem omega7_cube (e : GF16 ≃+* K) : e (GF16.ofN 7) ^ 3 = 1 := by
  rw [← map_pow, ← e.map_one]; congr 1

/-- **The `SU₆(4)` cover** from the Siegel relative Gauss step (hypothesis `hGF`, the pure `3 × 3`
flip statement) and the `Herm₃` fixed-point-freeness (proved in `HermFpf16`/`HermFpf16L`). -/
theorem su6_cover_of_detbit (e : GF16 ≃+* K) {σ : K →+* K} (hσ : ∀ x, σ x = x ^ 4)
    (hσσ : ∀ x, σ (σ x) = x) (hGF : GoodFlip σ) :
    ∀ A ∈ SUn σ 6, ∃ P ∈ SUn σ 6, ∃ Q ∈ SUn σ 6,
      A = P * levG σ (B16G e) * P⁻¹ * (Q * (levG σ (B16G e))⁻¹ * Q⁻¹) := by
  have hK : Nat.card K = 4 ^ 2 := by
    rw [← Nat.card_congr e.toEquiv, Nat.card_eq_fintype_card, GF16.card_eq]; norm_num
  refine su6_cover_generic hσσ (B16G e) (fun M => OKcore (M : Matrix (Fin 3) (Fin 3) K)) ?_ ?_ ?_ ?_
  · intro A hA hne
    obtain ⟨c, hc, S₁, S₂, h₁, h₂, M, hM, hcA⟩ := siegel_detbit σ hσ hσσ hK hGF hA hne
    obtain ⟨c', hc', hconj⟩ := CFSG.LeanEval.Ore.exists_SUn_conj σ hσ hc
    exact ⟨c', hc', S₁, S₂, h₁, h₂, M, hM, by rw [hconj]; exact hcA⟩
  · intro M hM
    have h1 : (M : Matrix (Fin 3) (Fin 3) K) ≠ e (GF16.ofN 6) • 1 :=
      hM.2.1 _ (omega6_ne_one e) (omega6_cube e)
    have h2 : (M : Matrix (Fin 3) (Fin 3) K) ≠ e (GF16.ofN 7) • 1 :=
      hM.2.1 _ (omega7_ne_one e) (omega7_cube e)
    obtain ⟨P, Q, h⟩ := gl3_cover16_K e (⟨(M : Matrix (Fin 3) (Fin 3) K), hM.1⟩ :
      Matrix.SpecialLinearGroup (Fin 3) K) h1 h2 hM.2.2
    refine ⟨Matrix.SpecialLinearGroup.toGL P, Matrix.SpecialLinearGroup.toGL Q, by simp, by simp, ?_⟩
    have e1 : ∀ R : Matrix.SpecialLinearGroup (Fin 3) K,
        (((Matrix.SpecialLinearGroup.toGL R)⁻¹ : GL (Fin 3) K) : Matrix (Fin 3) (Fin 3) K) =
          ((R⁻¹ : Matrix.SpecialLinearGroup (Fin 3) K) : Matrix (Fin 3) (Fin 3) K) :=
      fun R => by rw [← map_inv]; rfl
    have e2 : ∀ R : Matrix.SpecialLinearGroup (Fin 3) K,
        ((Matrix.SpecialLinearGroup.toGL R : GL (Fin 3) K) : Matrix (Fin 3) (Fin 3) K) = R :=
      fun R => rfl
    apply Units.ext
    simp only [Units.val_mul, e1, e2, B16G_coe, B16G_inv_coe]
    exact h
  · exact fpf_lower_of hσσ (B16G e) (fun X h => herm_fpf16L_Ki e hσ X h)
  · exact fpf_upper_of hσσ (B16G e)⁻¹ (fun X h => herm_fpf16_Ki e hσ X h)

end CFSG.LeanEval.Ore.SUn
