module

public import LeanEval.Ore.Lie.PSU.Small2.FullSwap1
public import LeanEval.Ore.Lie.PSU.Small2.UReg
public import LeanEval.Ore.Lie.GLCore.Bridge

/-!
# Full swap (even `n`), part 2: `W ∈ SU`, and cyclicity of the twist
-/

public section

namespace CFSG.LeanEval.Ore.SUn.Cell

open Matrix Polynomial CFSG.LeanEval.Ore.SU3 CFSG.LeanEval.Ore.GLCore

variable {K : Type} [Field K] {σ : K →+* K} {m : ℕ}

theorem Wg_mem_Un (hσ : ∀ x, σ (σ x) = x) : (Wg K m : GL (Fin (m + m)) K) ∈ Un σ (m + m) := by
  rw [mem_Un_iff, rr_Wg]
  have : adjM σ (Wb K m) = Wb K m := by
    simp [Wb, adjM_fromBlocks, adjM_one, adjM_zero]
  rw [this]
  simp [Wb, Jb, fromBlocks_multiply]

theorem det_Wg (hc : (-1 : K) = 1) :
    ((Wg K m : GL (Fin (m + m)) K) : Matrix (Fin (m + m)) (Fin (m + m)) K).det = 1 := by
  rw [← det_rr, rr_Wg]
  have h := congrArg Matrix.det (Wb_sq (K := K) (m := m))
  rw [det_mul, det_one] at h
  have h2 : (2 : K) = 0 := by linear_combination (-1 : K) * hc
  have : ((Wb K m).det - 1) ^ 2 = 0 := by
    linear_combination h - ((Wb K m).det - 1) * h2
  have := pow_eq_zero_iff (two_ne_zero) |>.1 this
  linear_combination this

theorem Wg_mem_SUn (hσ : ∀ x, σ (σ x) = x) (hc : (-1 : K) = 1) :
    (Wg K m : GL (Fin (m + m)) K) ∈ SUn σ (m + m) :=
  ⟨Wg_mem_Un hσ, det_Wg hc⟩

theorem isCyc_of_annihilators {ι : Type} [Fintype ι] [DecidableEq ι] {B : Matrix ι ι K} {g : K[X]}
    (hc : B.charpoly = g) (h : ∀ p : K[X], aeval B p = 0 → g ∣ p) : IsCyc B g := by
  refine ⟨hc, ?_⟩
  have hint : IsIntegral K B := Algebra.IsIntegral.isIntegral _
  have d1 : minpoly K B ∣ g := by rw [← hc]; exact Matrix.minpoly_dvd_charpoly B
  have d2 : g ∣ minpoly K B := h _ (minpoly.aeval K B)
  have hgm : g.Monic := by rw [← hc]; exact Matrix.charpoly_monic B
  exact eq_of_monic_of_associated (minpoly.monic hint) hgm (associated_of_dvd_dvd d1 d2)

theorem tw_zero : tw σ m (0 : Matrix (Fin m) (Fin m) K) = 0 := by simp [tw, adjM_zero]

theorem aeval_tw (hσ : ∀ x, σ (σ x) = x) (a : Matrix (Fin m) (Fin m) K) (p : K[X]) :
    aeval (tw σ m a) p = tw σ m (aeval a (p.map σ)) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, Polynomial.map_add, map_add, tw_add, hp, hq]
  | monomial k c =>
    rw [Polynomial.map_monomial, aeval_monomial, aeval_monomial, Algebra.algebraMap_eq_smul_one,
      Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, smul_mul_assoc, one_mul, tw_smul,
      tw_pow, hσ]

theorem isCyc_tw (hσ : ∀ x, σ (σ x) = x) {a : Matrix (Fin m) (Fin m) K} {f : K[X]}
    (hA : IsCyc a f) : IsCyc (tw σ m a) (f.map σ) := by
  refine isCyc_of_annihilators ?_ ?_
  · rw [← hA.1]; exact CFSG.LeanEval.Ore.SUn.Small2.charpoly_twist σ a
  · intro p hp
    rw [aeval_tw hσ] at hp
    have h0 : aeval a (p.map σ) = 0 := by
      have := congrArg (tw σ m) hp
      rwa [tw_tw hσ, tw_zero] at this
    have := Polynomial.map_dvd σ (hA.dvd h0)
    rwa [Polynomial.map_map, show σ.comp σ = RingHom.id K from RingHom.ext hσ, Polynomial.map_id] at this

end CFSG.LeanEval.Ore.SUn.Cell
