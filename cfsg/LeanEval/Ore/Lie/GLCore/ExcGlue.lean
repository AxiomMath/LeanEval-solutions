module

public import LeanEval.Ore.Lie.GLCore.BlockPoly
public import LeanEval.Ore.Lie.GLCore.Bridge
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Minpoly

/-!
Cyclicity of a block upper-triangular matrix with coprime cyclic diagonal blocks (no irreducibility).
-/

public section

namespace CFSG.LeanEval.Ore.GLCore

open Matrix Polynomial CFSG.LeanEval.Ore

variable {K : Type*} [Field K] {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

theorem isCyc_upper_coprime {g h : K[X]} (hcop : IsCoprime g h) (P : Matrix m m K)
    (hP : IsCyc P g) (Q : Matrix n n K) (hQ : IsCyc Q h) (R : Matrix m n K) :
    IsCyc (fromBlocks P R 0 Q) (g * h) := by
  have hcp : (fromBlocks P R 0 Q).charpoly = g * h := by
    rw [Matrix.charpoly_fromBlocks_zero₂₁, hP.1, hQ.1]
  refine ⟨hcp, ?_⟩
  set M := fromBlocks P R 0 Q with hM
  have hint : IsIntegral K M := Algebra.IsIntegral.isIntegral _
  have d1 : minpoly K M ∣ g * h := by rw [← hcp]; exact Matrix.minpoly_dvd_charpoly M
  have h0 : aeval M (minpoly K M) = 0 := minpoly.aeval K M
  rw [hM, aeval_fromBlocks_upper, ← fromBlocks_zero] at h0
  obtain ⟨h1, -, -, h2⟩ := fromBlocks_inj.1 h0
  have d2 : g * h ∣ minpoly K M := hcop.mul_dvd (hP.dvd h1) (hQ.dvd h2)
  exact eq_of_monic_of_associated (minpoly.monic hint) (hP.monic.mul hQ.monic)
    (associated_of_dvd_dvd d1 d2)

end CFSG.LeanEval.Ore.GLCore
