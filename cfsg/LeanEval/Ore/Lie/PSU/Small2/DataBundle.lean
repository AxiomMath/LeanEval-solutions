module

public import LeanEval.Ore.Lie.PSU.Small2.DataGL
public import LeanEval.Ore.Lie.PSU.Small2.Bundle

/-!
# `DirectBundle` from the direct GL data (P2)
-/

public section

namespace CFSG.LeanEval.Ore.SUn.Cell

open Matrix Polynomial CFSG.LeanEval.Ore.GLCore CFSG.LeanEval.Ore.GLNielsen
  CFSG.LeanEval.Ore.SUn.Small2

variable {K : Type} [Field K] {σ : K →+* K} {m : ℕ}

theorem directBundle_of_cyc (l : GL (Fin m) K) (a : Matrix (Fin m) (Fin m) K) (f : K[X])
    (hu : IsUnit a.det) (hA : IsCyc a f) (hB : IsCyc (a⁻¹ * (l : Matrix (Fin m) (Fin m) K)) (frev f))
    (hur : UReg σ f) (hf0 : σ (f.coeff 0) = f.coeff 0)
    (hfix : ∀ t : Kˣ, ∃ Z : Matrix (Fin m) (Fin m) K, Commute Z a ∧ IsUnit Z.det ∧
      σ (t * Z.det) = t * Z.det) :
    DirectBundle σ m l := by
  obtain ⟨a', rfl⟩ : ∃ a' : GL (Fin m) K, (a' : Matrix (Fin m) (Fin m) K) = a :=
    ⟨Matrix.nonsingInvUnit a hu, rfl⟩
  have hB' : IsCyc ((a'⁻¹ * l : GL (Fin m) K) : Matrix (Fin m) (Fin m) K) (frev f) := by
    simpa [Matrix.coe_units_inv] using hB
  obtain ⟨Q, h1, h2, h3, h4, h5, h6, h7⟩ :=
    glData_of_cyc a' l f hA hB' hur hf0 hfix
  exact ⟨a', Q, h1, h2, h3, h4, h5, h6, h7⟩

end CFSG.LeanEval.Ore.SUn.Cell
