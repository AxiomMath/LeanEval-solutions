module

public import LeanEval.Ore.Lie.PSp.SiegelRepair.LevMove

/-!
# From a good top-left block to `SiegelCell`
-/

public section

namespace CFSG.LeanEval.Ore

open CFSG.Open Matrix PSpTorus

variable {n : ℕ} {K : Type} [Field K]

lemma coe_spLev_eq (A : GL (Fin n) K) : spLev A = levM (A : Matrix (Fin n) (Fin n) K) := by
  simp [spLev, levM, Matrix.coe_units_inv]

/-- `Lev(A)` for the conjugate `k0 g k0⁻¹` -/
lemma finish [Finite K] {A Anf Q Q' B0 C0 P : Matrix (Fin n) (Fin n) K}
    (hQ : Q * Q' = 1) (hQ' : Q' * Q = 1) (hAnf : Q * A * Q' = Anf) (hAnfu : IsUnit Anf.det)
    (hB0 : B0ᵀ = B0) (hC0 : C0ᵀ = C0)
    (hP : Anf - (B0 * (Anf⁻¹)ᵀ - Anf * B0) * C0 = P) (hdet : P.det = 1)
    (hserv : SiegelServable n K P)
    (g : GL (Fin n ⊕ Fin n) K) (k0 : StatedSp n K)
    (hk0 : ((((k0 : StatedSp n K) : GL (Fin n ⊕ Fin n) K) * g *
      ((k0 : StatedSp n K) : GL (Fin n ⊕ Fin n) K)⁻¹ : GL (Fin n ⊕ Fin n) K) :
        Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K) = levM A) :
    SiegelCell n K g := by
  have hPu : IsUnit P.det := by rw [hdet]; exact isUnit_one
  obtain ⟨k, C, B, hC, hB, hkgk⟩ := move_main hQ hQ' hAnf hAnfu hB0 hC0 hP hPu g k0 hk0
  let A' : GL (Fin n) K :=
    Matrix.GeneralLinearGroup.mkOfDetNeZero P (by rw [hdet]; exact one_ne_zero)
  have hA' : (A' : Matrix (Fin n) (Fin n) K) = P := rfl
  refine ⟨(k : GL (Fin n ⊕ Fin n) K), k.2, 1, Or.inl rfl, C, B, A', hC, hB, by rw [hA']; exact hdet,
    by rw [hA']; exact hserv, ?_⟩
  rw [one_smul, hkgk, coe_spLev_eq, hA']
  rfl

end CFSG.LeanEval.Ore
